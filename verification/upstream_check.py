#!/usr/bin/env python3
"""Check the exact negative targets against the two pinned public Git blobs.

This optional test caches public source files outside the Lean project. It checks
only the predicates and statement text. No external theorem proof is imported.
"""
from pathlib import Path
import base64
import hashlib
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".cache"
records = json.loads((ROOT / "verification/upstream.json").read_text())
cache = CACHE / "upstream"
cache.mkdir(parents=True, exist_ok=True)
(CACHE / "tmp").mkdir(exist_ok=True)
os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
os.environ.pop("LEAN_PATH", None)
os.environ["TMPDIR"] = str(CACHE / "tmp")
os.environ["LAKE_HOME"] = str(CACHE / "lake")
os.environ["XDG_CACHE_HOME"] = str(CACHE)
os.environ["MATHLIB_CACHE_DIR"] = str(CACHE / "mathlib")


def download(raw_url, sha):
    # The Git blobs API and the pinned raw path serve the same bytes. Validate
    # both the Git object ID and a separate SHA-256 below before parsing them.
    api = f"https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/{sha}"
    for label, url in [("Git blobs API", api), ("pinned raw URL", raw_url)]:
        result = subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                                 "--max-time", "50", url], capture_output=True)
        if result.returncode:
            print(f"{label} failed. {result.stderr.decode(errors='replace').strip()}", flush=True)
            continue
        if url == api:
            obj = json.loads(result.stdout)
            if obj["sha"] != sha or obj["encoding"] != "base64":
                raise SystemExit("Unexpected Git blob response")
            data = base64.b64decode(obj["content"])
        else:
            data = result.stdout
        print(f"Retrieved {sha} through the {label}.", flush=True)
        return data
    raise SystemExit("Neither public GitHub endpoint was available. Retry the optional readback later.")


def get(ref, record):
    url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{ref}/{record['path']}"
    blob = cache / (record["sha"] + ".source")
    if blob.exists():
        data = blob.read_bytes()
    else:
        data = download(url, record["sha"])
    digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if digest != record["sha"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise SystemExit(f"Source digest mismatch for {url}")
    if not blob.exists():
        blob.write_bytes(data)
    print(f"Verified the pinned Git blob {digest} for {ref} / {record['path']}", flush=True)
    return data.decode()


def extract(rev):
    original, reduction = [get(rev["ref"], r) for r in rev["urls"]]
    prefix = "import StatementMatch\nopen Filter Topology NormedSpace\nnamespace ExternalReadback\n"
    pred = re.search(r"def IsGrothendieck[\s\S]+?\n\n", original).group(0)
    goal = original.split("theorem main :")[1].split(":= by")[0].strip()
    h1 = re.search(r"def H1 : Prop :=[\s\S]+?\n\n", reduction).group(0)
    h2 = re.search(r"def H2 : Prop :=[\s\S]+?\n\n", reduction).group(0)
    return (prefix + pred + f"example : ¬ ({goal}) := diestel_problem_four\n\n" + h1 + h2 +
            "example : ¬ H1 := diestel_no_quotient_extraction\n" +
            "example : ¬ H2 := diestel_no_quotient_completeness\nend ExternalReadback\n")


def main():
    variants = [extract(rev) for rev in records["revisions"]]
    if len(set(variants)) != 1:
        raise SystemExit("The pinned versions disagree")
    target = cache / "Readback.lean"
    target.write_text(variants[0])
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    str(target)], cwd=ROOT / "lean", check=True)
    print("All three negated upstream statements checked by direct term assignment.")


if __name__ == "__main__":
    main()
