#!/usr/bin/env python3
"""Replay the released portable certificate. Does not build Lean sources or need Mathlib."""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".cache"
BINARY_HASH = "88c29ef0a15ad382c10b940779722d0d7c1634db4fe19c8cca0a339f6664d991"
ZSTD_HASH = "d06500d6fa5e3dd9141768d01fd72ec966c5fb9c5e8a553766cdcfd0a9c914ed"
ALLOWED = ["Classical.choice", "Quot.sound", "propext"]


def check_digest(path, expected):
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise SystemExit(f"SHA-256 mismatch for {path.name}. Got {actual}.")
    print(f"Verified {path.name} with SHA-256 {actual}.", flush=True)


def check(tools, name, args, expected):
    result = subprocess.run([tools / name, *args], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    print(f"{name} exited with {result.returncode}.", flush=True)
    print(result.stdout.strip(), flush=True)
    if result.returncode or expected not in result.stdout:
        raise SystemExit(f"Unexpected result from {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=ROOT / "proof.ndjson.zst",
                        help="The released .zst or the uncompressed .ndjson file")
    args = parser.parse_args()
    print(f"Start {datetime.datetime.now(datetime.UTC).isoformat()}", flush=True)
    CACHE.mkdir(exist_ok=True)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    os.environ["XDG_CACHE_HOME"] = str(CACHE)
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    certificate = args.certificate.resolve()
    with tempfile.TemporaryDirectory(dir=CACHE) as scratch:
        os.environ["TMPDIR"] = scratch
        if certificate.suffix == ".zst":
            check_digest(certificate, ZSTD_HASH)
            data = Path(scratch) / "proof.ndjson"
            with data.open("wb") as stream:
                subprocess.run(["zstd", "-d", "-c", certificate], stdout=stream, check=True)
        else:
            data = certificate
        check_digest(data, BINARY_HASH)
        tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT / "lean",
                                             text=True).strip()) / "bin"
        for binary in ("leanchecker", "leanchecker-paranoid"):
            check(tools, binary, ["--from-export", data], "accepts the solution")
        check(tools, "lean4lean", ["--import", data], "checked 30702 declarations")
        config = Path(scratch) / "nanoda.json"
        declarations = Path(scratch) / "statements.txt"
        declarations.write_text("")
        config.write_text(json.dumps({
            "export_file_path": str(data),
            "permitted_axioms": ALLOWED,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": False,
            "pp_output_path": str(declarations),
            "pp_declars": ["diestel_problem_four", "diestel_problem_four_complex"],
            "pp_options": {"proofs": False, "explicit": False, "universes": False, "width": 105},
            "print_success_message": True,
        }))
        check(tools, "nanoda_bin", [config], "Checked 32336 declarations with no errors")
        if not all(name in declarations.read_text() for name in
                   ("theorem diestel_problem_four :", "theorem diestel_problem_four_complex :")):
            raise SystemExit("Nanoda could not find both principal theorem types")
        for binary in ("con-leche", "con-ron"):
            check(tools, binary, [data], "accepted 30705 declarations (--verified)")
    print(f"Portable replay passed at {datetime.datetime.now(datetime.UTC).isoformat()}.",
          flush=True)


if __name__ == "__main__":
    main()
