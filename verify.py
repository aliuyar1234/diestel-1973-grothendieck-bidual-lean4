#!/usr/bin/env python3
"""Replay the source and, optionally, the portable proof export. Python 3.11+."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "lean"
CACHE = ROOT / ".cache"
BUILD = PROJECT / ".lake/build"
LOGS = ROOT / "logs" / "verification"
EXPORT = CACHE / "proof.ndjson"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
THEOREMS = [
    "diestel_interface",
    "diestel_statement_checked",
    "diestel_problem_four",
    "diestel_problem_four_complex",
    "diestel_counterexample",
    "diestel_no_quotient_extraction",
    "diestel_no_quotient_completeness",
    "Diestel.Grid.projOne_idem",
    "Diestel.Grid.projOne_norm",
    "Diestel.Grid.projOne_fix",
    "Diestel.Grid.quotient_l1",
    "Diestel.Grid.not_groth_quotient",
]
FORBIDDEN = [
    "sorry", "admit", "axiom", "native_decide", "unsafe", "partial", "implemented_by",
    "@[extern", "lcProof", "trustCompiler",
]
ROOTS = {"Interface", "Bidual", "StatementMatch"}


def require(condition: bool, why: str) -> None:
    if not condition:
        raise SystemExit(why)


def sha(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources() -> list[Path]:
    result = []
    for path, folders, files in os.walk(PROJECT):
        folders[:] = [f for f in folders if f != ".lake"]
        result.extend(Path(path) / f for f in files if f.endswith(".lean"))
    return sorted(result)


def scan() -> tuple[list[Path], list[str]]:
    files = sources()
    require(files != [], "Empty project")
    modules, imports = set(), set()
    for path in files:
        module = ".".join(path.relative_to(PROJECT).with_suffix("").parts)
        require(module.split(".")[0] in ROOTS, f"Unexpected module {module}")
        modules.add(module)
        data = path.read_text()
        for term in FORBIDDEN:
            require(term not in data, f"Forbidden substring {term!r} in {path.name}")
        require(not re.search(r"(?m)^\s*(?:run_cmd|macro|elab|set_option|syntax|#eval)\b", data),
                f"Unexpected metaprogram or local option in {path.name}")
        for imp in re.findall(r"(?m)^(?:public )?import (\S+)", data):
            if imp.startswith("Mathlib."):
                imports.add(imp)
            elif path.name == "Interface.lean":
                raise SystemExit(f"The interface imports {imp}")
    require(ROOTS <= modules, "Missing root module")
    opts = tomllib.loads((PROJECT / "lakefile.toml").read_text())
    require(set(opts["defaultTargets"]) == ROOTS, "Unexpected default targets")
    require(opts["leanOptions"]["warningAsError"] is True, "Warnings must be errors")
    require(opts["leanOptions"]["autoImplicit"] is False, "Implicit declarations enabled")
    print(f"Scanned {len(files)} Lean source files. Zero matches for all forbidden strings.")
    print("The standalone interface imports only Mathlib.")
    return files, sorted(imports)


def run(label: str, cmd: list[str], *, to_file: Path | None = None,
        check_clean: bool = False) -> str:
    log = LOGS / (label + ".log")
    print(f"Running {label}", flush=True)
    t = time.monotonic()
    with log.open("wb") as stream:
        if to_file:
            with to_file.open("wb") as dst:
                result = subprocess.run(cmd, cwd=PROJECT, stdout=dst, stderr=stream)
        else:
            result = subprocess.run(cmd, cwd=PROJECT, stdout=stream, stderr=subprocess.STDOUT)
    text = log.read_text(errors="replace")
    seconds = time.monotonic() - t
    print(f"{label} exited with {result.returncode} after {seconds:.1f} seconds.", flush=True)
    if result.returncode:
        print(text[-3500:], file=sys.stderr)
        raise SystemExit(f"Failure in {label}")
    if check_clean:
        require(not re.search(r"(?im)(warning:|error:|⚠|✖)", text), f"See {log} for diagnostics")
    return text


def check_build(files: list[Path]) -> None:
    for path in files:
        base = path.relative_to(PROJECT).with_suffix("")
        setup = (BUILD / "ir" / base).with_suffix(".setup.json")
        info = json.loads(setup.read_text())
        require(info["isModule"] is True, f"Legacy module {path.name}")
        require(info["options"]["warningAsError"] is True, f"No warning gate for {path.name}")
        require(info["options"]["autoImplicit"] is False, f"Implicit names in {path.name}")
        require((BUILD / "lib/lean" / base).with_suffix(".olean").is_file(), str(path))
    print("All compiled modules have the required options.")
    revisions = {}
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        loc = PROJECT / ".lake/packages" / dep["name"]
        actual = subprocess.check_output(["git", "-C", str(loc), "rev-parse", "HEAD"], text=True).strip()
        require(actual == dep["rev"], f"Dependency revision mismatch for {dep['name']}")
        revisions[dep["name"]] = actual
    (LOGS / "revisions.json").write_text(json.dumps(revisions, indent=2) + "\n")
    print(f"Matched all {len(revisions)} dependency revisions in the manifest.")


def inspect_export() -> None:
    names, present, found = {0: ""}, set(), set()
    with EXPORT.open("rb") as src:
        header = json.loads(next(src))["meta"]
        for line in src:
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                piece = obj.get("str") or obj["num"]
                parent = names[piece["pre"]]
                names[obj["in"]] = (parent + "." if parent else "") + str(
                    piece["str"] if "str" in piece else piece["i"]
                )
            elif line.startswith(b'{"axiom":'):
                found.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)["thm"]
                name = names[thm["name"]]
                if name in THEOREMS:
                    require("value" in thm, f"Missing proof body for {name}")
                    present.add(name)
    require(present == set(THEOREMS), f"Missing exported theorems {set(THEOREMS) - present}")
    require(found == ALLOWED, f"Unexpected proof dependencies {found}")
    report = dict(header=header, theorems=sorted(present), axioms=sorted(found),
                  bytes=EXPORT.stat().st_size, sha256=sha(EXPORT))
    (LOGS / "export.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"Portable export contains {len(present)} requested theorem bodies and {sorted(found)}.")

def replay() -> None:
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=PROJECT, text=True).strip())
    tools = prefix / "bin"
    run("export", ["lake", "env", "leanexport", "StatementMatch", "--", *THEOREMS], to_file=EXPORT)
    inspect_export()
    run("kernel-export", [str(tools / "leanchecker"), "--from-export", str(EXPORT)])
    run("kernel-hardened", [str(tools / "leanchecker-paranoid"), "--from-export", str(EXPORT)])
    run("lean4lean", [str(tools / "lean4lean"), "--import", str(EXPORT)])
    types = LOGS / "nanoda-statements.txt"
    types.write_text("")
    cfg = CACHE / "nanoda.json"
    cfg.write_text(json.dumps({
        "export_file_path": str(EXPORT),
        "permitted_axioms": sorted(ALLOWED),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": False,
        "pp_output_path": str(types),
        "pp_declars": ["diestel_problem_four", "diestel_problem_four_complex"],
        "pp_options": {"proofs": False, "explicit": False, "universes": False, "width": 105},
        "print_success_message": True,
    }, indent=2))
    nano = run("nanoda", [str(tools / "nanoda_bin"), str(cfg)])
    require("with no errors" in nano, "Unexpected Nanoda output")
    for x in ["con-leche", "con-ron"]:
        run(x, [str(tools / x), str(EXPORT)])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clean", action="store_true", help="move the local project build aside first")
    parser.add_argument("--fetch", action="store_true", help="fetch the pinned Mathlib dependency cache")
    parser.add_argument("--external", action="store_true", help="replay the export with all bundled checkers")
    parser.add_argument("--fresh", action="store_true", help="also replay the entire import closure")
    opt = parser.parse_args()
    require(sys.version_info >= (3, 11), "Python 3.11 or later is required")
    start = datetime.datetime.now(datetime.UTC)
    print(f"Start {start.isoformat()}")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    for k, loc in {"LAKE_HOME": CACHE / "lake", "XDG_CACHE_HOME": CACHE,
                   "MATHLIB_CACHE_DIR": CACHE / "mathlib", "TMPDIR": CACHE / "tmp"}.items():
        loc.mkdir(parents=True, exist_ok=True)
        os.environ[k] = str(loc)
    os.environ.update(GIT_TERMINAL_PROMPT="0", MATHLIB_NO_CACHE_ON_UPDATE="1")
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    LOGS.mkdir(parents=True, exist_ok=True)
    files, imports = scan()
    inputs = files + [PROJECT / f for f in ["lake-manifest.json", "lakefile.toml", "lean-toolchain"]]
    inputs += [ROOT / "verification/Audit.lean", Path(__file__).resolve()]
    hashes = {str(f.relative_to(ROOT)): sha(f) for f in inputs}
    if opt.clean and BUILD.exists():
        require(not BUILD.is_symlink() and BUILD.resolve().is_relative_to(PROJECT), "Invalid build location")
        old_build = CACHE / ("build-before-" + start.strftime("%Y%m%dT%H%M%S%f"))
        BUILD.rename(old_build)
    run("toolchain", ["lean", "--version"])
    if opt.fetch:
        run("fetch", ["lake", "exe", "cache", "get", *imports])
    log = run("build", ["lake", "build"], check_clean=True)
    require("Build completed successfully" in log, "Build completion not recorded")
    if opt.clean:
        require(log.count("Built ") >= len(files), "Incomplete rebuild")
    check_build(files)
    audit = run("audit", ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                          "../verification/Audit.lean"], check_clean=True)
    require(audit.count("contains zero project constants") == 7, "Missing interface checks")
    require("diestel_problem_four uses [propext, Classical.choice, Quot.sound]" in audit,
            "Missing proof dependency report")
    (CACHE / "Print.lean").write_text("import StatementMatch\n" +
        "".join(f"#print axioms {n}\n" for n in THEOREMS))
    run("printed-axioms", ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                           str(CACHE / "Print.lean")], check_clean=True)
    if opt.external:
        replay()
    if opt.fresh:
        run("kernel-fresh", ["lake", "env", "leanchecker", "--fresh", "-v", "StatementMatch"])
    require(hashes == {str(f.relative_to(ROOT)): sha(f) for f in inputs}, "Inputs changed during verification")
    (LOGS / "inputs.sha256").write_text("".join(f"{h}  {p}\n" for p, h in hashes.items()))
    print(f"All requested checks passed at {datetime.datetime.now(datetime.UTC).isoformat()}.")


if __name__ == "__main__":
    main()
