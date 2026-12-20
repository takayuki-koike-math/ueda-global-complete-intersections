"""Serial Lean build and axiom audit for this source snapshot."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent
src = root / "lean"
sources = {p.stem: p for p in sorted(src.glob("*.lean"), key=lambda p: p.stem)}
graph, checks, hashes = {}, [], []
for name, path in sources.items():
    text = path.read_text(encoding="utf-8")
    deps = re.findall(r"^(?:public )?import (\w+)\s*$", text, re.M)
    graph[name] = [d for d in deps if d in sources]
    audit = re.findall(r"^#print axioms (\S+)\s*$", text, re.M)
    if not audit:
        sys.exit(f"Missing axiom audit for {name}")
    checks.extend(audit)
    hashes.append(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  lean/{path.name}")
if not checks or len(checks) != len(set(checks)):
    sys.exit("Empty or duplicate audit entries")
order = list(TopologicalSorter(graph).static_order())
lines = [f"import {n}" for n in sources] + [f"#print axioms {n}" for n in checks]
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--check", action="store_true", help="check file lists only")
mode.add_argument("--refresh", action="store_true", help="regenerate audit and hashes")
args = parser.parse_args()
for name, values in [("Audit.lean", lines), ("SHA256SUMS", hashes)]:
    p = root / name
    contents = "\n".join(values) + "\n"
    if args.refresh:
        p.write_text(contents, encoding="utf-8", newline="\n")
    elif p.read_text(encoding="utf-8") != contents:
        sys.exit(f"{name} differs from the current Lean sources")
print(f"Sources: {len(order)} modules, {len(checks)} checks.", flush=True)
if args.check or args.refresh:
    sys.exit(0)

lean = os.environ.get("LEAN", "lean")
version = (root / "lean-toolchain").read_text().strip().split(":v")[-1]
installed = subprocess.check_output([lean, "--version"], text=True).strip()
print(installed, flush=True)
if f"version {version}," not in installed:
    sys.exit("Lean version does not match lean-toolchain")
out = root / ".build"
out.mkdir(exist_ok=True)
flags = [lean, "-DautoImplicit=false", "-DwarningAsError=true"]
run = os.environ.copy()
run.setdefault("LEAN_NUM_THREADS", "1")
deps = [str(Path(p).resolve()) for p in run.get("LEAN_PATH", "").split(os.pathsep) if p]
with tempfile.TemporaryDirectory(dir=out) as tmp:
    run["LEAN_PATH"] = os.pathsep.join([tmp, *deps])
    for i, n in enumerate(order, 1):
        print(f"[{i}/{len(order)}] {n}", flush=True)
        subprocess.run([*flags, "-o", str(Path(tmp) / (n + ".olean")), f"{n}.lean"],
                       env=run, cwd=src, check=True)
    result = subprocess.run([*flags, "Audit.lean"], cwd=root, env=run,
                            stdout=subprocess.PIPE, encoding="utf-8")
    (out / "audit.log").write_text(result.stdout, encoding="utf-8")
    result.check_returncode()
    reports = re.sub(r",\s*\n\s*", ", ", result.stdout).splitlines()
    if len(reports) != len(checks):
        sys.exit("Unexpected number of reports. Inspect .build/audit.log")
    for name, line in zip(checks, reports):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if not (line.startswith(prefix) and line.endswith("]") and
                set(line[len(prefix):-1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}):
            sys.exit(f"Unexpected axiom report for {name}: {line}")
    print(f"Verified {len(order)} modules and {len(checks)} axiom reports.")
