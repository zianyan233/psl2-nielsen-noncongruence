#!/bin/sh
# Run from project root: lake env sh verification/kernel.sh
set -eu
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_NUM_THREADS=1
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
for m in Spine Conic Sheet NoFull FullCRT Signed Words Tiny Lifts Irreducible Separation Conclusion; do
   printf 'Compiling %s\n' "$m"
   lean -j1 -R lean -o "$build/$m.olean" "lean/$m.lean" >"$build/$m.log" 2>&1 || { cat "$build/$m.log"; exit 1; }
   cat "$build/$m.log"
   if grep -E 'sorryAx|warning:|error:' "$build/$m.log"; then exit 1; fi
done
python3 - "$build" <<'PY'
from pathlib import Path
from sys import argv
import re
logs = "\n".join(f.read_text() for f in Path(argv[1]).glob("*.log"))
findings = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs)
assert "Chen.psl_noncongruence" in dict(findings)
for name, axioms in findings:
    assert set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
print(f"OK: {len(findings)} standard-only axiom reports.")
PY
