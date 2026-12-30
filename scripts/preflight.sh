#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

HYGIENE_ONLY=0
if [[ "${1:-}" == "--hygiene-only" ]]; then
  HYGIENE_ONLY=1
fi

# 1. Static hygiene: 0 blanket `import Mathlib`, 0 `sorry`/`admit`, 0 custom `axiom`, 0 folder cycles, <=900 lines/file
python3 - <<'PY'
import os, re, sys, collections
from pathlib import Path

root = Path.cwd()
src = root / "GaussianModel" / "Foundations"
files = sorted(src.rglob("*.lean"))
if not files:
    print("FAIL: no .lean files under GaussianModel/Foundations", file=sys.stderr)
    sys.exit(1)

monoliths = []
sorries = []
axioms = []
oversized = []
adj = collections.defaultdict(set)

for fp in files:
    txt = fp.read_text(encoding="utf-8", errors="replace")
    lines = txt.splitlines()
    rel = fp.relative_to(root).as_posix()
    if len(lines) > 900:
        oversized.append((rel, len(lines)))
    if re.search(r"^(?:public\s+|private\s+|meta\s+)?import\s+Mathlib\s*$", txt, re.M):
        monoliths.append(rel)
    # Strip line comments before scanning for sorry/axiom
    code_only = "\n".join(re.sub(r"--.*", "", l) for l in lines)
    if re.search(r"\b(?:sorry|admit)\b", code_only):
        sorries.append(rel)
    if re.search(r"^\s*(?:private\s+|protected\s+)?axiom\s+", code_only, re.M):
        axioms.append(rel)
    u = fp.relative_to(src).parts[0]
    for im in re.findall(r"^import\s+GaussianModel\.Foundations\.([A-Za-z0-9_.]+)", txt, re.M):
        v = im.split(".")[0]
        if u != v:
            adj[u].add(v)

# Tarjan SCC for folder cycles
nodes = sorted(set(adj.keys()) | {v for s in adj.values() for v in s})
idx = [0]; indices = {}; low = {}; stack = []; on_stack = set(); cycles = []
def strong(v):
    indices[v] = low[v] = idx[0]; idx[0] += 1
    stack.append(v); on_stack.add(v)
    for w in sorted(adj[v]):
        if w not in indices: strong(w); low[v] = min(low[v], low[w])
        elif w in on_stack: low[v] = min(low[v], indices[w])
    if low[v] == indices[v]:
        comp = []
        while True:
            w = stack.pop(); on_stack.remove(w); comp.append(w)
            if w == v: break
        if len(comp) > 1:
            cycles.append(sorted(comp))
for n in nodes:
    if n not in indices: strong(n)

# Verify locked target statement presence in Assembly/RiemannHypothesis.lean
rh_file = src / "Assembly" / "RiemannHypothesis.lean"
rh_txt = rh_file.read_text(encoding="utf-8") if rh_file.exists() else ""
has_target = bool(re.search(r"theorem\s+riemann\s*:\s*_root_\.RiemannHypothesis\s*:=", rh_txt))

errs = []
if monoliths: errs.append(f"blanket import Mathlib in {len(monoliths)} file(s): {monoliths[:5]}")
if sorries: errs.append(f"sorry/admit found in {len(sorries)} file(s): {sorries[:5]}")
if axioms: errs.append(f"custom axiom found in {len(axioms)} file(s): {axioms[:5]}")
if oversized: errs.append(f"files >900 lines: {oversized[:5]}")
if cycles: errs.append(f"folder cycles detected: {cycles}")
if not has_target: errs.append("locked theorem `riemann : _root_.RiemannHypothesis` missing from Assembly/RiemannHypothesis.lean")

if errs:
    for e in errs:
        print(f"PREFLIGHT FAIL: {e}", file=sys.stderr)
    sys.exit(1)

print(f"PREFLIGHT HYGIENE PASS: {len(files)} files, 0 import Mathlib, 0 sorry, 0 custom axioms, 0 folder cycles, locked target intact.")
PY

if [[ "$HYGIENE_ONLY" -eq 1 ]]; then
  exit 0
fi

# 2. Full Lean build + kernel reachability & axiom audit
LAKE_BIN="${LAKE_BIN:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
"$LAKE_BIN" build GaussianModel.Foundations.Assembly.RiemannHypothesis
AUDIT_OUT="$("$LAKE_BIN" env lean scripts/audit_rh_cone.lean)"
echo "$AUDIT_OUT" | head -n 45

echo "$AUDIT_OUT" | grep -q "Axioms (3): \[propext, Classical.choice, Quot.sound\]" || {
  echo "PREFLIGHT FAIL: unexpected axiom set!" >&2
  exit 1
}
echo "$AUDIT_OUT" | grep -q "Dead (0-reachable) project modules: 0" || {
  echo "PREFLIGHT FAIL: dead (0-reachable) project modules detected!" >&2
  exit 1
}
echo "PREFLIGHT FULL PASS"
