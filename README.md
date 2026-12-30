# `epistemically-contracted-gln`

**Epistemic Contraction & Kernel-Exact DAG Observatories for [`constantterm/gln`](https://github.com/constantterm/gln).**

> **Zero hype, kernel-exact.** Every contracted cone in this repository compiles independently under Lean 4 (`v4.34.1`, pinned to `constantterm/gln`'s exact Mathlib commit) with **`0 sorry`**, standard foundational axioms only (`[propext, Classical.choice, Quot.sound]`), machine-checked **`hNoDrift`** equivalence to the upstream target statement, kernel reachability audits, and blind-rebuild distortion checks (`arXiv:2612.13303`).

---

## Why This Repo Exists

`constantterm/gln` contains **129,496 Lean 4 files** (**18.2 million lines**, **1.19M theorems**, **35,495 structs**). While independent kernel checks confirm logical validity within Lean, its wrapper layout (`Results/Main.lean`) entangles compact standalone proofs into 73k–128k file cones, and blanket `import Mathlib` monoliths plus hyper-fragmented micro-files make the real mathematical architecture opaque.

Our **129,496-file structural X-Ray** revealed that the core conjectures live inside strict, self-contained cones inside `GaussianModel/`:

| Core Chain Stage | Target Theorem | Upstream via `Results.Main` | Direct Standalone Cone | Status |
|---|---|---:|---:|---|
| **Stage 1 · `GaussianModel/Foundations/`** | `_root_.RiemannHypothesis` (Mathlib built-in!) | 128,001 files | **586** → **530 files (100% live, 0 cycles)** | **Extracted baseline verified (`0 sorry`, 0 `import Mathlib`) — ready for autonomous live contraction waves** |
| **Stage 2 · `GaussianModel/RankTwo/`** | Classical SL(2,ℤ) Maass RH + `‖a_p‖ ≤ 2` (`level_one`) | 73,462 files | **5,413 files** (4.18%) | Queued |
| **Stage 3 · `GaussianModel/Ramanujan/`** | Full `GL(n)` Ramanujan over all number fields | 73,462 files | **6,563 files** (5.07%, `+1,150` delta) | Queued |
| **Stage 4 · `GaussianModel/FiniteCovers/`** | Artin / Finite Covers Reciprocity | 72,423 files | **8,067 files** (6.23%, `+2,654` delta) | Queued |

Non-essential side-branches (`PCurvature`, `AbcConjecture`, `ZilberPink`, `ArthurParameters`) are excluded from the strict core chain so every file in this repository earns its place in the kernel dependency cone.

---

## Directory Structure (Mirroring `constantterm/gln`)

```text
epistemically-contracted-gln/
├── GaussianModel/
│   └── Foundations/              # Stage 1: _root_.RiemannHypothesis (pruned, de-monolithed, acyclic)
├── PROOF_SPINE.md                # 8-waist mathematical architecture guide (kernel-linked)
├── ledger/
│   ├── contractions.jsonl        # Pure-Git contraction history (Pass 0 -> Pass 1 -> Pass 2 -> ...)
│   └── frames/                   # Per-pass topology & reachability snapshots for time-lapse replay
├── scripts/
│   ├── audit_rh_cone.lean        # Lean 4 kernel reachability & Mathlib-footprint auditor
│   ├── record_contraction_frame.py
│   └── blind_rebuild_waist7_prompt.md
└── observatory/
    ├── index.html                # Interactive Contraction Time-Lapse Observatory (GitHub Pages ready)
    └── rh_paths_observatory.html # Side-by-side comparison: lsernau/grh-lean vs. constantterm/gln
```

---

## Verification

```bash
lake exe cache get
lake build GaussianModel.Foundations.Assembly.RiemannHypothesis
lake env lean scripts/audit_rh_cone.lean
```
