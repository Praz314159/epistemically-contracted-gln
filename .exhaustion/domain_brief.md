# Epistemic Contraction Domain Brief — `epistemically-contracted-gln` (Stage 1: `_root_.RiemannHypothesis`)

## 1. Locked Target & Zero-Drift Invariant (`hNoDrift`)
- **Locked Target Constant:** `GaussianFoundations.riemann : _root_.RiemannHypothesis` in `GaussianModel/Foundations/Assembly/RiemannHypothesis.lean`.
- **Target Statement:** Mathlib's built-in `_root_.RiemannHypothesis` — ZERO weakening, ZERO custom re-statement, ZERO `sorry`, ZERO custom axioms (strictly `[propext, Classical.choice, Quot.sound]`).
- **Protected Infrastructure (NEVER EDIT):** `.exhaustion/harness.toml`, `scripts/audit_rh_cone.lean`, `scripts/preflight.sh`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`.

## 2. What Counts as Real Epistemic Contraction (and What Gets Rejected!)
Our goal is **ontological & conceptual contraction** of the live 530-file proof graph — NOT syntactic tactic-golfing!
- **REAL CONTRACTION (ACCEPTED):**
  - **`RE_BASIS`:** Replacing bespoke, over-general AI-generated subsystems with canonical Mathlib definitions and theorems (e.g., replacing general number-field `Hecke/LFunctions/*` ideal-lattice machinery with Mathlib's built-in `riemannZeta` + `DirichletCharacter.LFunction` for $K = \mathbb{Q}$).
  - **`SUBSUME`:** Collapsing redundant intermediate generalizations (e.g., $K$-generality used only at $K = \mathbb{Q}$), duplicated boilerplate structs (`Fits`, `Par`, `Passes`, `Bounds`, `Rules`, `Good`), or dead internal declarations inside live modules.
  - **`FACTOR`:** Splitting tangled multi-concept files into clean orthogonal textbook pillars (like separating pure analysis from number theory), or merging hyper-fragmented 15–50 line micro-files into cohesive conceptual modules (`<= 600` LOC each).
  - **`CRYSTALLIZE`:** Pruning any newly exposed 0%-reachable modules or unused Mathlib imports so `dead_modules == 0`, `folder_cycles == 0`, and `mathlib_monoliths == 0` hold after every wave.
- **TACTIC GOLF (AUTOMATICALLY REJECTED BY GATE 1 & AUDITOR):**
  - Cramming multi-line proofs into unreadable `;`-chained one-liners or obscure metavariable packing (`?a`, `flip ?_`) that leaves `live_constants` and `live_structs` unchanged.
  - Introducing `import Mathlib` monoliths, folder cycles, `sorry`, custom axioms, or >900-line mega-files.

## 3. Priority Narrow-Waist Contraction Queue (Stage 1 Live Subsystems)
Every subsystem below exports only **1–4 modules** to the rest of the proof — treat each subsystem's external exports as a crisp boundary contract so contraction stays surgical and fast to compile:

1. **Priority 1 — `Hecke/` (28 live files, ~4,200 LOC, 551 live constants; exports ONLY `Hecke.Defs`, `Hecke.Equidistribution`, `Hecke.WeilInequality`, `Hecke.Zeta`):**
   - `Assembly/RiemannHypothesis.lean` ONLY instantiates `K = ℚ` and the trivial character `1 : Hecke ℚ`!
   - Yet `Hecke/LFunctions/` (15 files, ~2,500 LOC) builds general number-field Hecke $L$-functions, ideal-lattice Poisson summation, Dirichlet unit theorem, regulators, and Gamma kernels.
   - **Target `RE_BASIS`:** Replace the general number-field `Hecke/LFunctions/*` machinery for `K = ℚ` directly with Mathlib's `riemannZeta` (for `WeilBound ℚ → _root_.RiemannHypothesis`) and Mathlib's `DirichletCharacter.LFunction` (for `HeckeEquidistribution ℚ`), keeping the `Theta` / `Assembly` interface clean and slashing live files, live constants, and live structs dramatically!
2. **Priority 2 — `Ideles/` (13 live files, ~2,100 LOC, 363 live constants):**
   - Once `Hecke/` specializes cleanly to `K = ℚ`, check what parts of `Ideles/` simplify over `ℚ` (where $\mathcal{O}_{\mathbb{Q}} = \mathbb{Z}$, one infinite place `ℝ`, finite places are primes `p`, and `Class ℚ` has a direct concrete structure!).
3. **Priority 3 — `Orbits/` (14 live files, ~1,600 LOC, 258 live constants; exports ONLY `Orbits.Main`):**
   - Consolidate micro-files and tighten the `CodesGiveCurves → CodesGiveWeil` bridge.
4. **Priority 4 — `PlanarCrossing/` (78 live files, ~12,600 LOC, 1,860 live constants, ~100 structs; exports ONLY `PlanarCrossing.Main` and `PlanarCrossing.ApproximateSpans`):**
   - Unify repeated gadget structs (`Fits`, `Par`, `Passes`, `Setup`) and consolidate hyper-fragmented micro-files while preserving `Seed.claim : ¬ CrossingBuilt` cleanly.
5. **Priority 5 — `Cube/` (39f, exports `Cube.Main`), `CostComplexityMeasures/` (34f, exports `Defs`, `Main`), `Theta/` (37f, exports `Theta.Main`), `Graphs/` (45f, exports `Basic`, `Main`), and low-density core clusters (`Classes` 56%, `Defs` 56%, `Statement` 52%, `Ultralimits` 60%).**

## 4. Verification Discipline
Before finishing any wave in your worktree, run:
- `lake build GaussianModel.Foundations.Assembly.RiemannHypothesis`
- `lake env lean scripts/audit_rh_cone.lean`
- `./scripts/preflight.sh --hygiene-only`
Confirm `0 errors`, `0 sorry`, `Axioms (3): [propext, Classical.choice, Quot.sound]`, `Dead (0-reachable) project modules: 0`, `0 folder cycles`, `0 import Mathlib`, and strict improvement in live constants, live structs, or genuine live LOC!
