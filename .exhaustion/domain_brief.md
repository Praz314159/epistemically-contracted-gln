# Epistemic Contraction Domain Brief — `epistemically-contracted-gln` (Stage 1: `_root_.RiemannHypothesis`)

## 1. Locked Target & Zero-Drift Invariant (`hNoDrift`)
- **Locked Target Constant:** `GaussianFoundations.riemann : _root_.RiemannHypothesis` in `GaussianModel/Foundations/Assembly/RiemannHypothesis.lean`.
- **Target Statement:** Mathlib's built-in `_root_.RiemannHypothesis` — ZERO weakening, ZERO custom re-statement, ZERO `sorry`, ZERO custom axioms (strictly `[propext, Classical.choice, Quot.sound]`).
- **Protected Infrastructure (NEVER EDIT):** `.exhaustion/harness.toml`, `scripts/audit_rh_cone.lean`, `scripts/preflight.sh`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`.

## 2. Current Post-A2 State & What Has Already Been Contracted
From the 586-file upstream cone (`9,201` Lake jobs, `31` blanket `import Mathlib`), we are now at:
- **498/498 live files (0 dead modules, 0 folder cycles, 0 Mathlib monoliths)**
- **4,409 Lake jobs**, **3,637 imported Mathlib modules** (`1,199` direct imports)
- **12,982 / 17,274 live constants (`75.2%`)**, **354/361 live structs**, **62,276 code LOC**

Completed contractions (do not re-do):
- **Wave 1 (`RE_BASIS` Hecke):** Replaced general number-field `Hecke/LFunctions/*` and `Statement/` with Mathlib's `riemannZeta` + `DirichletCharacter.LFunction` (`-422` live consts, `-10` structs, `-18` files).
- **Wave 2 (`RE_BASIS` Hecke):** Replaced `CompactDual` C*-algebra Gelfand duality with finite congruence quotients (`-11` live consts, `-19` imported Mathlib, `-3` files).
- **Wave 3 (`SUBSUME` Limit):** Excised phantom `HasSwaps`/`Ext.Natural`/`Power`/`Factors`/`PreFactor` cone (`-83` live consts, `-6` structs, `-4` files).
- **Wave A2 (`RE_BASIS` concrete `ℚ` across `Ideles`, `Hecke`, `Theta`, `ChargedBits`, `Cube`, `Assembly`):** Eliminated `NumberField K`, `HeightOneSpectrum`, `AdeleRing`, `IdeleClassGroup`, `Minkowski`, `mixedEmbedding`, and `CharacterModule`, specializing directly to concrete `ℚ` (`Class := ℝˣ × ℤ̂ˣ`), slashing `-245` Lake jobs, `-238` imported Mathlib, `-68` direct Mathlib, `-7` files, `-61` live constants.

## 3. What Counts as Real Epistemic Contraction (and What Gets Rejected)
Our goal is **ontological, architectural, and conceptual contraction** across the 498-file proof graph — NOT syntactic tactic-golfing!
- **REAL CONTRACTION (ACCEPTED):**
  - **Horizontal `FACTOR` (Cross-Pillar Primitives):** Discover and extract a single canonical shared abstraction when 2+ silos independently reinvent the same mathematical object (e.g., valued modular lattices + excess metrics + completions, or $\mathbb{R}$-filtered spectral laws).
  - **`RE_BASIS` & Dependency `CRYSTALLIZE`:** Eliminate exotic/unrelated Mathlib dependencies (`imported_mathlib <= -15` or `direct_mathlib <= -5`) and replace bespoke constructions with canonical elementary or Mathlib structures.
  - **`CLEAN_ROOM_WAIST`:** Re-prove a narrow-waist theorem cleanly from first principles with dramatically fewer intermediate structs/constants, **subject to verifying mathematical feasibility first via Role 1.5 Probe**.
  - **`SUBSUME`:** Delete dead waist fields, unused record/class fields, redundant intermediate wrapper layers, and dead constants inside low-density live modules (`<= 60%` live).
- **TACTIC GOLF (AUTOMATICALLY REJECTED BY GATE 1 & AUDITOR):**
  - Cramming multi-line proofs into `;`-chained one-liners or obscure metavariable packing without ontological or dependency reduction.
  - Introducing `import Mathlib`, folder cycles, `sorry`, custom axioms, dead modules, or >900-line files.

## 4. High-Leverage Conceptual & Architectural Seams (Post-A2 Queue)
Do NOT camp in already-contracted `Hecke`/`Ideles`/`Limit`. Prioritize genuine cross-cutting and core-pillar contractions:

1. **Bloated & Exotic Mathlib Headers (`CRYSTALLIZE` / `RE_BASIS` — multi-subsystem):**
   - 20+ files carry 20–55 copy-pasted boilerplate Mathlib imports, dragging in unrelated subtrees (`Mathlib.Analysis.ODE.Basic` in `Cube/Centre/LatticeBuilding.lean`, `Mathlib.GroupTheory.Coxeter.Inversion` in `RiemannRoch/Stage/Main.lean` and `PlanarCrossing/PlaneNetworks.lean`, `Probability.ConditionalProbability` in `Ideles/TestFunctions.lean`, `VectorMeasure.Integral` in `Slopes/ConvexAnalysis.lean`, `VectorMeasure.Decomposition.Lebesgue` in `Flag/Tails.lean`, `Gamma.Basic` in `Cube/Volumes/LatticeSquare.lean`).
   - Stripping unused copy-pasted headers and replacing 1-line exotic dependencies with elementary proofs can slash hundreds of transitive Mathlib modules and Lake build jobs cleanly!
2. **Dead Waist Surface & Low-Density Modules (`SUBSUME` across `Graphs/`, `Places/`, `RiemannRoch/`):**
   - `Graphs/Main.lean` (50% live): `Curve.excess_sections_le_modulus` is kernel-dead; `Graphs/Boxes/Main.lean` (42.9% live): 5 fields of `class GraphBoxes` (`isEven`, `continuous`, `smul`, `Λ_eq`, and `thin` outside `thin_lipschitz`) + `eventually_formula` are unused.
   - `Places/QuotientProducts.lean` (21.4% live, 3/14) and `RiemannRoch/Statement.lean` (47.8% live, 32/67) carry heavy unused waist baggage.
3. **Horizontal `FACTOR` — Valued Modular Lattices & Completions (`Cube`, `Building`, `Graphs`, `Flag`, `Slopes`, `RiemannRoch`):**
   - Five pillars independently define modular lattices with real-valued rank/degree, an excess/defect pseudo-metric, and completions (`RankLattice`, `Building`, `HarderNarasimhanLattice`, `Lat L`, `Cone`). Probe whether extracting a single clean `ValuedLattice` / `ExcessMetric` primitive genuinely collapses duplicated lemmas and structs across >=2 pillars without introducing folder cycles.
4. **Horizontal `FACTOR` — $\mathbb{R}$-Filtered Spectral Laws (`Flag`, `Slopes`, `Places`):**
   - Three pillars independently implement monotone $\mathbb{R}$-filtrations / tail distributions / spectral measures. Check whether a shared canonical `FiltrationLaw` abstraction unifies them.
5. **Deep Core Pillars (`PlanarCrossing/` 78f, `Cube/` 39f, `Theta/` 34f, `CostComplexityMeasures/` 34f, `Graphs/` 45f, `RiemannRoch/` 41f, `Places/` 22f):**
   - Always check `ledger/obstructions.jsonl` before proposing a `CLEAN_ROOM_WAIST` leap on `PlanarCrossing` (`SwapArrayLowerBound`), `Charges`, or `Places/Kakutani`.
   - Look for genuine structural unifications inside `PlanarCrossing/` (78f, 1,860 live consts, ~100 structs with repeated `Fits`/`Par`/`Passes`/`Setup`), `RiemannRoch/` (41f, 1,100+ live consts), `Graphs/` (45f), `Theta/` (34f), `CostComplexityMeasures/` (34f), and `Cube/` (39f).

## 5. Verification Discipline
Before finishing any wave in your worktree, run:
- `lake build GaussianModel.Foundations.Assembly.RiemannHypothesis`
- `lake env lean scripts/audit_rh_cone.lean`
- `./scripts/preflight.sh --hygiene-only`
Confirm `0 errors`, `0 sorry`, `Axioms (3): [propext, Classical.choice, Quot.sound]`, `Dead (0-reachable) project modules: 0`, `0 folder cycles`, `0 import Mathlib`, and strict ontological or Mathlib-dependency improvement!
