# Mathematical Proof Spine — `GaussianFoundations.riemann : _root_.RiemannHypothesis`

> **Zero hype, kernel-linked.** Every definition and theorem below points directly to a Lean 4 (`v4.34.1`) module compiled independently in this repository with **`0 sorry`**, **`0` custom axioms** (`[propext, Classical.choice, Quot.sound]`), **`0` blanket `import Mathlib` monoliths**, and **`0` folder-level dependency cycles**.

---

## Executive Summary

In upstream [`constantterm/gln`](https://github.com/constantterm/gln), importing the Riemann Hypothesis via `Results/Main.lean` drags in **128,001 files**. Extracting the direct standalone cone and pruning all kernel-dead modules and converse/idelic side-branches leaves **530 strictly live Lean files** (`13,560` kernel-reachable constants, `370` live structs/inductives, `0` folder cycles).

Unlike classical analytic-number-theory proofs — and unlike [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean), which proves a *conditional* 7-file Landau criterion leaving a one-sided prime bound as an open assumption — `constantterm/gln`'s proof of Mathlib's built-in `_root_.RiemannHypothesis` is a **4-stage, 8-waist tower** that builds an axiomatic Arakelov / vector-bundle universe `World L` out of a discrete planar tensor-network complexity lower bound, develops synthetic Riemann–Roch and curve geometry inside `World L`, constructs a Lie quotient `Flow` of the idele class group $\mathrm{Class}(\mathbb{Q})$ with a faithful Lipschitz `Code`, deduces the smoothed Weil explicit inequality (`WeilBound ℚ`), and finishes with **Landau's nonnegativity theorem** + the **alternating Dirichlet $\eta$ integral**.

---

## The 8-Waist Architecture

### Stage A — Discrete Planar Tensor-Network Lower Bound (78 files, 78/78 live)

1. **Waist 1 — `Seed.Claim` (`GaussianModel/Foundations/PlanarCrossing/Defs.lean`, `PlanarCrossing/Main.lean`):**
   - **Statement:** `Seed.Claim := ¬ CrossingBuilt`, where `CrossingBuilt` asserts that for every $\delta > 0$ and $C \in \mathbb{R}$, for all sufficiently large $k$, there exists a family $\mathcal{F}$ of at most $2^{\delta k}$ thin integer 4-tensors (`IsThin δ k F`, meaning 4-tensor networks with side bonds $ab, cd \le 2^{(\theta+\delta)k}$, $bc, da \le 2^{(1-\theta+\delta)k}$ and narrow diagonal bonds $ac, bd \le 2^{\delta k}$) whose $2^{-Ck}$-approximate rational span (`nearSpan`) contains the 2-wire planar crossing tensor
     $$\mathrm{crossing}_{2^k}(x_0, x_1, x_2, x_3) = \mathbf{1}[x_0 = x_2 \land x_1 = x_3].$$
   - **How it is proved:** Pure discrete combinatorics and circuit/communication lower bounds across 78 live files: Batcher bitonic sorting networks (`SortingNetworks/`), planar graph drawings & planarity certificates (`PlanarityCertificate/`, `Drawing/`), Euler-characteristic divisions and planar cuts (`Division/`, `Cut/`), universal routing machines (`UniversalSystem/`, `Packing/`), and ribbon cutting (`RibbonCutting/`).

---

### Stage B — Circuit Complexity $\longrightarrow$ Axiomatic Arakelov Universe `World L` (111 files, 111/111 live)

2. **Waist 2 — Additive Complexity Measure Family (`CostComplexityMeasures/Main.lean`):**
   - **Theorem:** `Cost.nonempty_complexityMeasureFamily (K) (h : Seed.Claim) : Nonempty (ComplexityMeasureFamily K)`.
   - Converts the planar-crossing impossibility into a family of normalized matrix complexity functionals satisfying a strict lower bound (`1 < complexity`), an explicit upper bound on row merging, and a product inequality across places `v : P → AbsoluteValue K ℝ`.

3. **Waist 3 — Minimax Local Volumes (`Cube/Volumes/Main.lean`):**
   - **Theorem:** `Cube.hasVolumes (𝒞 : ComplexityMeasureFamily K) : HasVolumes K`.
   - Applies compactness + extreme-point selection (`exists_extreme`) and Sion-style `minimax` duality on spaces of matrix functionals (`volumes₀`, `volumes`) to extract exact additive place-by-place local volume functionals with strictly positive swap-displacement ratio $D = \sup \mathrm{ratios} > 0$.

4. **Waist 4 — Infinite-Site Ultraproduct & `ChargedBits` (`Cube/InfinitelyManySites/Main.lean`, `Cube/Main.lean`, `ChargedBits/Main.lean`):**
   - **Theorems:** `Cube.initialChargedBitModelsExist_of_seedClaim` and `TestsBoundedBy`'s `instance : ChargedBitModelsExist`.
   - Takes an ultraproduct (`UltraOn`) over growing finite sets of sites $T \subset \mathrm{Site}$ and finite sets of places $S$ of $\mathcal{O}_K$ to construct a concrete model $L : \mathrm{Lin}$ satisfying **`World L`** (`Defs/TensorSubobjectAxioms.lean`) equipped with:
     - `LargeMatrices K L` (compatible matrix representations at every site with pairwise-disjoint degree-1 prime divisors), and
     - `Charges L site C` (Boolean gate automorphisms + neutral Gaussian flags $q(\xi)$ with inner product $\langle \xi, \eta \rangle$ and finite 4th-moment / kurtosis bound).

---

### Stage C — Synthetic Algebraic Geometry inside `World L` $\longrightarrow$ `CodesGiveWeil` (260+ live files)

5. **Waist 5 — The Axiomatic Universe `World L` & `Flow` (`Defs/TensorSubobjectAxioms.lean`, `Flow/Defs.lean`, `Defs/Code.lean`):**
   - **`World L`** (108 lines): An abstract linear subobject lattice `L.Sub ι` with rank `rk`, uncountable independent tensor-factor sites `Site := ℝ` (`Sited`, `On S`, `rk_tens`), Arakelov-style `Divisors` (`vol`, `ht`, `deg = vol - ht`, `Bdl`, `SlopesLe`), and Harder–Narasimhan tensor slope stability (`slopes_tens`).
   - **`Flow`** (`Flow/Defs.lean`): A locally compact proper metric group $Z$ with continuous degree homomorphism $\mathrm{pos} : Z \to \mathbb{R}$ ($\mathrm{exp}\,z = e^{\mathrm{pos}\,z}$), compact kernel $\ker(\mathrm{pos})$, central isometric splitting $\mathbb{R} \hookrightarrow Z$, and Gleason–Montgomery–Zippin no-small-subgroups (`Z.Lie`).
   - **`Code L π`** (`Defs/Code.lean`): A uniformly continuous map $A : Z \to L.\mathrm{Sub}(\mathrm{Unit})$ with height growth $\mathrm{ht}(A(z)) \le C e^{\mathrm{pos}\,z}$ and Frobenius-like prime congruence modulo disjoint prime divisors $\mathrm{div}(p)$.

6. **Waist 6 — Synthetic Riemann–Roch, Virtual Curves & `CodesGiveWeil` (`Slopes/`, `Sheaves/`, `Places/`, `RiemannRoch/`, `Curve/`, `CodesAndCurves/`, `MovingDivisors/`, `Fibres/`, `Graphs/`, `Orbits/Main.lean`):**
   - **Instance:** `Orbits.codesGiveWeil : CodesGiveWeil`.
   - Inside any `World L`, develops Harder–Narasimhan slope filtrations, synthetic sheaves, Kakutani ultrafilter spaces of places (`L.Place`), synthetic Riemann–Roch cohomology bounds, virtual arithmetic curves `Curve L Z`, moving divisors, and symmetric bump profiles (`GraphBoxes`, `GraphHeights`).
   - Concludes that **any** faithful Lipschitz `Code` on a commutative Lie `Flow` $Z$ with independent primes satisfies **`Primes.WeilInequality`**: for every neighborhood $V \ni 1$, there exists a compactly supported nonnegative continuous bump $\psi$ supported in $V$ with $\int e^\sigma \psi = \int \psi > 0$ such that
     $$\sum_p \mathrm{pos}(p) \int_\sigma e^\sigma \psi(\sigma)\,\psi(\sigma \cdot p z^{-1})\,d\sigma \;\le\; \Bigl(\int \psi\Bigr)^2 e^{\mathrm{pos}\,z} + C\sqrt{e^{\mathrm{pos}\,z}}.$$

---

### Stage D — Ideles, Theta Ultralimit & the Landau Endgame $\longrightarrow$ `_root_.RiemannHypothesis` (78+ live files)

7. **Waist 7 — Idele Class Quotient `Flow` & `WeilBound K` (`Ideles/`, `Theta/Main.lean`, `Theta/WeilInequality.lean`):**
   - **Theorem:** `Theta.weilBound (K) [ChargedBitModelsExist] [CodesGiveWeil] : WeilBound K`.
   - From `(LargeMatrices K L, Charges)`, takes a `ModelUltralimit` (`Theta.exists_code`) producing a commutative Lie `Flow` $Z$, a continuous surjective quotient `q : Onto K Z` from `Ideles.Class K` whose kernel lands inside any congruence neighborhood $U(K, N)$, and a faithful Lipschitz `Code`.
   - Applying `CodesGiveWeil` and pulling the smoothed bump back along $q$ (`Theta.weilBound_of_flows`) yields **`WeilBound K`**: for every idele class character $\chi$ and $\varepsilon > 0$, there exists a compactly supported nonnegative bump $f$ concentrated within $\varepsilon$ of $(1, 0)$ such that
     $$\mathrm{slack}(f, C, z) \;=\; e^{\mathrm{pos}\,z}\!\int e^{\mathrm{pos}\,u} f(u)\,du + C e^{\mathrm{pos}\,z / 2} - \sum_v \log(\mathrm{pnorm}\,v)\, f(\mathrm{primeClass}\,v \cdot z^{-1}) \;\ge\; 0.$$

8. **Waist 8 — Landau Nonnegativity + Alternating Dirichlet $\eta$ $\longrightarrow$ `_root_.RiemannHypothesis` (`Hecke/Landau.lean`, `Hecke/WeilInequality.lean`, `Hecke/Zeta.lean`, `Assembly/RiemannHypothesis.lean`):**
   - **`HeckeCharacters₂.residue_rat`** (`Hecke/Zeta.lean`): Using the alternating Dirichlet $\eta$ integral $(1 - 2\cdot 2^{-s})\zeta(s) = s \int_U e^{-sx}\,dx > 0$ on $U = \bigcup_n (\log(2n+1), \log(2n+2)]$, proves that `1 : Hecke ℚ` has **no real zeros** on $(1/2, 1)$.
   - **`HeckeCharacters₂.landau` & `Residues.converges`** (`Hecke/Landau.lean`): Proves Landau's 1905 nonnegativity theorem for Laplace transforms — if $R \ge 0$ and the Laplace transform has no real pole in $(\beta, 1)$, it converges down to $\operatorname{Re}(s) > \beta$.
   - **`WeilBound.residue_eq_zero`** (`Hecke/WeilInequality.lean`): Applies `Residues.converges` to `slack f C z ≥ 0` with $\beta = 1/2$, forcing `(1 : Hecke ℚ).residue s = 0` for all $1/2 < \operatorname{Re}(s) < 1$.
   - **`HeckeCharacters₂.zeta` & `GaussianFoundations.riemann`** (`Hecke/Zeta.lean`, `Assembly/RiemannHypothesis.lean`): Analytically continues `series_rat` to Mathlib's `riemannZeta`, rules out zeros with $\operatorname{Re}(s) > 1/2$, reflects via Mathlib's functional equation `completedRiemannZeta_one_sub`, and inhabits Mathlib's exact **`_root_.RiemannHypothesis`**.

---

## Relation to `lsernau/grh-lean` (Level-2 Terminal-Waist Factorization)

Comparing this spine against our independently contracted 7-file spine of `lsernau/grh-lean` reveals an exact **Level-2 Terminal-Waist Factorization** (see [`observatory/rh_paths_observatory.html`](./observatory/rh_paths_observatory.html)):
- **Shared Analytic Functor ($q$):** Waist 8 (`Hecke/Landau.lean` + `Hecke/WeilInequality.lean` + `Hecke/Zeta.lean`) plays the exact same role as `lsernau`'s contracted `Waist.Landau` + `Waist.ThetaAndZeroDensity` + `Waist.OneSidedCriterion`.
- **The Exact Cut ($W$):** `lsernau` stops at the one-sided $O(x^{1/2})$ prime-error bound as an open assumption; `gln` discharges that exact slot unconditionally via Waists 1–7 (500+ live files).
