import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Chebyshev
import GaussianModel.Foundations.Ideles.Boxes
import GaussianModel.Foundations.Hecke.Measures

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set Complex
open scoped Classical

private theorem exists_linear_real (f : ℝ → Circle) (h0 : f 0 = 1)
    (hadd : ∀ x y, f (x + y) = f x * f y) (c : Continuous f) :
    ∃ τ : ℝ, ∀ t, f t = Circle.exp (τ * t) := by
  have hre0 : (0 : ℝ) < ((f 0 : Circle) : ℂ).re := by simp [h0]
  have hcont_re : Continuous fun t => ((f t : Circle) : ℂ).re :=
    continuous_re.comp (continuous_subtype_val.comp c)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont_re.continuousAt.eventually (lt_mem_nhds hre0))
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hpos {t : ℝ} (ht : |t| ≤ δ) : 0 < ((f t : Circle) : ℂ).re :=
    hball (by simpa [Real.dist_eq, δ] using ht.trans_lt (half_lt_self hε))
  let g (t : ℝ) : ℝ := Complex.arg (f t : ℂ)
  have hg_exp (t : ℝ) : Circle.exp (g t) = f t := Circle.exp_arg (f t)
  have hg_bd {t : ℝ} (ht : |t| ≤ δ) : |g t| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hpos ht))
  have hg_cont {t : ℝ} (ht : |t| ≤ δ) : ContinuousAt g t :=
    ContinuousAt.comp (g := Complex.arg) (f := fun s => (f s : ℂ))
      (Complex.continuousAt_arg (Or.inl (hpos ht)))
      (continuous_subtype_val.comp c).continuousAt
  have hg_zero : g 0 = 0 := by simp [g, h0]
  have hg_add {x y : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) (hxy : |x + y| ≤ δ) :
      g (x + y) = g x + g y := by
    have h1 := abs_lt.1 (hg_bd hx)
    have h2 := abs_lt.1 (hg_bd hy)
    have heq : f (x + y) = Circle.exp (g x + g y) := by
      rw [hadd, ← hg_exp x, ← hg_exp y, Circle.exp_add]
    calc g (x + y) = Complex.arg (Circle.exp (g x + g y) : ℂ) := by simp [g, heq]
      _ = g x + g y := Circle.arg_exp (by linarith) (by linarith)
  have hg_neg {x : ℝ} (hx : |x| ≤ δ) : g (-x) = -g x := by
    have h := hg_add (x := x) (y := -x) hx (by simpa using hx) (by simp [hδ.le])
    rw [add_neg_cancel, hg_zero] at h
    linarith
  have hg_nsmul {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) (hn : n * t ≤ δ) : g (n * t) = n * g t := by
    induction n with
    | zero => simp [hg_zero]
    | succ n ih =>
      have hn' : (n : ℝ) * t + t ≤ δ := by
        rw [Nat.cast_succ, add_mul, one_mul] at hn; exact hn
      have hnt : (n : ℝ) * t ≤ δ := by linarith
      have h1 : |((n : ℝ) * t)| ≤ δ := by rwa [abs_of_nonneg (by positivity)]
      have h2 : |t| ≤ δ := by
        rw [abs_of_nonneg ht0]
        have : 0 ≤ (n : ℝ) * t := by positivity
        linarith
      have h3 : |((n : ℝ) * t) + t| ≤ δ := by
        rw [abs_of_nonneg (by positivity)]; exact hn'
      rw [Nat.cast_succ, add_mul, one_mul, hg_add h1 h2 h3, ih hnt]
      ring
  let τ : ℝ := g δ / δ
  have hg_lin_nonneg {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ δ) : g t = τ * t := by
    let u (n : ℕ) : ℝ := (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) * (δ / (n + 1 : ℝ))
    have hu_eq (n : ℕ) : g (u n) = τ * u n := by
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hdiv : 0 ≤ δ / (n + 1 : ℝ) := by positivity
      have hfl : (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) ≤ n + 1 := by
        refine (Nat.floor_le (by positivity)).trans ?_
        calc (n + 1 : ℝ) * (t / δ) ≤ (n + 1 : ℝ) * 1 := by gcongr; exact (div_le_one hδ).2 htδ
          _ = n + 1 := mul_one _
      have hu_le : u n ≤ δ := by
        dsimp only [u]
        calc (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) * (δ / (n + 1 : ℝ))
            ≤ (n + 1 : ℝ) * (δ / (n + 1 : ℝ)) := by gcongr
          _ = δ := mul_div_cancel₀ δ hn1.ne'
      have hstep := hg_nsmul hdiv ⌊(n + 1 : ℝ) * (t / δ)⌋₊ hu_le
      have hfull := hg_nsmul hdiv (n + 1)
        (by rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ δ hn1.ne'])
      rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ δ hn1.ne'] at hfull
      have hbase : g (δ / (n + 1 : ℝ)) = τ * (δ / (n + 1 : ℝ)) := by
        dsimp only [τ]
        have : g (δ / (n + 1 : ℝ)) = g δ / (n + 1 : ℝ) := eq_div_of_mul_eq hn1.ne' (by linarith)
        rw [this]; field_simp [hδ.ne']
      dsimp only [u]
      rw [hstep, hbase]; ring
    have hu_tendsto : Tendsto u atTop (𝓝 t) := by
      refine Metric.tendsto_atTop.2 fun r hr => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (δ / r)
      refine ⟨N, fun n hn => ?_⟩
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hfl_le : (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) ≤ (n + 1 : ℝ) * (t / δ) :=
        Nat.floor_le (by positivity)
      have hfl_gt : (n + 1 : ℝ) * (t / δ) - 1 < (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * (t / δ))]
      have hub : u n ≤ t := by
        dsimp only [u]
        calc (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) * (δ / (n + 1 : ℝ))
            ≤ ((n + 1 : ℝ) * (t / δ)) * (δ / (n + 1 : ℝ)) := by gcongr
          _ = t := by field_simp [hδ.ne', hn1.ne']
      have hlb : t - δ / (n + 1 : ℝ) < u n := by
        dsimp only [u]
        calc t - δ / (n + 1 : ℝ) = ((n + 1 : ℝ) * (t / δ) - 1) * (δ / (n + 1 : ℝ)) := by
              field_simp [hδ.ne', hn1.ne']
          _ < (⌊(n + 1 : ℝ) * (t / δ)⌋₊ : ℝ) * (δ / (n + 1 : ℝ)) := by gcongr
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hub), neg_sub]
      have hnN : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      calc t - u n < δ / (n + 1 : ℝ) := by linarith
        _ < r := (div_lt_iff₀ hn1).2 (by nlinarith [(div_lt_iff₀ hr).1 hN])
    have ht_abs : |t| ≤ δ := by rwa [abs_of_nonneg ht0]
    exact tendsto_nhds_unique ((hg_cont ht_abs).tendsto.comp hu_tendsto)
      ((((continuous_const.mul continuous_id).tendsto t).comp hu_tendsto).congr
        fun n => (hu_eq n).symm)
  have hf_small {t : ℝ} (ht : |t| ≤ δ) : f t = Circle.exp (τ * t) := by
    rw [← hg_exp t]
    congr 1
    rcases le_total 0 t with h0 | h0
    · exact hg_lin_nonneg h0 (by rwa [abs_of_nonneg h0] at ht)
    · have h1 := hg_lin_nonneg (neg_nonneg.2 h0) (by rwa [abs_of_nonpos h0] at ht)
      rw [hg_neg ht] at h1
      linarith
  have hf_nsmul (n : ℕ) (x : ℝ) : f (n * x) = f x ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]
  refine ⟨τ, fun t => ?_⟩
  let n : ℕ := ⌈|t| / δ⌉₊ + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsmall : |t / n| ≤ δ := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hceil : |t| / δ ≤ (⌈|t| / δ⌉₊ : ℝ) := Nat.le_ceil _
    have : |t| ≤ (⌈|t| / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).1 hceil
    dsimp only [n]; push_cast; nlinarith
  have htn : (n : ℝ) * (t / n) = t := mul_div_cancel₀ t hn_pos.ne'
  rw [← htn, hf_nsmul, hf_small hsmall, ← Circle.exp_natCast_mul]
  congr 1; ring

def normChar (τ : ℝ) : Class →ₜ* Circle :=
  ⟨.mk' (fun z => Circle.exp (τ * pos z)) (by simp [mul_add]),
    Circle.exp.continuous.comp (continuous_pos.const_mul τ)⟩

@[simp]
theorem normChar_coe (τ : ℝ) (z : Class) : normChar τ z = Circle.exp (τ * pos z) := rfl

theorem normChar_apply (τ : ℝ) (z : Class) :
    (normChar τ z : ℂ) = exp (τ * I * pos z) :=
  (Circle.coe_exp _).trans (by simp [mul_right_comm])

theorem normChar_primeClass (τ : ℝ) (p : Place) :
    (normChar τ (primeClass p) : ℂ) = (pnorm p : ℂ) ^ (τ * I) := by
  rw [normChar_apply, pos_primeClass,
    cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_lt_pnorm p).ne_bot), natCast_log, mul_comm]

private theorem norm_nat_eq_zpow (p : Place) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p.1])‖ = (pnorm p : ℝ) ^ (-(n.factorization p.1 : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn), Padic.valuation_natCast,
    ← Nat.factorization_def n p.2]

private theorem norm_nat_eq_one_of_not_dvd (p : Place) {m : ℕ} (h : ¬(p.1 ∣ m)) :
    ‖(m : ℚ_[p.1])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.2 (p.2.coprime_iff_not_dvd.2 h)

private def natIdele (a : ℕ) (ha : 0 < a) : Idele :=
  diag (.mk0 (a : ℚ) (Nat.cast_ne_zero.2 ha.ne')) * realIdele (Real.log a) *
    ∏ p ∈ (finite_pnorm_le a).toFinset, primeIdele p ^ (-(a.factorization p.1 : ℤ))

private theorem ev_natIdele (a : ℕ) (ha : 0 < a) (p : Place) :
    ev p (natIdele a ha).1 = (a : ℚ_[p.1]) * (p.1 : ℚ_[p.1]) ^ (-(a.factorization p.1 : ℤ)) := by
  let S := (finite_pnorm_le a).toFinset
  have hprod : ev p (∏ q ∈ S, primeIdele q ^ (-(a.factorization q.1 : ℤ))).1 =
      (p.1 : ℚ_[p.1]) ^ (-(a.factorization p.1 : ℤ)) := by
    rw [Units.coe_prod, map_prod]
    by_cases hp : p ∈ S
    · rw [Finset.prod_eq_single p]
      · simp
      · intro q _ hne; simp [ev_primeIdele_ne hne.symm]
      · exact fun h => absurd hp h
    · have hndvd : ¬(p.1 ∣ a) := fun hd => hp <|
        (finite_pnorm_le a).mem_toFinset.2 (mod_cast Nat.le_of_dvd ha hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero, neg_zero, zpow_zero]
      exact Finset.prod_eq_one fun q hq => by
        have hne : p ≠ q := fun e => hp (e ▸ hq)
        simp [ev_primeIdele_ne hne]
  dsimp only [S] at hprod
  simp only [natIdele, Units.val_mul, map_mul, diag_val, ev_algebraMap, Units.val_mk0,
    Rat.cast_natCast, ev_realIdele, mul_one, hprod]

private theorem arch_natIdele (a : ℕ) (ha : 0 < a) : arch (natIdele a ha).1 = 1 := by
  simp only [natIdele, Units.val_mul, Units.coe_prod, map_mul, map_prod, diag_val, arch_algebraMap,
    Units.val_mk0, Rat.cast_natCast, arch_realIdele, Real.exp_neg, Real.exp_log (Nat.cast_pos.2 ha)]
  have hprod : ∏ p ∈ (finite_pnorm_le a).toFinset, arch (primeIdele p ^ (-(a.factorization p.1 : ℤ))).1 = 1 :=
    Finset.prod_eq_one fun p _ => by
      have : arch (primeIdele p ^ (-(a.factorization p.1 : ℤ))).1 = arch (primeIdele p).1 ^ (-(a.factorization p.1 : ℤ)) := by
        change ((Units.map arch.toMonoidHom (primeIdele p ^ _)) : ℝ) = _
        rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
      rw [this, arch_primeIdele, one_zpow]
  rw [hprod, mul_one, mul_inv_cancel₀ (Nat.cast_ne_zero.2 ha.ne')]

private theorem norm_ev_natIdele (a : ℕ) (ha : 0 < a) (p : Place) : ‖ev p (natIdele a ha).1‖ = 1 := by
  rw [ev_natIdele, norm_mul, norm_nat_eq_zpow p ha.ne', norm_zpow, Padic.norm_p, inv_zpow', neg_neg,
    ← zpow_add₀ (pnorm_pos p).ne', neg_add_cancel, zpow_zero]

private theorem mem_level_of_modEq {N a : ℕ} [NeZero N] (ha : 0 < a) (hmod : (a : ZMod N) = 1) :
    natIdele a ha ∈ level N := by
  refine ⟨arch_natIdele a ha, fun p => ⟨norm_ev_natIdele a ha p, ?_⟩⟩
  by_cases hd : p.1 ∣ N
  · have hdvdN : N ∣ a - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, hmod, Nat.cast_one, sub_self]
    have hndvd : ¬(p.1 ∣ a) := fun da => by
      have d2 : p.1 ∣ a - (a - 1) := Nat.dvd_sub da (hd.trans hdvdN)
      have h1 : a - (a - 1) = 1 := by omega
      exact p.2.not_dvd_one (h1 ▸ d2)
    rw [ev_natIdele, Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero, neg_zero, zpow_zero,
      mul_one, show (a : ℚ_[p.1]) - 1 = ((a - 1 : ℕ) : ℚ_[p.1]) by rw [Nat.cast_sub ha, Nat.cast_one]]
    exact norm_nat_le_of_dvd p hdvdN
  · rw [norm_nat_eq_one_of_not_dvd p hd, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_ev_natIdele a ha p).le (by simp))

theorem exists_dirichletCharacter [Facts] (χ : Class →ₜ* Circle) :
    ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ N) (τ : ℝ),
      (∀ p : Place, ¬(pnorm p ∣ N) →
        (χ (primeClass p) : ℂ) = ψ (pnorm p) * (pnorm p : ℂ) ^ (τ * I)) ∧
      (ψ = 1 ↔ χ = normChar τ) ∧
      (ψ = 1 ↔ ∀ z : Class, pos z = 0 → χ z = 1) := by
  obtain ⟨τ, hl'⟩ := exists_linear_real (fun t => χ (real t)) (by simp) (by simp [real_add])
    (χ.continuous.comp continuous_real)
  let χ₀ : Class →ₜ* Circle := χ * (normChar τ)⁻¹
  have hχ₀_real (t : ℝ) : χ₀ (real t) = 1 := by
    change χ (real t) * (normChar τ (real t))⁻¹ = 1
    rw [mul_inv_eq_one, hl' t, normChar_coe, pos_real]
  have hχ_eq (z : Class) : χ z = χ₀ z * normChar τ z := by
    change χ z = χ z * (normChar τ z)⁻¹ * normChar τ z
    simp
  obtain ⟨N, hN, hker⟩ := Facts.exists_U_le_ker χ₀
  haveI : NeZero N := ⟨hN⟩
  let F (m : ℕ) : Circle :=
    ∏ p ∈ (finite_pnorm_le m).toFinset, χ₀ (primeClass p) ^ m.factorization p.1
  have hF_sub {x : ℕ} (hx : x ≠ 0) {S : Finset Place}
      (hS : (finite_pnorm_le x).toFinset ⊆ S) :
      F x = ∏ p ∈ S, χ₀ (primeClass p) ^ x.factorization p.1 := by
    refine Finset.prod_subset hS fun p _ hp => ?_
    have hndvd : ¬(p.1 ∣ x) := fun hd => hp <|
      (finite_pnorm_le x).mem_toFinset.2 (mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd)
    simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
  have hF_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : F (a * b) = F a * F b := by
    have hmono {x y : ℕ} (hxy : x ≤ y) :
        (finite_pnorm_le (x : ℝ)).toFinset ⊆ (finite_pnorm_le (y : ℝ)).toFinset := fun p hp => by
      have hp' : (p.1 : ℝ) ≤ x := (finite_pnorm_le _).mem_toFinset.1 hp
      exact (finite_pnorm_le _).mem_toFinset.2 (hp'.trans (Nat.cast_le.2 hxy))
    rw [hF_sub ha (hmono (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb))),
      hF_sub hb (hmono (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha))),
      ← Finset.prod_mul_distrib]
    dsimp only [F]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]
  have hF_prime (p : Place) : F p.1 = χ₀ (primeClass p) := by
    dsimp only [F]
    rw [Finset.prod_eq_single p]
    · rw [p.2.factorization_self, pow_one]
    · intro q _ hne
      have hne' : q.1 ≠ p.1 := fun e => hne (Subtype.ext e)
      have hndvd : ¬(q.1 ∣ p.1) := fun hd => hne' ((p.2.dvd_iff_eq q.2.ne_one).1 hd).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    · intro h
      rw [Set.Finite.mem_toFinset] at h
      exact (h (show (p.1 : ℝ) ≤ p.1 from le_rfl)).elim
  have hF_mod1 {a : ℕ} (ha : 0 < a) (hmod : (a : ZMod N) = 1) : F a = 1 := by
    have hy : χ₀ (toClass (natIdele a ha)) = 1 :=
      hker _ (U_eq_map_level N ▸ ⟨_, mem_level_of_modEq ha hmod, rfl⟩)
    simp only [natIdele, map_mul, map_prod, map_zpow, toClass_diag, one_mul,
      toClass_realIdele, hχ₀_real] at hy
    have hprod : ∏ p ∈ (finite_pnorm_le a).toFinset,
        (χ₀ (primeClass p) ^ a.factorization p.1)⁻¹ = 1 := by
      simpa only [zpow_neg, zpow_natCast, primeClass] using hy
    rwa [Finset.prod_inv_distrib, inv_eq_one] at hprod
  let rep (u : (ZMod N)ˣ) : ℕ := u.val.val + N
  have hrep_pos (u : (ZMod N)ˣ) : 0 < rep u := Nat.add_pos_right _ (Nat.pos_of_ne_zero hN)
  have hrep_cast (u : (ZMod N)ˣ) : (rep u : ZMod N) = u := by
    simp [rep, ZMod.natCast_zmod_val]
  have hF_congr {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : IsUnit (a : ZMod N))
      (heq : (a : ZMod N) = (b : ZMod N)) : F a = F b := by
    let u := hu.unit
    let d := rep u⁻¹
    have hd := hrep_pos u⁻¹
    have hu_eq : (u : ZMod N) = (a : ZMod N) := hu.unit_spec
    have h1 : F (a * d) = 1 := hF_mod1 (Nat.mul_pos ha hd) <| by
      rw [Nat.cast_mul, hrep_cast, ← hu_eq, Units.mul_inv]
    have h2 : F (b * d) = 1 := hF_mod1 (Nat.mul_pos hb hd) <| by
      rw [Nat.cast_mul, hrep_cast, ← heq, ← hu_eq, Units.mul_inv]
    rw [hF_mul ha.ne' hd.ne'] at h1
    rw [hF_mul hb.ne' hd.ne'] at h2
    exact mul_right_cancel (h1.trans h2.symm)
  let toC : Circle →* ℂˣ :=
    { toFun z := Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)
      map_one' := Units.ext (by simp)
      map_mul' x y := Units.ext (by simp) }
  let g : (ZMod N)ˣ →* ℂˣ :=
    { toFun u := toC (F (rep u))
      map_one' := by simp [hF_mod1 (hrep_pos 1) (by simp [hrep_cast])]
      map_mul' u v := by
        rw [← map_mul, ← hF_mul (hrep_pos u).ne' (hrep_pos v).ne']
        congr 1
        refine hF_congr (hrep_pos (u * v)) (Nat.mul_pos (hrep_pos u) (hrep_pos v)) ?_ ?_
        · rw [hrep_cast]; exact Units.isUnit _
        · simp [hrep_cast] }
  let ψ : DirichletCharacter ℂ N := MulChar.ofUnitHom g
  have hψ_prime (p : Place) (hnd : ¬(p.1 ∣ N)) :
      ψ p.1 = (χ₀ (primeClass p) : ℂ) := by
    have hu : IsUnit ((p.1 : ℕ) : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).2 (p.2.coprime_iff_not_dvd.2 hnd)
    rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
    change (F (rep hu.unit) : ℂ) = _
    rw [hF_congr (hrep_pos _) p.2.pos (by rw [hrep_cast]; exact Units.isUnit _)
      (by rw [hrep_cast, hu.unit_spec]), hF_prime p]
  have hχ_match (p : Place) (hnd : ¬(p.1 ∣ N)) :
      (χ (primeClass p) : ℂ) = ψ p.1 * (p.1 : ℂ) ^ (τ * I) := by
    rw [hχ_eq, Circle.coe_mul, hψ_prime p hnd, normChar_primeClass]
  have htriv_iff : ψ = 1 ↔ χ = normChar τ := by
    constructor
    · intro hψ1
      have hχ₀_prime (p : Place) (hnd : ¬(p.1 ∣ N)) : χ₀ (primeClass p) = 1 := by
        apply Circle.ext
        rw [Circle.coe_one, ← hψ_prime p hnd, hψ1]
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 (p.2.coprime_iff_not_dvd.2 hnd))
      have hχ₀1 (z : Class) : χ₀ z = 1 := by
        have hsplit : z = real (pos z) * (1, z.2) := Prod.ext (by simp [real, pos]) (by simp [real])
        rw [hsplit, map_mul, hχ₀_real, one_mul]
        let S : Finset Place := N.primeFactors.attach.image fun ⟨q, hq⟩ => ⟨q, (Nat.mem_primeFactors.1 hq).1⟩
        obtain ⟨a, ha_pos, ha_approx⟩ := exists_nat_approx S (fun p => N.factorization p.1) (fun p => (z.2 p : ℤ_[p.1]))
        have hcop (p : Place) (hpN : p.1 ∣ N) : ¬(p.1 ∣ a) := by
          intro hpa
          have hpS : p ∈ S := Finset.mem_image.2 ⟨⟨p.1, Nat.mem_primeFactors.2 ⟨p.2, hpN, hN⟩⟩, Finset.mem_attach _ _, rfl⟩
          have h1 : 1 ≤ N.factorization p.1 := Nat.Prime.factorization_pos_of_dvd p.2 hN hpN
          have ha1 : 1 ≤ a.factorization p.1 := Nat.Prime.factorization_pos_of_dvd p.2 ha_pos.ne' hpa
          have ha_lt : ‖(a : ℚ_[p.1])‖ < 1 := by
            rw [norm_nat_eq_zpow p ha_pos.ne']
            exact zpow_lt_one_of_neg₀ (one_lt_pnorm' p) (by omega)
          have hdiff_lt : ‖(a : ℚ_[p.1]) - ((z.2 p : ℤ_[p.1]) : ℚ_[p.1])‖ < 1 :=
            (ha_approx p hpS).trans_lt (zpow_lt_one_of_neg₀ (one_lt_pnorm' p) (by omega))
          have hu1 : ‖((z.2 p : ℤ_[p.1]) : ℚ_[p.1])‖ = 1 := PadicInt.norm_units (z.2 p)
          have hle := IsUltrametricDist.norm_add_le_max (a : ℚ_[p.1]) (-((a : ℚ_[p.1]) - ((z.2 p : ℤ_[p.1]) : ℚ_[p.1])))
          rw [show (a : ℚ_[p.1]) + -((a : ℚ_[p.1]) - ((z.2 p : ℤ_[p.1]) : ℚ_[p.1])) =
            ((z.2 p : ℤ_[p.1]) : ℚ_[p.1]) by abel, norm_neg, hu1] at hle
          exact not_lt.2 hle (max_lt ha_lt hdiff_lt)
        let y : Idele := natIdele a ha_pos
        have hy_class : χ₀ (toClass y) = 1 := by
          simp only [y, natIdele, map_mul, map_prod, map_zpow, toClass_diag, one_mul,
            toClass_realIdele, hχ₀_real]
          refine Finset.prod_eq_one fun p _ => ?_
          by_cases hd : p.1 ∣ a
          · have hndN : ¬(p.1 ∣ N) := fun hN' => hcop p hN' hd
            rw [show toClass (primeIdele p) = primeClass p from rfl, hχ₀_prime p hndN, one_zpow]
          · rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, neg_zero, zpow_zero]
        have hy_level : (toClass y)⁻¹ * (1, z.2) ∈ U N := by
          rw [U_eq_map_level]
          refine ⟨y⁻¹ * ofClass (1, z.2), ⟨?_, fun p => ?_⟩, by simp⟩
          · simp [y, Units.val_mul, arch_natIdele, pos]
          · have hy1 : ‖ev p y.1‖ = 1 := norm_ev_natIdele a ha_pos p
            have hu1 : ‖((z.2 p : ℤ_[p.1]) : ℚ_[p.1])‖ = 1 := PadicInt.norm_units (z.2 p)
            refine ⟨by simp [Units.val_mul, hy1, hu1], ?_⟩
            have hmul : ‖ev p y.1‖ * ‖ev p (y⁻¹ * ofClass (1, z.2)).1 - 1‖ =
                ‖((z.2 p : ℤ_[p.1]) : ℚ_[p.1]) - ev p y.1‖ := by
              rw [← norm_mul, Units.val_mul, map_mul, ev_inv, ev_ofClass, mul_sub_one, ← mul_assoc,
                mul_inv_cancel₀ (norm_pos_iff.1 (by linarith)), one_mul]
            rw [hy1, one_mul] at hmul
            rw [hmul, norm_sub_rev]
            by_cases hpN : p.1 ∣ N
            · have hpS : p ∈ S := Finset.mem_image.2 ⟨⟨p.1, Nat.mem_primeFactors.2 ⟨p.2, hpN, hN⟩⟩, Finset.mem_attach _ _, rfl⟩
              have hnd : ¬(p.1 ∣ a) := hcop p hpN
              rw [show ev p y.1 = (a : ℚ_[p.1]) by
                rw [ev_natIdele, Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero, neg_zero, zpow_zero, mul_one],
                norm_nat_eq_zpow p hN]
              exact ha_approx p hpS
            · rw [norm_nat_eq_one_of_not_dvd p hpN, sub_eq_add_neg]
              exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy1.le (by simpa using hu1.le))
        have hquot := hker _ hy_level
        rw [map_mul, map_inv, hy_class, inv_one, one_mul] at hquot
        exact hquot
      exact ContinuousMonoidHom.ext fun z => by rw [hχ_eq, hχ₀1, one_mul]
    · intro hχ_norm
      have hχ₀1 : χ₀ = 1 := by simp [χ₀, hχ_norm]
      have hF1 (m : ℕ) : F m = 1 := Finset.prod_eq_one fun _ _ => by simp [hχ₀1]
      ext x
      rw [MulChar.ofUnitHom_coe, MulChar.one_apply x.isUnit]
      change (F (rep x) : ℂ) = 1
      simp [hF1]
  have hnorm_iff : χ = normChar τ ↔ ∀ z : Class, pos z = 0 → χ z = 1 := by
    refine ⟨by rintro rfl z hz; simp [hz], fun hz => ContinuousMonoidHom.ext fun z => ?_⟩
    have h1 : χ₀ (z / real (pos z)) = 1 := by
      change χ (z / real (pos z)) * (normChar τ (z / real (pos z)))⁻¹ = 1
      rw [hz _ (by simp), one_mul, normChar_coe]
      simp
    rw [map_div, div_eq_one, hχ₀_real] at h1
    rw [hχ_eq, h1, one_mul]
  exact ⟨N, ⟨hN⟩, ψ, τ, hχ_match, htriv_iff, htriv_iff.trans hnorm_iff⟩

def primed (a : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then Real.log n * a n else 0

def dirichletRest {N : ℕ} (ψ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ψ n * ArithmeticFunction.vonMangoldt n - primed (ψ ·) n

private theorem dirichletRest_sum_le {N : ℕ} (ψ : DirichletCharacter ℂ N) {ε : ℝ} (hε : 0 < ε)
    (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ‖dirichletRest ψ n‖ ≤ 2 / ε * (x : ℝ) ^ (1 / 2 + ε) := by
  obtain rfl | hpos := x.eq_zero_or_pos
  · simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]
    positivity
  calc ∑ n ∈ Finset.Icc 1 x, ‖dirichletRest ψ n‖
      ≤ Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
        refine Finset.sum_le_sum fun n _ => ?_
        simp only [dirichletRest, primed]
        split_ifs with hp
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
          ring_nf
          simp
        · rw [sub_zero, norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (ψ.norm_le_one _)
    _ ≤ 2 * √x * ((x : ℝ) ^ ε / ε) := by
        refine (le_abs_self _).trans
          ((Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (mod_cast hpos)).trans ?_)
        gcongr
        exact Real.log_natCast_le_rpow_div x hε
    _ = 2 / ε * (x : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
        ring

theorem summable_dirichletRest {N : ℕ} (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (dirichletRest ψ) s :=
  LSeriesSummable_of_sum_norm_bigO (r := 1 / 2 + (s.re - 1 / 2) / 2)
    (Asymptotics.isBigO_of_le' _ fun x => by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact dirichletRest_sum_le ψ (by linarith) x)
    (by linarith) (by linarith)

theorem analyticAt_LSeries_dirichletRest {N : ℕ} (ψ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 < s.re) : AnalyticAt ℂ (LSeries (dirichletRest ψ)) s :=
  LSeries_analyticOnNhd (dirichletRest ψ) s <|
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1 / 2)
      fun _ h => summable_dirichletRest ψ h).trans_lt (EReal.coe_lt_coe hs)

theorem Tame.converges_char [Facts] {μ : Measure Class} (h : Tame μ pos)
    (χ : Class →ₜ* Circle) : Converges μ pos (χ ·) 0 :=
  h.converges (Continuous.measurable (by fun_prop)) (by simp)

theorem hasSum_laplace [Facts] (χ : Class →ₜ* Circle) {s : ℂ} (l : 1 < s.re) :
    HasSum (fun p : Place =>
        Real.log (pnorm p) * exp (-s * Real.log (pnorm p)) * χ (primeClass p))
      (laplace primes pos (χ ·) (s - 1)) :=
  (hasSum_primes (tame_primes.converges_char χ (s - 1) (by simpa))).congr_fun fun p => by
    have : (pnorm p : ℂ) ≠ 0 := mod_cast p.2.ne_zero
    rw [pos_primeClass, neg_sub, sub_eq_add_neg, add_mul, exp_add, one_mul, real_smul]
    push_cast
    rw [exp_log this]
    field_simp

private def badPrimeSum (N : ℕ) (χ : Class →ₜ* Circle) (s : ℂ) : ℂ :=
  ∑ p ∈ (finite_pnorm_le N).toFinset,
    if pnorm p ∣ N then
      Real.log (pnorm p) * exp (-(s + 1) * Real.log (pnorm p)) * χ (primeClass p)
    else 0

private theorem continuous_badPrimeSum (N : ℕ) (χ : Class →ₜ* Circle) :
    Continuous (badPrimeSum N χ) := by
  refine continuous_finset_sum _ fun p _ => ?_
  split_ifs <;> fun_prop

private theorem laplace_primes_eq_dirichlet [Facts] {N : ℕ} [NeZero N]
    {χ : Class →ₜ* Circle} {ψ : DirichletCharacter ℂ N} {τ : ℝ}
    (hmatch : ∀ p : Place, ¬(pnorm p ∣ N) →
      (χ (primeClass p) : ℂ) = ψ (pnorm p) * (pnorm p : ℂ) ^ (τ * I))
    {s : ℂ} (hs : 0 < s.re) :
    laplace primes pos (χ ·) s =
      badPrimeSum N χ s - LSeries (dirichletRest ψ) (s + 1 - τ * I) +
        (-deriv (DirichletCharacter.LFunction ψ) (s + 1 - τ * I) /
          DirichletCharacter.LFunction ψ (s + 1 - τ * I)) := by
  let w : ℂ := s + 1 - τ * I
  have hw : 1 < w.re := by simp [w, hs]
  let twist : ℕ → ℂ := (fun n : ℕ => ψ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
  have hsumΛ : LSeriesSummable twist w :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hw
  have hsumR : LSeriesSummable (dirichletRest ψ) w :=
    summable_dirichletRest ψ (by linarith)
  have hEq : primed (ψ ·) = twist - dirichletRest ψ := by
    ext n
    simp [twist, dirichletRest]
  have hsumP : LSeriesSummable (primed (ψ ·)) w := hEq ▸ hsumΛ.sub hsumR
  let f (p : Place) : ℂ :=
    Real.log (pnorm p) * exp (-(s + 1) * Real.log (pnorm p)) * χ (primeClass p)
  have hf : HasSum f (laplace primes pos (χ ·) s) := by
    simpa [f] using hasSum_laplace χ (s := s + 1) (by simpa using hs)
  have hbad_sum : HasSum (fun p : Place => if pnorm p ∣ N then f p else 0)
      (badPrimeSum N χ s) :=
    hasSum_sum_of_ne_finset_zero fun p hp => if_neg fun hd => hp <|
      (finite_pnorm_le N).mem_toFinset.2 (mod_cast Nat.le_of_dvd (NeZero.pos N) hd)
  have hgood_sum : HasSum (fun p : Place => if pnorm p ∣ N then 0 else f p)
      (LSeries (primed (ψ ·)) w) := by
    have hinj : Function.Injective (fun p : Place => pnorm p) := fun _ _ h => Subtype.ext h
    have hzero : ∀ n ∉ Set.range (fun p : Place => pnorm p),
        LSeries.term (primed (ψ ·)) w n = 0 := by
      intro n hn
      have hnp : ¬n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
      rw [LSeries.term]
      split_ifs <;> simp [primed, hnp]
    refine ((hinj.hasSum_iff hzero).2 hsumP.hasSum).congr_fun fun p => ?_
    symm
    dsimp only [Function.comp_apply]
    rw [LSeries.term_of_ne_zero p.2.ne_zero, primed, if_pos p.2]
    by_cases hd : pnorm p ∣ N
    · rw [if_pos hd]
      have hnu : ¬IsUnit ((pnorm p : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact mt (p.2.coprime_iff_not_dvd.1) (not_not.2 hd)
      simp [MulChar.map_nonunit ψ hnu]
    · rw [if_neg hd]
      dsimp only [f]
      rw [hmatch p hd,
        cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.2.ne_zero),
        cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.2.ne_zero), natCast_log,
        div_eq_mul_inv, ← exp_neg]
      have hexp :
          exp (-(log (pnorm p) * w)) =
            exp (-(s + 1) * log (pnorm p)) * exp (log (pnorm p) * (τ * I)) := by
        rw [← exp_add]
        congr 1
        simp only [w]
        ring
      rw [hexp]
      ring
  have hL_eq : LSeries (primed (ψ ·)) w =
      -deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w -
        LSeries (dirichletRest ψ) w := by
    rw [hEq, LSeries_sub hsumΛ hsumR]
    congr 1
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hw,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hw]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hw
  have htot := hf.unique (hbad_sum.add hgood_sum |>.congr_fun fun p => by split_ifs <;> simp)
  rw [htot, hL_eq]
  ring

theorem laplace_half_normChar [Facts] (τ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    laplace half pos (normChar τ ·) s = (s - τ * I)⁻¹ := by
  have p := Facts.measurePreserving_pos.restrict_preimage (measurableSet_Ioi (a := 0))
  simp only [laplace, normChar_apply, ← exp_add, ← add_mul]
  rw [half, ← integral_map (f := fun x : ℝ => exp ((-s + τ * I) * x)) p.aemeasurable (by fun_prop),
    p.map_eq, integral_exp_mul_complex_Ioi (by simp [hs]), neg_div, ← div_neg]
  simp [sub_eq_add_neg, add_comm]

theorem laplace_half_eq_zero_of_ne_one [Facts] (χ : Class →ₜ* Circle) {u : Class}
    (hu : pos u = 0) (hne : χ u ≠ 1) (s : ℂ) :
    laplace half pos (χ ·) s = 0 := by
  have hn : (χ u : ℂ) ≠ 1 := mt Circle.coe_eq_one.1 hne
  rw [laplace, half, ← integral_indicator (continuous_pos.measurable measurableSet_Ioi)]
  refine eq_zero_of_mul_eq_self_left hn (.trans ?_ (integral_mul_left_eq_self _ u))
  simp [← integral_const_mul, indicator, hu, mul_left_comm]

theorem exists_continuousOn_laplace_sub [Facts] (χ : Class →ₜ* Circle) :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 ≤ s.re} ∧
      ∀ s, 0 < s.re → G s = laplace primes pos (χ ·) s - laplace half pos (χ ·) s := by
  obtain ⟨N, hN, ψ, τ, hmatch, htriv, hker0⟩ := exists_dirichletCharacter χ
  let shift (s : ℂ) : ℂ := s + 1 - τ * I
  have hshift_re (s : ℂ) : (shift s).re = s.re + 1 := by simp [shift]
  have hshift_cont : Continuous shift := by unfold shift; fun_prop
  have hrest_cont : ContinuousOn (fun s => LSeries (dirichletRest ψ) (shift s)) {s | 0 ≤ s.re} :=
    fun s hs => ((analyticAt_LSeries_dirichletRest ψ (by linarith [hshift_re s, hs.out])).continuousAt.comp
      hshift_cont.continuousAt).continuousWithinAt
  by_cases hψ : ψ = 1
  · subst hψ
    have hχ : χ = normChar τ := htriv.1 rfl
    refine ⟨fun s => badPrimeSum N χ s - LSeries (dirichletRest (1 : DirichletCharacter ℂ N)) (shift s) +
        (-deriv (DirichletCharacter.LFunctionTrivChar₁ N) (shift s) /
          DirichletCharacter.LFunctionTrivChar₁ N (shift s)), ?_, fun s hs => ?_⟩
    · refine ((continuous_badPrimeSum N χ).continuousOn.sub hrest_cont).add ?_
      refine (DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ N).comp
        hshift_cont.continuousOn fun s hs => ?_
      by_cases h1 : shift s = 1
      · exact Or.inl h1
      · exact Or.inr (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr h1)
          (by linarith [hshift_re s, hs.out]))
    · rw [laplace_primes_eq_dirichlet hmatch hs, hχ, laplace_half_normChar τ hs]
      have hw1 : shift s ≠ 1 := fun h => by
        have := congrArg Complex.re h
        simp [shift] at this
        linarith
      have hL0 : DirichletCharacter.LFunctionTrivChar N (shift s) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hw1)
          (by linarith [hshift_re s])
      have hs1 : shift s - 1 = s - τ * I := by simp [shift]; ring
      have hsub :
          -deriv (DirichletCharacter.LFunctionTrivChar₁ N) (shift s) /
            DirichletCharacter.LFunctionTrivChar₁ N (shift s) =
          -deriv (DirichletCharacter.LFunctionTrivChar N) (shift s) /
            DirichletCharacter.LFunctionTrivChar N (shift s) - (s - τ * I)⁻¹ := by
        rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hw1,
          DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw1, ← hs1]
        have hw1' : shift s - 1 ≠ 0 := sub_ne_zero.2 hw1
        field_simp [hw1', hL0]
        ring
      dsimp only
      rw [hsub]
      simp only [shift, DirichletCharacter.LFunctionTrivChar]
      ring
  · have ⟨u, hu, hne⟩ : ∃ u : Class, pos u = 0 ∧ χ u ≠ 1 := by
      by_contra! hall
      exact hψ (hker0.2 hall)
    refine ⟨fun s => badPrimeSum N χ s - LSeries (dirichletRest ψ) (shift s) +
        (-deriv (DirichletCharacter.LFunction ψ) (shift s) /
          DirichletCharacter.LFunction ψ (shift s)), ?_, fun s hs => ?_⟩
    · refine ((continuous_badPrimeSum N χ).continuousOn.sub hrest_cont).add ?_
      refine (DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv hψ).comp
        hshift_cont.continuousOn fun s hs =>
          DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
            (by linarith [hshift_re s, hs.out])
    · rw [laplace_primes_eq_dirichlet hmatch hs, laplace_half_eq_zero_of_ne_one χ hu hne s, sub_zero]

abbrev zetaCleared : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem zetaCleared_eq {s : ℂ} (hs : s ≠ 1) : zetaCleared s = (s - 1) * riemannZeta s := by
  simp [zetaCleared, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]

theorem differentiable_zetaCleared : Differentiable ℂ zetaCleared :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem analyticOrderAt_zetaCleared_ne_top (s : ℂ) : analyticOrderAt zetaCleared s ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1)
    (fun w _ => differentiable_zetaCleared.analyticAt w) isPreconnected_univ trivial trivial
    (by simp [(differentiable_zetaCleared.analyticAt 1).analyticOrderAt_eq_zero.2
      (by simp [zetaCleared, DirichletCharacter.LFunctionTrivChar₁])])

theorem analyticOrderNatAt_zetaCleared_eq_zero {s : ℂ} :
    analyticOrderNatAt zetaCleared s = 0 ↔ zetaCleared s ≠ 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_zetaCleared_ne_top,
    (differentiable_zetaCleared.analyticAt s).analyticOrderAt_eq_zero]

theorem residues_primes_one [Facts] :
    Residues (fun s => laplace primes pos (fun _ => (1 : ℂ)) (s - 1))
      (fun s => (if s = 1 then 1 else 0) - analyticOrderNatAt zetaCleared s) := by
  have hmatch : ∀ p : Place, ¬(pnorm p ∣ 1) →
      (((1 : Class →ₜ* Circle) (primeClass p)) : ℂ) =
        (1 : DirichletCharacter ℂ 1) (pnorm p) * (pnorm p : ℂ) ^ ((0 : ℝ) * I) := by
    intro p _
    have h1 : ((pnorm p : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [h1]
  have hres := ((Residues.pole 1).sub
    (Residues.logDeriv differentiable_zetaCleared analyticOrderAt_zetaCleared_ne_top)).sub
    (Residues.of_analytic fun s hs =>
      analyticAt_LSeries_dirichletRest (1 : DirichletCharacter ℂ 1) hs)
  refine hres.congr (fun s hs => ?_) (fun s _ => by simp)
  have hsub : 0 < (s - 1).re := by simpa using hs
  have hbad1 : badPrimeSum 1 1 (s - 1) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg p.2.not_dvd_one
  have hlap := laplace_primes_eq_dirichlet (N := 1) (χ := 1) (ψ := 1) (τ := 0) hmatch hsub
  rw [hbad1] at hlap
  simp only [ContinuousMonoidHom.coe_one, Pi.one_apply, Circle.coe_one, ofReal_zero, zero_mul,
    sub_zero, sub_add_cancel, zero_sub, DirichletCharacter.LFunction_modOne_eq] at hlap
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hld : (s - 1)⁻¹ - logDeriv zetaCleared s = -deriv riemannZeta s / riemannZeta s := by
    rw [logDeriv_apply, zetaCleared, DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    field_simp [hs1', hz0]
    ring
  rw [hlap, hld]
  ring

theorem residues_half_one [Facts] {c : ℂ} (le : c.re ≤ 1) :
    Residues (fun s => laplace half pos (fun _ => (1 : ℂ)) (s - c))
      (fun s => if s = c then 1 else 0) := by
  refine (Residues.pole c).congr (fun s hs => ?_) (fun _ _ => rfl)
  have h := laplace_half_normChar (τ := 0) (s := s - c) (by simp; linarith)
  simpa only [normChar_coe, zero_mul, Circle.exp_zero, Circle.coe_one, ofReal_zero,
    sub_zero] using h.symm

end GaussianFoundations.HeckeCharacters₂