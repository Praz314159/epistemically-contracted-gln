import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Chebyshev
import GaussianModel.Foundations.Ideles.FiniteCompletions
import GaussianModel.Foundations.Hecke.Measures

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Ideles Filter Topology MeasureTheory Set Complex
open scoped Classical

theorem exists_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AddChar E Circle) (c : Continuous f) :
    ∃ l : E →L[ℝ] ℝ, ∀ y, f y = Circle.exp (l y) := by
  obtain ⟨l, ⟨z, e⟩, u⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, c⟩ 0 0 (by simp)
  have e (y) : Circle.exp (l y) = f y := congrFun e y
  refine ⟨(AddMonoidHom.mk' l fun x y => ?_).toRealLinearMap l.continuous, fun y => (e y).symm⟩
  have := u ⟨fun y => l (x + y) - l x, by fun_prop⟩
    ⟨by simp, by ext1 y; simp [e, f.map_add_eq_mul]⟩
  exact eq_add_of_sub_eq' congr($this y)

def normChar (τ : ℝ) : Class ℚ →ₜ* Circle :=
  ⟨.mk' (fun z => Circle.exp (τ * pos z)) (by simp [mul_add]),
    Circle.exp.continuous.comp (continuous_pos.const_mul τ)⟩

@[simp]
theorem normChar_coe (τ : ℝ) (z : Class ℚ) : normChar τ z = Circle.exp (τ * pos z) := rfl

theorem normChar_apply (τ : ℝ) (z : Class ℚ) :
    (normChar τ z : ℂ) = exp (τ * I * pos z) :=
  (Circle.coe_exp _).trans (by simp [mul_right_comm])

theorem normChar_primeClass (τ : ℝ) (v : Place ℚ) :
    (normChar τ (primeClass v) : ℂ) = (pnorm v : ℂ) ^ (τ * I) := by
  rw [normChar_apply, pos_primeClass,
    cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_lt_pnorm v).ne_bot), natCast_log, mul_comm]

private theorem norm_nat_eq_one_of_not_dvd (v : Place ℚ) {m : ℕ} (h : ¬(pnorm v ∣ m)) :
    ‖(m : v.adicCompletion ℚ)‖ = 1 := by
  refine le_antisymm (norm_nat_le v m) (le_of_not_gt fun lt => h ?_)
  have hm : (m : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← norm_int_lt_iff v]
    simpa using lt
  rw [asIdeal_eq_span_natGenerator, ← pnorm_eq_natGenerator, Ideal.mem_span_singleton] at hm
  have hdvd : (pnorm v : ℤ) ∣ (m : ℤ) := by
    simpa using map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hm
  exact Int.ofNat_dvd.1 hdvd

private theorem norm_pnorm (v : Place ℚ) :
    ‖(pnorm v : v.adicCompletion ℚ)‖ = (pnorm v : ℝ)⁻¹ := by
  let p := pnorm v
  have hp0 : (p : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.2 (prime_pnorm v).ne_zero
  obtain ⟨k, hk⟩ := exists_norm_eq_zpow hp0
  have hmem : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [asIdeal_eq_span_natGenerator, ← pnorm_eq_natGenerator]
    exact Ideal.subset_span rfl
  have hle : ‖(p : v.adicCompletion ℚ)‖ ≤ (p : ℝ)⁻¹ := by
    have := (norm_le_pow_iff v (p : 𝓞 ℚ) 1).2 (by simpa using hmem)
    simpa using this
  have hnot : ¬(‖(p : v.adicCompletion ℚ)‖ ≤ (p : ℝ)⁻¹ ^ 2) := by
    intro h2
    have hm2 : (p : 𝓞 ℚ) ∈ v.asIdeal ^ 2 :=
      (norm_le_pow_iff v (p : 𝓞 ℚ) 2).1 (by simpa using h2)
    rw [asIdeal_eq_span_natGenerator, ← pnorm_eq_natGenerator, Ideal.span_singleton_pow] at hm2
    have hm2' := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toRingHom hm2
    rw [Ideal.map_span, Set.image_singleton] at hm2'
    have hdvd : ((p : ℤ) ^ 2) ∣ (p : ℤ) := by
      simpa [Ideal.mem_span_singleton] using hm2'
    have hdvd' : p ^ 2 ∣ p := by exact_mod_cast hdvd
    have hle2 : p ^ 2 ≤ p := Nat.le_of_dvd (prime_pnorm v).pos hdvd'
    nlinarith [(prime_pnorm v).two_le]
  have hk1 : k ≤ -1 :=
    (zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)).1 (by simpa [hk] using hle)
  have hk2 : ¬(k ≤ -2) := fun h => hnot <| by
    rw [hk, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)).2 h
  have hk_eq : k = -1 := by omega
  simpa [hk_eq] using hk

private theorem norm_nat_eq_zpow (v : Place ℚ) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : v.adicCompletion ℚ)‖ = (pnorm v : ℝ) ^ (-(n.factorization (pnorm v) : ℤ)) := by
  let p := pnorm v
  have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hndvd : ¬(p ∣ n / p ^ n.factorization p) := Nat.not_dvd_ordCompl (prime_pnorm v) hn
  conv_lhs => rw [← hmul]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_pnorm,
    norm_nat_eq_one_of_not_dvd v hndvd, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg]

private theorem mem_level_of_modEq {N a : ℕ} [NeZero N] (ha : 0 < a) (hmod : (a : ZMod N) = 1) :
    diag (.mk0 (a : ℚ) (Nat.cast_ne_zero.2 ha.ne')) * realIdele ℚ (Real.log a) *
      ∏ p ∈ a.primeFactors.attach,
        (primeIdele (placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))) ^
          (-(a.factorization p.1 : ℤ)) ∈ level ℚ N := by
  let ua : ℚˣ := .mk0 (a : ℚ) (Nat.cast_ne_zero.2 ha.ne')
  let P : Idele ℚ :=
    ∏ p ∈ a.primeFactors.attach,
      (primeIdele (placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))) ^
        (-(a.factorization p.1 : ℤ))
  have hfin_ne (v : Place ℚ) (p : {x // x ∈ a.primeFactors}) (h : p.1 ≠ pnorm v) :
      fin v (primeIdele (placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))) = 1 :=
    fin_ne (fun e => h (by rw [← pnorm_placeOfPrime (Nat.prime_of_mem_primeFactors p.2), ← e])) _
  have hfinP_not (v : Place ℚ) (hv : pnorm v ∉ a.primeFactors) : fin v P = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [map_zpow, hfin_ne v p (fun e => hv (e ▸ p.2)), one_zpow]
  have hfinP_mem (v : Place ℚ) (hv : pnorm v ∈ a.primeFactors) :
      fin v P = (fin v (primeIdele v)) ^ (-(a.factorization (pnorm v) : ℤ)) := by
    rw [map_prod, Finset.prod_eq_single ⟨pnorm v, hv⟩]
    · simp only [map_zpow, placeOfPrime_pnorm]
    · intro p _ hne
      rw [map_zpow, hfin_ne v p (fun e => hne (Subtype.ext e)), one_zpow]
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  have hnorm (v : Place ℚ) : ‖(fin v (diag ua * realIdele ℚ (Real.log a) * P)).1‖ = 1 := by
    simp only [map_mul, fin_realIdele, mul_one, Units.val_mul, norm_mul]
    have ha_val : (fin v (diag ua)).1 = (a : v.adicCompletion ℚ) := by
      simp [fin_diag, ua]
    rw [ha_val]
    by_cases hv : pnorm v ∈ a.primeFactors
    · rw [hfinP_mem v hv, Units.val_zpow_eq_zpow_val, norm_zpow, fin_eq_ev,
        norm_ev_primeIdele, norm_nat_eq_zpow v ha.ne', inv_zpow', neg_neg,
        ← zpow_add₀ (pnorm_pos v).ne', neg_add_cancel, zpow_zero]
    · have hndvd : ¬(pnorm v ∣ a) := fun d =>
        hv (Nat.mem_primeFactors.2 ⟨prime_pnorm v, d, ha.ne'⟩)
      rw [hfinP_not v hv, Units.val_one, norm_one, mul_one, norm_nat_eq_one_of_not_dvd v hndvd]
  refine ⟨fun w => ?_, fun v => ⟨hnorm v, ?_⟩⟩
  · apply Units.ext
    apply (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
    simp only [map_mul, map_prod, map_zpow, inf_primeIdele, one_zpow, Finset.prod_const_one,
      mul_one, Units.val_mul, map_one]
    rw [inf_realIdele, Module.finrank_self, Nat.cast_one, div_one, Real.exp_neg,
      Real.exp_log (Nat.cast_pos.2 ha)]
    have hdiag :
        InfinitePlace.Completion.extensionEmbedding w (inf w (diag ua)).1 = (a : ℂ) := by
      simp [inf_diag, ua]
    rw [hdiag]
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
    push_cast
    exact (mul_inv_cancel₀ ha0).trans (map_one _).symm
  · by_cases hd : pnorm v ∣ N
    · have hdvdN : N ∣ a - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, hmod, Nat.cast_one, sub_self]
      have hndvd : ¬(pnorm v ∣ a) := fun da => by
        have d1 : pnorm v ∣ a - 1 := hd.trans hdvdN
        have d2 : pnorm v ∣ a - (a - 1) := Nat.dvd_sub da d1
        have h1 : a - (a - 1) = 1 := by omega
        exact (prime_pnorm v).not_dvd_one (h1 ▸ d2)
      have hv : pnorm v ∉ a.primeFactors := fun m => hndvd (Nat.dvd_of_mem_primeFactors m)
      have hval : (fin v (diag ua * realIdele ℚ (Real.log a) * P)).1 =
          (a : v.adicCompletion ℚ) := by
        simp [map_mul, fin_realIdele, hfinP_not v hv, fin_diag, ua]
      rw [hval, show (a : v.adicCompletion ℚ) - 1 = ((a - 1 : ℕ) : v.adicCompletion ℚ) by
        rw [Nat.cast_sub ha, Nat.cast_one]]
      exact norm_nat_le_of_dvd v hdvdN
    · rw [norm_nat_eq_one_of_not_dvd v hd]
      exact (norm_sub_le_max _ _).trans (max_le (hnorm v).le (by simp))

theorem exists_dirichletCharacter [Facts ℚ] (χ : Class ℚ →ₜ* Circle) :
    ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ N) (τ : ℝ),
      (∀ v : Place ℚ, ¬(pnorm v ∣ N) →
        (χ (primeClass v) : ℂ) = ψ (pnorm v) * (pnorm v : ℂ) ^ (τ * I)) ∧
      (ψ = 1 ↔ χ = normChar τ) ∧
      (ψ = 1 ↔ ∀ z : Class ℚ, pos z = 0 → χ z = 1) := by
  obtain ⟨l, hl⟩ := exists_linear
    ⟨fun t => χ (real ℚ t), by simp, by simp [real_add]⟩
    (χ.continuous.comp continuous_real)
  have hl' (t : ℝ) : χ (real ℚ t) = Circle.exp (l t) := hl t
  let τ : ℝ := l 1
  let χ₀ : Class ℚ →ₜ* Circle := χ * (normChar τ)⁻¹
  have hχ₀_real (t : ℝ) : χ₀ (real ℚ t) = 1 := by
    change χ (real ℚ t) * (normChar τ (real ℚ t))⁻¹ = 1
    rw [mul_inv_eq_one, hl' t, normChar_coe, pos_real]
    exact congrArg Circle.exp (by simpa [τ, mul_comm] using l.map_smul t 1)
  have hχ_eq (z : Class ℚ) : χ z = χ₀ z * normChar τ z := by
    change χ z = χ z * (normChar τ z)⁻¹ * normChar τ z
    simp
  obtain ⟨N, hN, hker⟩ := Facts.exists_U_le_ker χ₀
  haveI : NeZero N := ⟨hN⟩
  let c (p : ℕ) : Circle := if hp : p.Prime then χ₀ (primeClass (placeOfPrime p hp)) else 1
  let F (m : ℕ) : Circle := ∏ p ∈ m.primeFactors, c p ^ m.factorization p
  have hF_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : F (a * b) = F a * F b := by
    have hsub (x : ℕ) (S : Finset ℕ) (hS : x.primeFactors ⊆ S) :
        F x = ∏ p ∈ S, c p ^ x.factorization p := by
      refine Finset.prod_subset hS fun p _ hp => ?_
      have hz : x.factorization p = 0 :=
        Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hp)
      simp [hz]
    rw [hsub a (a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
      hsub b (a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
      ← Finset.prod_mul_distrib]
    simp only [F, Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]
  have hF_prime {p : ℕ} (hp : p.Prime) : F p = χ₀ (primeClass (placeOfPrime p hp)) := by
    simp [F, c, hp, hp.primeFactors, hp.factorization_self]
  have hF_mod1 {a : ℕ} (ha : 0 < a) (hmod : (a : ZMod N) = 1) : F a = 1 := by
    have hy := hker _ ⟨_, mem_level_of_modEq ha hmod, rfl⟩
    simp only [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_prod,
      QuotientGroup.mk_zpow, map_mul, map_prod, map_zpow] at hy
    have hdiag : ((diag (.mk0 (a : ℚ) (Nat.cast_ne_zero.2 ha.ne')) : Idele ℚ) : Class ℚ) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩
    rw [hdiag, map_one, one_mul, show ((realIdele ℚ (Real.log a) : Idele ℚ) : Class ℚ) =
      real ℚ (Real.log a) from rfl, hχ₀_real, one_mul] at hy
    have hprod : ∏ p ∈ a.primeFactors.attach,
        (χ₀ (primeClass (placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))) ^
          a.factorization p.1)⁻¹ = 1 := by
      simpa only [zpow_neg, zpow_natCast, primeClass] using hy
    rw [Finset.prod_inv_distrib, inv_eq_one] at hprod
    change ∏ p ∈ a.primeFactors, c p ^ a.factorization p = 1
    rw [← Finset.prod_attach (f := fun p => c p ^ a.factorization p)]
    refine (Finset.prod_congr rfl fun p _ => ?_).trans hprod
    simp [c, Nat.prime_of_mem_primeFactors p.2]
  have hF_congr {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : IsUnit (a : ZMod N))
      (heq : (a : ZMod N) = (b : ZMod N)) : F a = F b := by
    let u := hu.unit
    let d : ℕ := u⁻¹.val.val + N
    have hd : 0 < d := Nat.add_pos_right _ (Nat.pos_of_ne_zero hN)
    have hd_mod : (d : ZMod N) = (u⁻¹ : (ZMod N)ˣ) := by
      simp [d, ZMod.natCast_zmod_val]
    have h1 : F (a * d) = 1 := hF_mod1 (Nat.mul_pos ha hd) <| by
      rw [Nat.cast_mul, hd_mod, ← hu.unit_spec, Units.mul_inv]
    have h2 : F (b * d) = 1 := hF_mod1 (Nat.mul_pos hb hd) <| by
      rw [Nat.cast_mul, hd_mod, ← heq, ← hu.unit_spec, Units.mul_inv]
    rw [hF_mul ha.ne' hd.ne'] at h1
    rw [hF_mul hb.ne' hd.ne'] at h2
    exact mul_right_cancel (h1.trans h2.symm)
  let rep (u : (ZMod N)ˣ) : ℕ := u.val.val + N
  have hrep_pos (u : (ZMod N)ˣ) : 0 < rep u := Nat.add_pos_right _ (Nat.pos_of_ne_zero hN)
  have hrep_cast (u : (ZMod N)ˣ) : (rep u : ZMod N) = u := by
    simp [rep, ZMod.natCast_zmod_val]
  let toC : Circle →* ℂˣ :=
    { toFun z := Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)
      map_one' := Units.ext (by simp)
      map_mul' x y := Units.ext (by simp) }
  let g : (ZMod N)ˣ →* ℂˣ :=
    { toFun u := toC (F (rep u))
      map_one' := by
        have := hF_mod1 (hrep_pos 1) (by simp [hrep_cast])
        simp [this]
      map_mul' u v := by
        rw [← map_mul, ← hF_mul (hrep_pos u).ne' (hrep_pos v).ne']
        congr 1
        refine hF_congr (hrep_pos (u * v)) (Nat.mul_pos (hrep_pos u) (hrep_pos v)) ?_ ?_
        · rw [hrep_cast]; exact Units.isUnit _
        · simp [hrep_cast] }
  let ψ : DirichletCharacter ℂ N := MulChar.ofUnitHom g
  have hψ_prime (v : Place ℚ) (hnd : ¬(pnorm v ∣ N)) :
      ψ (pnorm v) = (χ₀ (primeClass v) : ℂ) := by
    have hcop : Nat.Coprime (pnorm v) N := (prime_pnorm v).coprime_iff_not_dvd.2 hnd
    have hu : IsUnit ((pnorm v : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 hcop
    rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
    change (F (rep hu.unit) : ℂ) = _
    have heq : F (rep hu.unit) = F (pnorm v) :=
      hF_congr (hrep_pos _) (prime_pnorm v).pos (by rw [hrep_cast]; exact Units.isUnit _)
        (by rw [hrep_cast, hu.unit_spec])
    rw [heq, hF_prime (prime_pnorm v), placeOfPrime_pnorm]
  have hχ_match (v : Place ℚ) (hnd : ¬(pnorm v ∣ N)) :
      (χ (primeClass v) : ℂ) = ψ (pnorm v) * (pnorm v : ℂ) ^ (τ * I) := by
    rw [hχ_eq, Circle.coe_mul, hψ_prime v hnd, normChar_primeClass]
  have htriv_iff : ψ = 1 ↔ χ = normChar τ := by
    constructor
    · intro hψ1
      have hχ₀1 : ∀ z : Class ℚ, χ₀ z = 1 := by
        let pullχ₀ : Idele ℚ →ₜ* Circle := χ₀.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
        have hdiag (a : ℚˣ) : pullχ₀ (diag a) = 1 :=
          (congrArg χ₀ ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)).trans (map_one χ₀)
        let T : Finset (Place ℚ) :=
          N.primeFactors.attach.image fun p =>
            placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2)
        have hnotT (v : Place ℚ) (hv : v ∉ T) : ¬(pnorm v ∣ N) := fun hd => hv <| by
          refine Finset.mem_image.2 ⟨⟨pnorm v, Nat.mem_primeFactors.2 ⟨prime_pnorm v, hd, hN⟩⟩,
            Finset.mem_attach _ _, placeOfPrime_pnorm v⟩
        have hall (x : Idele ℚ) : pullχ₀ x = 1 := by
          refine Ideles.eq_one pullχ₀ hdiag T (fun v hv u => ?_) x
          have hnd : ¬(pnorm v ∣ N) := hnotT v hv
          obtain ⟨n, hn⟩ := exists_norm_eq_zpow u.ne_zero
          let ϖ : (v.adicCompletion ℚ)ˣ := fin v (primeIdele v)
          let u₀ : (v.adicCompletion ℚ)ˣ := u * ϖ ^ n
          have hϖ_norm : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ := by
            rw [fin_eq_ev, norm_ev_primeIdele]
          have hu₀_norm : ‖u₀.1‖ = 1 := by
            simp only [u₀, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow,
              hn, hϖ_norm, inv_zpow', ← zpow_add₀ (pnorm_pos v).ne', add_neg_cancel, zpow_zero]
          have hu₀_mem : atFin v u₀ ∈ level ℚ N := by
            refine ⟨fun w => inf_atFin _, fun v' => ?_⟩
            by_cases hvv' : v' = v
            · subst hvv'
              rw [fin_self, norm_nat_eq_one_of_not_dvd v' hnd]
              exact ⟨hu₀_norm, (norm_sub_le_max _ _).trans (max_le hu₀_norm.le (by simp))⟩
            · rw [fin_ne hvv']
              simp
          have h1 : pullχ₀ (atFin v u₀) = 1 := hker _ ⟨_, hu₀_mem, rfl⟩
          have hϖ_eq : atFin v ϖ = primeIdele v := by
            simp [ϖ, primeIdele]
          have h2 : pullχ₀ (atFin v ϖ) = 1 := by
            change χ₀ (atFin v ϖ : Class ℚ) = 1
            rw [hϖ_eq]
            change χ₀ (primeClass v) = 1
            apply Circle.ext
            rw [Circle.coe_one, ← hψ_prime v hnd, hψ1]
            exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2
              ((prime_pnorm v).coprime_iff_not_dvd.2 hnd))
          have hu_eq : u = u₀ * ϖ ^ (-n) := by
            simp [u₀, mul_assoc, ← zpow_add]
          rw [hu_eq, map_mul, map_mul, map_zpow, map_zpow, h1, h2, one_zpow, mul_one]
        exact QuotientGroup.mk_surjective.forall.2 hall
      exact ContinuousMonoidHom.ext fun z => by rw [hχ_eq, hχ₀1, one_mul]
    · intro hχ_norm
      have hχ₀1 : χ₀ = 1 := by simp [χ₀, hχ_norm]
      have hF1 (m : ℕ) : F m = 1 := by
        refine Finset.prod_eq_one fun p _ => ?_
        simp [c, hχ₀1]
      ext x
      rw [MulChar.ofUnitHom_coe, MulChar.one_apply x.isUnit]
      change (F (rep x) : ℂ) = 1
      simp [hF1]
  have hnorm_iff : χ = normChar τ ↔ ∀ z : Class ℚ, pos z = 0 → χ z = 1 := by
    constructor
    · rintro rfl z hz
      simp [hz]
    · intro hz
      refine ContinuousMonoidHom.ext fun z => ?_
      have h0 := hz (z / real ℚ (pos z)) (by simp)
      have h1 : χ₀ (z / real ℚ (pos z)) = 1 := by
        change χ (z / real ℚ (pos z)) * (normChar τ (z / real ℚ (pos z)))⁻¹ = 1
        rw [h0, one_mul, normChar_coe]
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

theorem Tame.converges_char [Facts ℚ] {μ : Measure (Class ℚ)} (h : Tame μ pos)
    (χ : Class ℚ →ₜ* Circle) : Converges μ pos (χ ·) 0 :=
  h.converges (Continuous.measurable (by fun_prop)) (by simp)

theorem hasSum_laplace [Facts ℚ] (χ : Class ℚ →ₜ* Circle) {s : ℂ} (l : 1 < s.re) :
    HasSum (fun v : DegOne ℚ =>
        Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1))
      (laplace (primes ℚ) pos (χ ·) (s - 1)) :=
  (hasSum_primes (tame_primes.converges_char χ (s - 1) (by simpa))).congr_fun fun v => by
    have : (pnorm v.1 : ℂ) ≠ 0 := mod_cast v.2.ne_zero
    rw [pos_primeClass, neg_sub, sub_eq_add_neg, add_mul, exp_add, one_mul, real_smul]
    push_cast
    rw [exp_log this]
    field_simp

private def badPrimeSum (N : ℕ) (χ : Class ℚ →ₜ* Circle) (s : ℂ) : ℂ :=
  ∑ p ∈ N.primeFactors.attach,
    Real.log p.1 * exp (-(s + 1) * Real.log p.1) *
      χ (primeClass (placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2)))

private theorem continuous_badPrimeSum (N : ℕ) (χ : Class ℚ →ₜ* Circle) :
    Continuous (badPrimeSum N χ) := by
  unfold badPrimeSum
  fun_prop

private theorem laplace_primes_eq_dirichlet [Facts ℚ] {N : ℕ} [NeZero N]
    {χ : Class ℚ →ₜ* Circle} {ψ : DirichletCharacter ℂ N} {τ : ℝ}
    (hmatch : ∀ v : Place ℚ, ¬(pnorm v ∣ N) →
      (χ (primeClass v) : ℂ) = ψ (pnorm v) * (pnorm v : ℂ) ^ (τ * I))
    {s : ℂ} (hs : 0 < s.re) :
    laplace (primes ℚ) pos (χ ·) s =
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
  have hsumP : LSeriesSummable (primed (ψ ·)) w := by
    rw [hEq]
    exact LSeriesSummable.sub hsumΛ hsumR
  let f (v : DegOne ℚ) : ℂ :=
    Real.log (pnorm v.1) * exp (-(s + 1) * Real.log (pnorm v.1)) * χ (primeClass v.1)
  have hf : HasSum f (laplace (primes ℚ) pos (χ ·) s) := by
    simpa [f] using hasSum_laplace χ (s := s + 1) (by simpa using hs)
  let badFin : Finset (DegOne ℚ) :=
    N.primeFactors.attach.image fun p =>
      ⟨placeOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2),
        by simp [Nat.prime_of_mem_primeFactors p.2]⟩
  have hbad_mem (v : DegOne ℚ) : v ∈ badFin ↔ pnorm v.1 ∣ N := by
    constructor
    · intro hv
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
      simpa [pnorm_placeOfPrime] using Nat.dvd_of_mem_primeFactors p.2
    · intro hd
      refine Finset.mem_image.2
        ⟨⟨pnorm v.1, Nat.mem_primeFactors.2 ⟨v.2, hd, NeZero.ne N⟩⟩, Finset.mem_attach _ _, ?_⟩
      ext1
      exact placeOfPrime_pnorm v.1
  have hbad_sum : HasSum (fun v : DegOne ℚ => if pnorm v.1 ∣ N then f v else 0)
      (badPrimeSum N χ s) := by
    have h0 : ∀ v ∉ badFin, (if pnorm v.1 ∣ N then f v else 0) = 0 := fun v hv =>
      if_neg ((hbad_mem v).not.1 hv)
    have hsum_eq : ∑ v ∈ badFin, (if pnorm v.1 ∣ N then f v else 0) = badPrimeSum N χ s := by
      rw [badPrimeSum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        have hd : p.1 ∣ N := Nat.dvd_of_mem_primeFactors p.2
        simp [f, hd, pnorm_placeOfPrime]
      · intro p _ q _ h
        have h' := congrArg (fun v : DegOne ℚ => pnorm v.1) h
        simp only [pnorm_placeOfPrime] at h'
        exact Subtype.ext h'
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero h0
  have hgood_sum : HasSum (fun v : DegOne ℚ => if pnorm v.1 ∣ N then 0 else f v)
      (LSeries (primed (ψ ·)) w) := by
    have hL : HasSum (LSeries.term (primed (ψ ·)) w) (LSeries (primed (ψ ·)) w) := hsumP.hasSum
    have hinj : Function.Injective (fun v : DegOne ℚ => pnorm v.1) := fun v w h =>
      Subtype.ext (pnorm_rat_injective h)
    have hzero : ∀ n ∉ Set.range (fun v : DegOne ℚ => pnorm v.1),
        LSeries.term (primed (ψ ·)) w n = 0 := by
      intro n hn
      have hnp : ¬n.Prime := fun hp => hn ⟨⟨placeOfPrime n hp, by simp [hp]⟩, pnorm_placeOfPrime hp⟩
      rw [LSeries.term]
      split_ifs <;> simp [primed, hnp]
    have hcomp := (hinj.hasSum_iff hzero).2 hL
    refine hcomp.congr_fun fun v => ?_
    symm
    dsimp only [Function.comp_apply]
    rw [LSeries.term_of_ne_zero v.2.ne_zero, primed, if_pos v.2]
    by_cases hd : pnorm v.1 ∣ N
    · rw [if_pos hd]
      have hnu : ¬IsUnit ((pnorm v.1 : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact mt ((v.2.coprime_iff_not_dvd).1) (not_not.2 hd)
      simp [MulChar.map_nonunit ψ hnu]
    · rw [if_neg hd]
      dsimp only [f]
      rw [hmatch v.1 hd,
        cpow_def_of_ne_zero (Nat.cast_ne_zero.2 v.2.ne_zero),
        cpow_def_of_ne_zero (Nat.cast_ne_zero.2 v.2.ne_zero), natCast_log,
        div_eq_mul_inv, ← exp_neg]
      have hexp :
          exp (-(log (pnorm v.1) * w)) =
            exp (-(s + 1) * log (pnorm v.1)) * exp (log (pnorm v.1) * (τ * I)) := by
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
  have htot := hf.unique (hbad_sum.add hgood_sum |>.congr_fun fun v => by split_ifs <;> simp)
  rw [htot, hL_eq]
  ring

theorem laplace_half_normChar [Facts ℚ] (τ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    laplace (half ℚ) pos (normChar τ ·) s = (s - τ * I)⁻¹ := by
  have p := (Facts.measurePreserving_pos (K := ℚ)).restrict_preimage (measurableSet_Ioi (a := 0))
  simp only [laplace, normChar_apply, ← exp_add, ← add_mul]
  rw [half, ← integral_map (f := fun x : ℝ => exp ((-s + τ * I) * x)) p.aemeasurable (by fun_prop),
    p.map_eq, integral_exp_mul_complex_Ioi (by simp [hs]), neg_div, ← div_neg]
  simp [sub_eq_add_neg, add_comm]

theorem laplace_half_eq_zero_of_ne_one [Facts ℚ] (χ : Class ℚ →ₜ* Circle) {u : Class ℚ}
    (hu : pos u = 0) (hne : χ u ≠ 1) (s : ℂ) :
    laplace (half ℚ) pos (χ ·) s = 0 := by
  have hn : (χ u : ℂ) ≠ 1 := mt Circle.coe_eq_one.1 hne
  rw [laplace, half, ← integral_indicator (continuous_pos.measurable measurableSet_Ioi)]
  refine eq_zero_of_mul_eq_self_left hn (.trans ?_ (integral_mul_left_eq_self _ u))
  simp [← integral_const_mul, indicator, hu, mul_left_comm]

theorem exists_continuousOn_laplace_sub [Facts ℚ] (χ : Class ℚ →ₜ* Circle) :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 ≤ s.re} ∧
      ∀ s, 0 < s.re → G s = laplace (primes ℚ) pos (χ ·) s - laplace (half ℚ) pos (χ ·) s := by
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
  · have ⟨u, hu, hne⟩ : ∃ u : Class ℚ, pos u = 0 ∧ χ u ≠ 1 := by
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

theorem zetaCleared_one : zetaCleared 1 = 1 := by
  simp [zetaCleared, DirichletCharacter.LFunctionTrivChar₁]

theorem zetaCleared_eq {s : ℂ} (hs : s ≠ 1) : zetaCleared s = (s - 1) * riemannZeta s := by
  simp [zetaCleared, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]

theorem differentiable_zetaCleared : Differentiable ℂ zetaCleared :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem analyticOrderAt_zetaCleared_ne_top (s : ℂ) : analyticOrderAt zetaCleared s ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1)
    (fun w _ => differentiable_zetaCleared.analyticAt w) isPreconnected_univ trivial trivial
    (by simp [(differentiable_zetaCleared.analyticAt 1).analyticOrderAt_eq_zero.2
      (by simp [zetaCleared_one])])

theorem analyticOrderNatAt_zetaCleared_eq_zero {s : ℂ} :
    analyticOrderNatAt zetaCleared s = 0 ↔ zetaCleared s ≠ 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_zetaCleared_ne_top,
    (differentiable_zetaCleared.analyticAt s).analyticOrderAt_eq_zero]

theorem residues_primes_one [Facts ℚ] :
    Residues (fun s => laplace (primes ℚ) pos (fun _ => (1 : ℂ)) (s - 1))
      (fun s => (if s = 1 then 1 else 0) - analyticOrderNatAt zetaCleared s) := by
  have hmatch : ∀ v : Place ℚ, ¬(pnorm v ∣ 1) →
      (((1 : Class ℚ →ₜ* Circle) (primeClass v)) : ℂ) =
        (1 : DirichletCharacter ℂ 1) (pnorm v) * (pnorm v : ℂ) ^ ((0 : ℝ) * I) := by
    intro v _
    have h1 : ((pnorm v : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [h1]
  have hres := ((Residues.pole 1).sub
    (Residues.logDeriv differentiable_zetaCleared analyticOrderAt_zetaCleared_ne_top)).sub
    (Residues.of_analytic fun s hs =>
      analyticAt_LSeries_dirichletRest (1 : DirichletCharacter ℂ 1) hs)
  refine hres.congr (fun s hs => ?_) (fun s _ => by simp)
  have hsub : 0 < (s - 1).re := by simpa using hs
  have hbad1 : badPrimeSum 1 1 (s - 1) = 0 :=
    Finset.sum_eq_zero fun p _ => absurd p.2 (by simp)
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

theorem residues_half_one [Facts ℚ] {c : ℂ} (le : c.re ≤ 1) :
    Residues (fun s => laplace (half ℚ) pos (fun _ => (1 : ℂ)) (s - c))
      (fun s => if s = c then 1 else 0) := by
  refine (Residues.pole c).congr (fun s hs => ?_) (fun _ _ => rfl)
  have h := laplace_half_normChar (τ := 0) (s := s - c) (by simp; linarith)
  simpa only [normChar_coe, zero_mul, Circle.exp_zero, Circle.coe_one, ofReal_zero,
    sub_zero] using h.symm

end GaussianFoundations.HeckeCharacters₂
