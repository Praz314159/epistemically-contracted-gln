import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import GaussianModel.Foundations.Ideles.Defs
import GaussianModel.Foundations.Flow.LieNoSmallSubgroups

noncomputable section
namespace GaussianFoundations.Ideles
open Filter Topology Function Set MeasureTheory
open scoped Classical

theorem isCompact_ker : IsCompact {c : Class | pos c = 0} := flow.isCompact_ker

theorem isClosed_U (N : ℕ) : IsClosed (U N : Set Class) := by
  change IsClosed {c : Class | pos c = 0 ∧ ∀ p, ‖((c.2 p : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ ≤ ‖(N : ℚ_[p.1])‖}
  rw [ofPred_and, ofPred_forall]
  refine (isClosed_eq continuous_pos continuous_const).inter (isClosed_iInter fun p => ?_)
  have hc : Continuous fun c : Class => ((c.2 p : ℤ_[p.1]) : ℚ_[p.1]) :=
    continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p.1])).comp ((continuous_apply p).comp continuous_snd))
  exact isClosed_le (hc.sub continuous_const).norm continuous_const

theorem isCompact_U (N : ℕ) : IsCompact (U N : Set Class) :=
  isCompact_ker.of_isClosed_subset (isClosed_U N) fun _ h => h.1

theorem exists_U_subset {V : Set Class} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (U N : Set Class) ⊆ V := by
  rw [nhds_prod_eq] at h
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h
  have h1A : (1 : Multiplicative ℝ) ∈ A := mem_of_mem_nhds hA
  rw [nhds_pi, Filter.mem_pi] at hB
  obtain ⟨S, hS, t, ht, htB⟩ := hB
  have hpow (p : Place) : ∃ k : ℕ, ∀ u : (ℤ_[p.1])ˣ, ‖((u : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ ≤ (pnorm p : ℝ)⁻¹ ^ k → u ∈ t p := by
    have hnhds : t p ∈ 𝓝 (1 : (ℤ_[p.1])ˣ) := ht p
    rw [Units.isInducing_embedProduct.nhds_eq_comap] at hnhds
    obtain ⟨W, hW, hWt⟩ := hnhds
    obtain ⟨W₁, hW₁, W₂, hW₂, hW12⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.mem_nhds_iff.1 hW₁
    obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.mem_nhds_iff.1 (MulOpposite.continuous_op.tendsto (1 : ℤ_[p.1]) hW₂)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hε₁ hε₂) (inv_lt_one_of_one_lt₀ (one_lt_pnorm' p))
    refine ⟨k, fun u hu => hWt (hW12 ⟨hB₁ ?_, hB₂ ?_⟩)⟩
    · rw [Metric.mem_ball, dist_eq_norm, PadicInt.norm_def]
      exact hu.trans_lt (hk.trans_le (min_le_left _ _))
    · rw [Metric.mem_ball, dist_eq_norm, PadicInt.norm_def]
      have h1 : ‖((u : ℤ_[p.1]) : ℚ_[p.1])‖ = 1 := PadicInt.norm_units u
      have hm : ((u : ℤ_[p.1]) : ℚ_[p.1]) * ((((u⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1])) = 1 := by
        rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
      have heq : ‖(((u⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ = ‖((u : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ := by
        have := show ‖((u : ℤ_[p.1]) : ℚ_[p.1])‖ * ‖((((u⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1])) - 1‖ =
            ‖((u : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ by rw [← norm_mul, mul_sub_one, hm, norm_sub_rev]
        rwa [h1, one_mul] at this
      exact heq.le.trans_lt (hu.trans_lt (hk.trans_le (min_le_right _ _)))
  choose k hk using hpow
  let N : ℕ := ∏ p ∈ hS.toFinset, p.1 ^ k p
  refine ⟨N, Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.2.ne_zero, fun c hc => hAB ⟨?_, htB fun p hp => ?_⟩⟩
  · have : c.1 = 1 := hc.1
    rwa [this]
  · refine hk p (c.2 p) ((hc.2 p).trans ?_)
    have hd : p.1 ^ k p ∣ N := Finset.dvd_prod_of_mem _ (hS.mem_toFinset.2 hp)
    exact (norm_nat_le_of_dvd p hd).trans (by rw [Nat.cast_pow, norm_pow, Padic.norm_p])

theorem exists_U_le_ker (χ : Class →ₜ* Circle) : ∃ N ≠ 0, ∀ u ∈ U N, χ u = 1 := by
  obtain ⟨N, n, h⟩ := exists_U_subset ((map_continuous χ).tendsto' 1 1 (map_one χ)
    (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial))
  exact ⟨N, n, fun u m => Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => by simpa using h (pow_mem m k)⟩

theorem independent {p q : Place} (ne : p ≠ q) {m n : ℤ} {N : ℕ}
    (h : primeClass p ^ m / primeClass q ^ n ∈ U N) : m = 0 ∧ n = 0 := by
  rw [U_eq_map_level] at h
  obtain ⟨u, hu, he⟩ := h
  have h1 : toClass u = toClass (primeIdele p ^ m / primeIdele q ^ n) := by
    simpa [primeClass] using he
  obtain ⟨a, ha⟩ := (toClass_eq_iff u _).1 h1
  have harch_zpow (v : Place) (k : ℤ) : arch (primeIdele v ^ k).1 = 1 := by
    change ((Units.map arch.toMonoidHom (primeIdele v ^ k)) : ℝ) = 1
    rw [map_zpow, Units.val_zpow_eq_zpow_val]; simp
  have ha1 : a = 1 := by
    have harch : arch (primeIdele p ^ m / primeIdele q ^ n).1 = 1 := by
      rw [div_eq_mul_inv, Units.val_mul, map_mul, harch_zpow, one_mul,
        show (primeIdele q ^ n)⁻¹ = primeIdele q ^ (-n) from (zpow_neg ..).symm, harch_zpow]
    have ha_arch : (a : ℝ) = 1 := by
      have := congrArg (fun x : Idele => arch x.1) ha
      simpa [harch, hu.1] using this.symm
    exact Units.ext (Rat.cast_injective (α := ℝ) (by simpa using ha_arch))
  subst ha1
  rw [map_one, mul_one] at ha
  have hnorm (v : Place) : ‖ev v (primeIdele p ^ m / primeIdele q ^ n).1‖ = 1 := ha ▸ (hu.2 v).1
  have hp : (pnorm p : ℝ) ^ (-m) = 1 := by
    have := hnorm p
    rw [div_eq_mul_inv, Units.val_mul, map_mul, ev_inv, ev_zpow, ev_zpow, ev_primeIdele_ne ne,
      one_zpow, inv_one, mul_one, norm_zpow, norm_ev_primeIdele, inv_zpow'] at this
    exact this
  have hq : (pnorm q : ℝ) ^ n = 1 := by
    have := hnorm q
    rw [div_eq_mul_inv, Units.val_mul, map_mul, ev_inv, ev_zpow, ev_zpow, ev_primeIdele_ne ne.symm,
      one_zpow, one_mul, norm_inv, norm_zpow, norm_ev_primeIdele, inv_zpow', zpow_neg, inv_inv] at this
    exact this
  exact ⟨by simpa [zpow_eq_one_iff_right₀ (pnorm_pos p).le (one_lt_pnorm' p).ne'] using hp,
    by simpa [zpow_eq_one_iff_right₀ (pnorm_pos q).le (one_lt_pnorm' q).ne'] using hq⟩

def onto : Onto flow := ⟨toFlow, toFlow.surjective, fun _ => rfl, fun _ => rfl⟩

namespace Onto
variable {Z Z' : Flow} (f : Onto Z)

def hom : flow.Hom Z := ⟨f.map, f.surjective, f.pos_map, f.map_real⟩

def trans (g : Z.Hom Z') : Onto Z' :=
  ⟨g.1.comp f.map, g.surjective.comp f.surjective, fun c => (g.pos_map _).trans (f.pos_map c),
    fun t => (congrArg g (f.map_real t)).trans (g.map_real t)⟩

include f in
theorem isMulCommutative : IsMulCommutative Z := f.hom.isMulCommutative

theorem lie {N : ℕ} (n : N ≠ 0) (h : ∀ u ∈ U N, f.map u = 1) : Z.Lie := by
  refine Flow.lie_of_open (E := ℝ) ⟨fun t => f.map (real t), by simp, fun s t => by rw [real_add, map_mul]⟩
    (f.map.continuous.comp continuous_real) fun V m => ?_
  let V' : Set ℝ := (fun t => f.map (real t)) ⁻¹' V
  let W : Set ZHatUnit := {u | ∀ p, ‖((u p : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ ≤ ‖(N : ℚ_[p.1])‖}
  let O : Set Class := ((Multiplicative.toAdd (α := ℝ)) ⁻¹' V') ×ˢ W
  have hO_mem : O ∈ 𝓝 (1 : Class) := by
    rw [show (1 : Class) = (1, 1) from rfl, nhds_prod_eq]
    refine Filter.prod_mem_prod ((continuous_toAdd (X := ℝ)).tendsto' 1 0 rfl m) ?_
    have hSf : {p : Place | p.1 ∣ N}.Finite :=
      (N.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
        fun p hp => Nat.mem_primeFactors.2 ⟨p.2, hp, n⟩
    have hopen_u : IsOpen W := by
      have heq : W = {p : Place | p.1 ∣ N}.pi fun p => {u : (ℤ_[p.1])ˣ | ‖((u : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ ≤ ‖(N : ℚ_[p.1])‖} := by
        ext u; simp only [W, Set.mem_setOf_eq, Set.mem_pi]; constructor
        · exact fun hu p _ => hu p
        · intro hu p
          by_cases hd : p.1 ∣ N
          · exact hu p hd
          · rw [Padic.norm_natCast_eq_one_iff.2 (p.2.coprime_iff_not_dvd.2 hd), sub_eq_add_neg]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (PadicInt.norm_units (u p)).le (by simp))
      rw [heq]
      refine isOpen_set_pi hSf fun p _ => ?_
      have hpos : ‖(N : ℚ_[p.1])‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 n)
      exact (IsUltrametricDist.isOpen_closedBall (1 : ℚ_[p.1]) hpos).preimage
        (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p.1])))
    exact hopen_u.mem_nhds (by simp [W])
  have ho : IsOpenMap f.map := f.hom.isOpenMap
  have himg : f.map '' O ∈ 𝓝 (1 : Z) := by simpa only [map_one] using ho.image_mem_nhds hO_mem
  refine Filter.mem_of_superset himg ?_
  rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
  have h1 : f.map (1, u) = 1 := h (1, u) ⟨rfl, hu⟩
  have h2 : f.map (t, u) = f.map (real t.toAdd) := by
    rw [show ((t, u) : Class) = real t.toAdd * (1, u) by simp [real], map_mul, h1, mul_one]
  rw [h2]; exact ht

theorem independent {N : ℕ} (ker : ∀ c, f.map c = 1 → c ∈ U N) {p q : Place} (ne : p ≠ q) {m n : ℤ}
    (h : f.map (primeClass p) ^ m = f.map (primeClass q) ^ n) : m = 0 ∧ n = 0 :=
  Ideles.independent ne (ker _ (by simp [h]))

theorem exists_factor {G : Type*} [Group G] [TopologicalSpace G] (χ : Class →ₜ* G) (h : ∀ c, f.map c = 1 → χ c = 1) :
    ∃ ψ : Z →ₜ* G, ∀ c, ψ (f.map c) = χ c := by
  let ψ := f.map.toMonoidHom.liftOfSurjective f.surjective ⟨χ.toMonoidHom, h⟩
  have e (c) : ψ (f.map c) = χ c := f.map.toMonoidHom.liftOfRightInverse_comp_apply ..
  exact ⟨⟨ψ, f.hom.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous χ).congr fun c => (e c).symm)⟩, e⟩

end Onto

section
variable (S : Subgroup Class) (closed : IsClosed (S : Set Class)) (zero : ∀ c ∈ S, pos c = 0)

def inFlow : Subgroup flow := S

def quotient : Flow := flow.quotient (inFlow S) closed zero

def toQuotient : Onto (quotient S closed zero) :=
  onto.trans (flow.toQuotient (inFlow S) closed zero)

instance : IsMulCommutative (quotient S closed zero) := (toQuotient S closed zero).isMulCommutative

variable {S closed zero}

@[simp] theorem toQuotient_eq_one {c : Class} : (toQuotient S closed zero).map c = 1 ↔ c ∈ S :=
  Flow.toQuotient_eq_one (S := inFlow S) (z := toFlow c)

theorem lie_quotient {N : ℕ} (n : N ≠ 0) (h : U N ≤ S) : (quotient S closed zero).Lie :=
  (toQuotient S closed zero).lie n fun _ m => toQuotient_eq_one.2 (h m)

end

theorem measurePreserving_pos : MeasurePreserving pos := flow.measurePreserving_pos

theorem measurePreserving_toFlow : MeasurePreserving toFlow := MeasurePreserving.id _

instance instFacts : Facts where
  t2 := inferInstanceAs (T2Space flow)
  locallyCompact := inferInstanceAs (LocallyCompactSpace flow)
  secondCountable := inferInstanceAs (SecondCountableTopology flow)
  haar := inferInstanceAs (volume : Measure flow).IsHaarMeasure
  isCompact_preimage_pos := flow.isCompact_preimage_pos
  measurePreserving_pos := measurePreserving_pos
  measurePreserving f := f.hom.measurePreserving
  exists_U_subset := exists_U_subset
  exists_U_le_ker := exists_U_le_ker

end GaussianFoundations.Ideles