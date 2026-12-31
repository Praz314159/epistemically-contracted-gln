import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Quotient
import GaussianModel.Foundations.Ideles.Defs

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

namespace Onto
variable {Z : Flow} (f : Onto Z)

include f in
theorem isMulCommutative : IsMulCommutative Z :=
  ⟨⟨f.surjective.forall₂.2 fun a b => by rw [← map_mul, mul_comm, map_mul]⟩⟩

theorem lie {N : ℕ} (n : N ≠ 0) (h : ∀ u ∈ U N, f.map u = 1) : Z.Lie := by
  let W : Set Class := {c | |pos c| < 1 ∧ (ofClass c).1 - 1 ∈ multiples N}
  have hW_open : IsOpen W :=
    (isOpen_Iio.preimage continuous_pos.abs).inter
      ((isOpen_multiples n).preimage
        ((Units.continuous_val.comp (map_continuous ofClass)).sub continuous_const))
  have h1W : (1 : Class) ∈ W := ⟨by simp, by simp⟩
  have hopen : IsOpenMap f.map :=
    MonoidHom.isOpenMap_of_sigmaCompact f.map.toMonoidHom f.surjective (map_continuous f.map)
  refine Z.lie_of_real_image ((hopen W hW_open).mem_nhds ⟨1, h1W, map_one f.map⟩) ?_
  rintro _ ⟨c, ⟨hpos, hmul⟩, rfl⟩
  have hu : ((1, c.2) : Class) ∈ U N := ⟨rfl, fun p => by simpa [ev_ofClass] using hmul p⟩
  have hc : c = real (pos c) * (1, c.2) := Prod.ext (by simp [real, pos]) (by simp [real])
  exact ⟨by simpa using hpos, by simpa [h _ hu] using congrArg f.map hc⟩

theorem independent {N : ℕ} (ker : ∀ c, f.map c = 1 → c ∈ U N) {p q : Place} (ne : p ≠ q) {m n : ℤ}
    (h : f.map (primeClass p) ^ m = f.map (primeClass q) ^ n) : m = 0 ∧ n = 0 :=
  Ideles.independent ne (ker _ (by simp [h]))

theorem exists_factor {G : Type*} [Group G] [TopologicalSpace G] (χ : Class →ₜ* G)
    (h : ∀ c, f.map c = 1 → χ c = 1) : ∃ ψ : Z →ₜ* G, ∀ c, ψ (f.map c) = χ c := by
  let ψ := f.map.toMonoidHom.liftOfSurjective f.surjective ⟨χ.toMonoidHom, h⟩
  have e (c) : ψ (f.map c) = χ c := f.map.toMonoidHom.liftOfRightInverse_comp_apply ..
  have ho : IsOpenQuotientMap f.map :=
    ⟨f.surjective, map_continuous f.map,
      MonoidHom.isOpenMap_of_sigmaCompact f.map.toMonoidHom f.surjective (map_continuous f.map)⟩
  exact ⟨⟨ψ, ho.continuous_comp_iff.1 ((map_continuous χ).congr fun c => (e c).symm)⟩, e⟩

end Onto

section QuotientFlow
variable (S : Subgroup Class) (closed : IsClosed (S : Set Class)) (zero : ∀ c ∈ S, pos c = 0)

def unitSubgroup : Subgroup ZHatUnit := S.comap (MonoidHom.inr (Multiplicative ℝ) ZHatUnit)

def unitDist (u : ZHatUnit) : ℝ :=
  Metric.infDist (toFlow (1, u)) (toFlow.symm ⁻¹' (S : Set Class))

theorem infDist_unit_eq {S : Subgroup Class} {u v : ZHatUnit} (h : u⁻¹ * v ∈ unitSubgroup S) :
    unitDist S u = unitDist S v := by
  let g : flow := toFlow (1, u⁻¹ * v)
  have hg : toFlow (1, v) = toFlow (1, u) * g := by
    rw [← map_mul]; simp
  have himg : (· * g) '' (toFlow.symm ⁻¹' (S : Set Class)) = toFlow.symm ⁻¹' (S : Set Class) := by
    ext x
    refine ⟨?_, fun hx => ⟨x * g⁻¹, ?_, by simp⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, map_mul, ContinuousMulEquiv.symm_apply_apply]
      exact S.mul_mem hy h
    · rw [mem_preimage, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      exact S.mul_mem hx (S.inv_mem h)
  have hiso : Isometry (· * g) := Isometry.of_dist_eq fun _ _ => by simp
  simpa [unitDist, hg, himg] using (Metric.infDist_image (x := toFlow (1, u))
    (t := toFlow.symm ⁻¹' (S : Set Class)) hiso).symm

theorem infDist_unit_mul_le {S : Subgroup Class} (closed : IsClosed (S : Set Class))
    (u v : ZHatUnit) :
    unitDist S (u * v) ≤ unitDist S u + unitDist S v := by
  have hcl : IsClosed (toFlow.symm ⁻¹' (S : Set Class)) :=
    closed.preimage (map_continuous toFlow.symm)
  have hne : (toFlow.symm ⁻¹' (S : Set Class)).Nonempty := ⟨1, S.one_mem⟩
  obtain ⟨a, ha, hda⟩ := hcl.exists_infDist_eq_dist hne (toFlow (1, u))
  obtain ⟨b, hb, hdb⟩ := hcl.exists_infDist_eq_dist hne (toFlow (1, v))
  have hab : a * b ∈ toFlow.symm ⁻¹' (S : Set Class) := by
    rw [mem_preimage, SetLike.mem_coe, map_mul]
    exact S.mul_mem ha hb
  calc unitDist S (u * v)
      ≤ dist (toFlow (1, u * v)) (a * b) := Metric.infDist_le_dist_of_mem hab
    _ = dist (toFlow (1, u) * toFlow (1, v)) (a * b) := by
        rw [← map_mul, Prod.mk_mul_mk, one_mul]
    _ ≤ dist (toFlow (1, u)) a + dist (toFlow (1, v)) b := flow.dist_mul_mul_le _ _ _ _
    _ = unitDist S u + unitDist S v := by rw [unitDist, unitDist, hda, hdb]

theorem infDist_unit_inv {S : Subgroup Class} (u : ZHatUnit) :
    unitDist S u⁻¹ = unitDist S u := by
  have hpt : toFlow (1, u⁻¹) = (toFlow (1, u))⁻¹ := by
    rw [← map_inv]
    simp
  simp only [unitDist, hpt, Metric.infDist, Metric.infEDist]
  congr 1
  rw [← (Equiv.inv flow).iInf_comp]
  refine iInf_congr fun y => ?_
  have hmem : y⁻¹ ∈ toFlow.symm ⁻¹' (S : Set Class) ↔ y ∈ toFlow.symm ⁻¹' (S : Set Class) := by
    simp only [Set.mem_preimage, SetLike.mem_coe, map_inv, S.inv_mem_iff]
  simp only [Function.comp_apply, Equiv.inv_apply, hmem, edist_dist, dist_inv_inv]

def quotientNorm : GroupNorm (ZHatUnit ⧸ unitSubgroup S) where
  toFun := Quotient.lift (unitDist S) fun _ _ h =>
    infDist_unit_eq (QuotientGroup.leftRel_apply.1 h)
  map_one' := Metric.infDist_zero_of_mem S.one_mem
  mul_le' := by rintro ⟨u⟩ ⟨v⟩; exact infDist_unit_mul_le closed u v
  inv' := by rintro ⟨u⟩; exact infDist_unit_inv u
  eq_one_of_map_eq_zero' := by
    rintro ⟨u⟩ h
    have hcl : IsClosed (toFlow.symm ⁻¹' (S : Set Class)) :=
      closed.preimage (map_continuous toFlow.symm)
    have hm : toFlow (1, u) ∈ toFlow.symm ⁻¹' (S : Set Class) :=
      (hcl.mem_iff_infDist_zero ⟨1, S.one_mem⟩).2 h
    exact (QuotientGroup.eq_one_iff u).2 hm

theorem continuous_quotientNorm : Continuous (quotientNorm S closed) :=
  (QuotientGroup.isQuotientMap_mk (unitSubgroup S)).continuous_iff.2
    ((Metric.continuous_infDist_pt _).comp
      ((map_continuous toFlow).comp (continuous_const.prodMk continuous_id)))

instance : CompactSpace (ZHatUnit ⧸ unitSubgroup S) :=
  QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk

def quotient : Flow :=
  Flow.ofGroupNorm (ZHatUnit ⧸ unitSubgroup S) (quotientNorm S closed)
    (continuous_quotientNorm S closed)

def toQuotient (S : Subgroup Class) (closed : IsClosed (S : Set Class))
    (_ : ∀ c ∈ S, pos c = 0) : Onto (quotient S closed) where
  map := ContinuousMonoidHom.prodMap (.id _)
    ⟨QuotientGroup.mk' (unitSubgroup S), QuotientGroup.continuous_mk⟩
  surjective := Function.surjective_id.prodMap QuotientGroup.mk_surjective
  pos_map _ := rfl
  map_real _ := rfl

instance : IsMulCommutative (quotient S closed) :=
  inferInstanceAs (IsMulCommutative (Flow.ofGroupNorm (ZHatUnit ⧸ unitSubgroup S)
    (quotientNorm S closed) (continuous_quotientNorm S closed)))

@[simp] theorem toQuotient_eq_one {S : Subgroup Class} {closed : IsClosed (S : Set Class)}
    {zero : ∀ c ∈ S, pos c = 0} {c : Class} :
    (toQuotient S closed zero).map c = 1 ↔ c ∈ S := by
  change (c.1, (c.2 : ZHatUnit ⧸ unitSubgroup S)) = (1, 1) ↔ c ∈ S
  rw [Prod.mk.injEq, QuotientGroup.eq_one_iff]
  exact ⟨fun ⟨h1, h2⟩ => by rwa [← Prod.eta c, h1],
    fun h => ⟨zero c h, by rwa [← show (1, c.2) = c from Prod.ext (zero c h).symm rfl] at h⟩⟩

end QuotientFlow

instance instFacts : Facts where
  t2 := inferInstanceAs (T2Space flow)
  locallyCompact := inferInstanceAs (LocallyCompactSpace flow)
  secondCountable := inferInstanceAs (SecondCountableTopology flow)
  haar := inferInstanceAs (volume : Measure flow).IsHaarMeasure
  isCompact_preimage_pos := flow.isCompact_preimage_pos
  measurePreserving_pos := flow.measurePreserving_pos
  measurePreserving f :=
    Flow.measurePreserving_of_surjective
      ⟨f.map.toMonoidHom.comp toFlow.symm.toMonoidHom,
        f.map.continuous.comp toFlow.symm.continuous⟩
      (f.surjective.comp toFlow.symm.surjective)
      f.pos_map
  exists_U_subset := exists_U_subset
  exists_U_le_ker := exists_U_le_ker

end GaussianFoundations.Ideles
