import Mathlib.MeasureTheory.Measure.Regular
import GaussianModel.Foundations.Ideles.Sites

noncomputable section
namespace GaussianFoundations.Ideles
open Filter Topology Function Set MeasureTheory
open scoped Classical

variable {α β : Type*} {N j : ℕ} {y : Adele → α} {x u : Idele} {z z' : Adele} {a b : ℚ} {δ ε : ℝ}

/-! ### `sites_lt` via finite cylinder cover of compact sets in `cube 1` -/

private def cyl (M : ℕ) (r : ZMod M) : Set ZHat :=
  {w | ∀ p : Place, p.1 ∣ M → PadicInt.toZModPow (M.factorization p.1) (w p) = ZMod.cast r}

private theorem isOpen_cyl {M : ℕ} (hM : M ≠ 0) (r : ZMod M) : IsOpen (cyl M r) := by
  have hSf : {p : Place | p.1 ∣ M}.Finite :=
    (M.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
      fun p hp => Nat.mem_primeFactors.2 ⟨p.2, hp, hM⟩
  have heq : cyl M r = {p : Place | p.1 ∣ M}.pi fun p =>
      {w : ℤ_[p.1] | PadicInt.toZModPow (M.factorization p.1) w = ZMod.cast r} := by
    ext w; rfl
  rw [heq]
  refine isOpen_set_pi hSf fun p _ => ?_
  by_cases hne : ∃ w₀ : ℤ_[p.1], PadicInt.toZModPow (M.factorization p.1) w₀ = ZMod.cast r
  · obtain ⟨w₀, hw₀⟩ := hne
    have hpow_ne : ((p.1 : ℝ) ^ (-(M.factorization p.1 : ℤ))) ≠ 0 := (zpow_pos (pnorm_pos p) _).ne'
    convert IsUltrametricDist.isOpen_closedBall w₀ hpow_ne
    ext w
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_eq_norm,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero, hw₀]
  · convert isOpen_empty
    ext w; exact ⟨fun h => hne ⟨w, h⟩, False.elim⟩

private theorem cyl_partition {M : ℕ} (hM : M ≠ 0) : (⋃ s : ZMod M, cyl M s) = Set.univ := by
  ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let S : Finset Place := (M.primeFactors.attach).image fun ⟨q, hq⟩ => ⟨q, (Nat.mem_primeFactors.1 hq).1⟩
  obtain ⟨m, -, hm⟩ := exists_nat_approx S (fun p => M.factorization p.1) w
  refine ⟨(m : ZMod M), fun p hp => ?_⟩
  have hpS : p ∈ S := Finset.mem_image.2 ⟨⟨p.1, Nat.mem_primeFactors.2 ⟨p.2, hp, hM⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hdvd : p.1 ^ M.factorization p.1 ∣ M := Nat.ordProj_dvd M p.1
  rw [ZMod.cast_natCast hdvd, ← map_natCast (PadicInt.toZModPow _)]
  symm; rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
  simpa [PadicInt.coe_sub] using hm p hpS

private theorem dvd_of_prime_pow_dvd {M n : ℕ} (hM : M ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ^ M.factorization p ∣ n) : M ∣ n := by
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hM]
  have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ^ M.factorization p ∣ n) →
      (∏ p ∈ T, p ^ M.factorization p) ∣ n := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have hcop : (p ^ M.factorization p).Coprime (∏ q ∈ T, q ^ M.factorization q) :=
        Nat.Coprime.prod_right fun q hq =>
          ((Nat.coprime_primes (hT p (Finset.mem_insert_self _ _)).1
            (hT q (Finset.mem_insert_of_mem hq)).1).2 (fun e => hp (e ▸ hq))).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (hT p (Finset.mem_insert_self _ _)).2
        (ih fun q hq => hT q (Finset.mem_insert_of_mem hq))
  exact haux M.primeFactors fun p hp => ⟨(Nat.mem_primeFactors.1 hp).1, h p (Nat.mem_primeFactors.1 hp).1⟩

private theorem cyl_pairwise_disjoint {M : ℕ} (hM : M ≠ 0) : Pairwise (Disjoint on cyl M) := by
  haveI : NeZero M := ⟨hM⟩
  intro s₁ s₂ hne
  refine Set.disjoint_left.2 fun w h1 h2 => hne ?_
  rw [← ZMod.natCast_zmod_val s₁, ← ZMod.natCast_zmod_val s₂, ZMod.natCast_eq_natCast_iff]
  have hprime (p : ℕ) (hp : p.Prime) : p ^ M.factorization p ∣ Int.natAbs ((s₁.val : ℤ) - s₂.val) := by
    by_cases hd : p ∣ M
    · have heq := (h1 ⟨p, hp⟩ hd).symm.trans (h2 ⟨p, hp⟩ hd)
      have hdvd : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
      rw [← ZMod.natCast_zmod_val s₁, ← ZMod.natCast_zmod_val s₂,
        ZMod.cast_natCast hdvd, ZMod.cast_natCast hdvd] at heq
      have hsub : (((s₁.val : ℤ) - (s₂.val : ℤ) : ℤ) : ZMod (p ^ M.factorization p)) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, heq, sub_self]
      exact Int.ofNat_dvd_left.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hsub)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]; exact one_dvd _
  have hdvdM : M ∣ Int.natAbs ((s₁.val : ℤ) - s₂.val) := dvd_of_prime_pow_dvd hM hprime
  have hmodZ : ((s₁.val : ℤ) : ZMod M) = ((s₂.val : ℤ) : ZMod M) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.ofNat_dvd_left.2 hdvdM
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using hmodZ)

private theorem haarZHat_cyl {M : ℕ} (hM : M ≠ 0) (r : ZMod M) :
    haarZHat (cyl M r) = (M : ENNReal)⁻¹ := by
  haveI : NeZero M := ⟨hM⟩
  have hshift (s : ZMod M) : cyl M s = (· + fun p : Place => (-((s.val : ℕ) : ℤ_[p.1]))) ⁻¹' cyl M 0 := by
    ext w
    simp only [cyl, Set.mem_setOf_eq, Set.mem_preimage]
    refine forall₂_congr fun p hp => ?_
    have hdvd : p.1 ^ M.factorization p.1 ∣ M := Nat.ordProj_dvd M p.1
    have hcast : (ZMod.cast (s : ZMod M) : ZMod (p.1 ^ M.factorization p.1)) = (s.val : ZMod (p.1 ^ M.factorization p.1)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val s]
      exact ZMod.cast_natCast (R := ZMod (p.1 ^ M.factorization p.1)) hdvd s.val
    rw [Pi.add_apply, map_add, map_neg, map_natCast, ZMod.cast_zero, hcast, add_neg_eq_zero]
  have hmeas (s : ZMod M) : haarZHat (cyl M s) = haarZHat (cyl M 0) := by
    rw [hshift s, measure_preimage_add_right]
  have hsum : ∑ s : ZMod M, haarZHat (cyl M s) = 1 := by
    rw [← measure_biUnion_finset ((cyl_pairwise_disjoint hM).set_pairwise _)
      fun s _ => (isOpen_cyl hM s).measurableSet]
    have huniv : (⋃ s ∈ (Finset.univ : Finset (ZMod M)), cyl M s) = Set.univ := by
      simpa using cyl_partition hM
    rw [huniv, measure_univ]
  simp only [hmeas, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hM0 : (M : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hMt : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
  rw [hmeas]
  calc haarZHat (cyl M 0)
      = (M : ENNReal)⁻¹ * ((M : ENNReal) * haarZHat (cyl M 0)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hM0 hMt, one_mul]
    _ = (M : ENNReal)⁻¹ := by rw [hsum, mul_one]

private theorem cyl_subset_of_dvd_of_nonempty {M₁ M₀ : ℕ} (hM₀ : M₀ ≠ 0) (hdvd : M₁ ∣ M₀)
    {r₁ : ZMod M₁} {r₀ : ZMod M₀} (hne : (cyl M₀ r₀ ∩ cyl M₁ r₁).Nonempty) :
    cyl M₀ r₀ ⊆ cyl M₁ r₁ := by
  obtain ⟨w₀, hw₀, hw₁⟩ := hne
  intro w hw p hp₁
  have hp₀ : p.1 ∣ M₀ := hp₁.trans hdvd
  have hle : M₁.factorization p.1 ≤ M₀.factorization p.1 :=
    (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hM₀ hdvd) hM₀).2 hdvd p.1
  calc PadicInt.toZModPow (M₁.factorization p.1) (w p)
      = ZMod.cast (PadicInt.toZModPow (M₀.factorization p.1) (w p)) := (PadicInt.cast_toZModPow _ _ hle (w p)).symm
    _ = ZMod.cast (ZMod.cast r₀ : ZMod (p.1 ^ M₀.factorization p.1)) := by rw [hw p hp₀]
    _ = ZMod.cast (PadicInt.toZModPow (M₀.factorization p.1) (w₀ p)) := by rw [hw₀ p hp₀]
    _ = PadicInt.toZModPow (M₁.factorization p.1) (w₀ p) := PadicInt.cast_toZModPow _ _ hle (w₀ p)
    _ = ZMod.cast r₁ := hw₁ p hp₁

private theorem ncard_ap_in_box_cyl {x : Idele} {z : Adele} {r₀ : ℚ} (hr₀ : site x z r₀ ∈ integral)
    {M : ℕ} (hM : M ≠ 0) (r : ZMod M) {a b : ℝ} (hab : a ≤ b) :
    ((site x z ⁻¹' (emb '' (Set.Icc a b ×ˢ cyl M r))).ncard : ℝ) ≤
      (b - a) / (M * inorm x) + 1 := by
  haveI : NeZero M := ⟨hM⟩
  let w₀ : ZHat := fun p => ⟨ev p (site x z r₀), hr₀ p⟩
  let u : ZHatUnit := (toClass x).2
  let t₀ : ℝ := arch (site x z r₀)
  let s : ℝ := inorm x
  have hs : 0 < s := inorm_pos x
  let f : ℤ → ℚ := fun k => r₀ + (ratPart x : ℚ)⁻¹ * k
  have hf_inj : Injective f := fun k₁ k₂ h => by
    have h1 : (ratPart x : ℚ)⁻¹ * k₁ = (ratPart x : ℚ)⁻¹ * k₂ := add_left_cancel h
    exact Int.cast_injective (mul_left_cancel₀ (inv_ne_zero (ratPart x).ne_zero) h1)
  have hmem_iff (k : ℤ) : site x z (f k) ∈ emb '' (Set.Icc a b ×ˢ cyl M r) ↔
      (a ≤ t₀ + s * k ∧ t₀ + s * k ≤ b) ∧
      ∀ p : Place, p.1 ∣ M → PadicInt.toZModPow (M.factorization p.1)
        (w₀ p + (u p : ℤ_[p.1]) * (k : ℤ_[p.1])) = ZMod.cast r := by
    constructor
    · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, he⟩
      have ht_eq : t = t₀ + s * k := by
        have := congrArg arch he; simpa [arch_emb, arch_site_ap, t₀, s, f] using this
      have hw_eq (p : Place) : w p = w₀ p + (u p : ℤ_[p.1]) * (k : ℤ_[p.1]) := Subtype.ext <| by
        have := congrArg (ev p) he
        rw [ev_emb, ev_site_ap] at this
        change (w p : ℚ_[p.1]) = ((w₀ p + (u p : ℤ_[p.1]) * (k : ℤ_[p.1]) : ℤ_[p.1]) : ℚ_[p.1])
        rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast]
        exact this
      exact ⟨ht_eq ▸ ht, fun p hp => hw_eq p ▸ hw p hp⟩
    · rintro ⟨ht, hw⟩
      refine ⟨(t₀ + s * k, fun p => w₀ p + (u p : ℤ_[p.1]) * (k : ℤ_[p.1])), ⟨ht, hw⟩,
        Adele.ext (by simp [arch_emb, arch_site_ap, t₀, s, f]) (fun p => ?_)⟩
      rw [ev_emb, ev_site_ap]
      change ((w₀ p + (u p : ℤ_[p.1]) * (k : ℤ_[p.1]) : ℤ_[p.1]) : ℚ_[p.1]) = _
      rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast]
  by_cases hne : ∃ k₀ : ℤ, site x z (f k₀) ∈ emb '' (Set.Icc a b ×ˢ cyl M r)
  · obtain ⟨k₀, hk₀⟩ := hne
    have hstep (k : ℤ) (hk : site x z (f k) ∈ emb '' (Set.Icc a b ×ˢ cyl M r)) : (M : ℤ) ∣ k - k₀ := by
      have hw1 := (hmem_iff k).1 hk |>.2
      have hw0 := (hmem_iff k₀).1 hk₀ |>.2
      have hprime (p : ℕ) (hp : p.Prime) : (p ^ M.factorization p : ℤ) ∣ k - k₀ := by
        haveI : Fact p.Prime := ⟨hp⟩
        by_cases hd : p ∣ M
        · have heq := (hw1 ⟨p, hp⟩ hd).trans (hw0 ⟨p, hp⟩ hd).symm
          simp only [map_add, map_mul, map_intCast, add_right_inj] at heq
          have hu_unit : IsUnit (PadicInt.toZModPow (M.factorization p) (u ⟨p, hp⟩ : ℤ_[p])) :=
            (u ⟨p, hp⟩).isUnit.map _
          have hsub : PadicInt.toZModPow (M.factorization p) (u ⟨p, hp⟩ : ℤ_[p]) *
              (((k - k₀ : ℤ) : ZMod (p ^ M.factorization p))) = 0 := by
            rw [Int.cast_sub, mul_sub, heq, sub_self]
          have h0 : ((k - k₀ : ℤ) : ZMod (p ^ M.factorization p)) = 0 :=
            hu_unit.mul_right_eq_zero.1 hsub
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
        · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]; exact one_dvd _
      have hnat : M ∣ (k - k₀).natAbs :=
        dvd_of_prime_pow_dvd hM fun p hp => Int.ofNat_dvd_left.1 (by exact_mod_cast hprime p hp)
      exact Int.ofNat_dvd_left.2 hnat
    let g : ℤ → ℚ := fun m => f (k₀ + M * m)
    have hg_inj : Injective g := fun m₁ m₂ h => by
      have h1 := hf_inj h
      have h2 : (M : ℤ) * m₁ = (M : ℤ) * m₂ := add_left_cancel h1
      exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hM) h2
    let S : Finset ℤ := Finset.Icc ⌈(a - (t₀ + s * k₀)) / (M * s)⌉ ⌊(b - (t₀ + s * k₀)) / (M * s)⌋
    have hsub : site x z ⁻¹' (emb '' (Set.Icc a b ×ˢ cyl M r)) ⊆ g '' (S : Set ℤ) := by
      intro q hq
      have hq_int : site x z q ∈ integral := by
        rcases hq with ⟨w, -, he⟩; rw [← he]; exact range_emb.le ⟨w, rfl⟩
      obtain ⟨k, rfl⟩ := (mem_integral_site_iff hr₀).1 hq_int
      obtain ⟨m, hm⟩ := hstep k hq
      have hk_eq : k = k₀ + M * m := by linarith
      refine ⟨m, ?_, by simp [g, f, hk_eq]⟩
      rw [Finset.mem_coe, ← mem_Icc_iff_int_bounds (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)) hs)]
      have ht := ((hmem_iff k).1 hq).1
      rw [hk_eq] at ht; push_cast at ht
      constructor <;> linarith
    have hcard := Set.ncard_le_ncard hsub ((S.finite_toSet).image g)
    rw [Set.ncard_image_of_injective _ hg_inj, Set.ncard_coe_finset] at hcard
    exact (Nat.cast_le.2 hcard).trans
      (card_int_Icc_bounds (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)) hs) hab).2
  · have hempty : site x z ⁻¹' (emb '' (Set.Icc a b ×ˢ cyl M r)) = ∅ := by
      ext q; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hq
      have hq_int : site x z q ∈ integral := by
        rcases hq with ⟨w, -, he⟩; rw [← he]; exact range_emb.le ⟨w, rfl⟩
      obtain ⟨k, rfl⟩ := (mem_integral_site_iff hr₀).1 hq_int
      exact hne ⟨k, hq⟩
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    have : 0 ≤ (b - a) / (M * s) := div_nonneg (sub_nonneg.2 hab) (by positivity)
    linarith

private theorem ncard_biUnion_finset_le {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := Set.ncard_union_le (f a) (⋃ i ∈ s, f i)
    exact h1.trans (Nat.add_le_add_left (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

theorem sites_lt {C : Set Adele} {t : ℝ} (h : IsCompact C) (hsub : C ⊆ cube 1) (lt : volume.real C < t) :
    ∀ᶠ x in fine, ∀ z, inorm x * (site x z ⁻¹' C).ncard < t := by
  have ht_pos : 0 < t := lt_of_le_of_lt measureReal_nonneg lt
  by_cases hCempty : C = ∅
  · subst hCempty; exact .of_forall fun x z => by simpa using ht_pos
  let μ : Measure (ℝ × ZHat) := (volume : Measure ℝ).prod haarZHat
  let K : Set (ℝ × ZHat) := emb ⁻¹' C
  have hcl : Topology.IsClosedEmbedding emb :=
    ⟨isOpenEmbedding_emb.isEmbedding, range_emb.symm ▸ isClosed_integral⟩
  have hK_comp : IsCompact K := hcl.isCompact_preimage h
  have hC_eq : C = emb '' K := (Set.image_preimage_eq_iff.2 (by rw [range_emb]; exact fun z hz => (hsub hz).2)).symm
  have hC_meas : volume C = μ K := isOpenEmbedding_emb.measurableEmbedding.map_apply (μ := μ) C
  have hμK_lt : μ K < ENNReal.ofReal t := by
    rw [← hC_meas]
    have hne : volume C ≠ ⊤ := measure_ne_top_of_subset hsub volume_cube_ne_top
    rwa [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_lt_ofReal_iff ht_pos]
  obtain ⟨W, hKW, hWopen, hμW_lt⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal t) hμK_lt
  have hcov : ∀ p ∈ K, ∃ (a b : ℝ) (M : ℕ) (r : ZMod M),
      a < p.1 ∧ p.1 < b ∧ M ≠ 0 ∧ p.2 ∈ cyl M r ∧ Set.Icc a b ×ˢ cyl M r ⊆ W := by
    rintro ⟨t₀, w₀⟩ hp
    obtain ⟨U, V, hU, hV, htU, hwV, hUV⟩ := isOpen_prod_iff.1 hWopen t₀ w₀ (hKW hp)
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hU t₀ htU
    have hIcc : Set.Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ U := fun s hs => hB <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    rw [isOpen_pi_iff] at hV
    obtain ⟨S, u, hu, hwS⟩ := hV w₀ hwV
    have hpow (p : Place) (hpS : p ∈ S) : ∃ k : ℕ, 0 < k ∧ ∀ w : ℤ_[p.1],
        PadicInt.toZModPow k w = PadicInt.toZModPow k (w₀ p) → w ∈ u p := by
      obtain ⟨ε, hε, hBu⟩ := Metric.isOpen_iff.1 (hu p hpS).1 (w₀ p) (hu p hpS).2
      obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_pnorm' p))
      refine ⟨k₀ + 1, Nat.succ_pos k₀, fun w hw => hBu ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - w₀ p ∈ RingHom.ker (PadicInt.toZModPow (k₀ + 1)) := by
        rw [RingHom.mem_ker, map_sub, hw, sub_self]
      rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hsub
      have hpow_le : (pnorm p : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) ≤ (pnorm p : ℝ)⁻¹ ^ k₀ := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        exact zpow_le_zpow_right₀ (one_lt_pnorm' p).le (by omega)
      exact (hsub.trans hpow_le).trans_lt hk₀
    choose k hk_pos hk using hpow
    let M : ℕ := ∏ p ∈ S.attach, p.1.1 ^ k p.1 p.2
    have hM : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.1.2.ne_zero
    have hfac (q : Place) : M.factorization q.1 = if hqS : q ∈ S then k q hqS else 0 := by
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ q.1.2.ne_zero), Finsupp.finset_sum_apply]
      by_cases hqS : q ∈ S
      · rw [dif_pos hqS, Finset.sum_eq_single ⟨q, hqS⟩]
        · rw [Nat.Prime.factorization_pow q.2, Finsupp.single_eq_same]
        · intro r _ hne
          rw [Nat.Prime.factorization_pow r.1.2, Finsupp.single_eq_of_ne]
          exact fun e => hne (Subtype.ext (Subtype.ext e.symm))
        · intro h; exact absurd (Finset.mem_attach _ _) h
      · rw [dif_neg hqS]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Nat.Prime.factorization_pow r.1.2, Finsupp.single_eq_of_ne]
        exact fun e => hqS (Subtype.ext e.symm ▸ r.2)
    obtain ⟨m, -, hm⟩ := exists_nat_approx S (fun p => if hpS : p ∈ S then k p hpS else 0) w₀
    have hw0_mem : w₀ ∈ cyl M (m : ZMod M) := by
      intro p hpM
      have hpS : p ∈ S := by
        by_contra hnot
        have hcop : p.1.Coprime M := Nat.Coprime.prod_right fun r _ =>
          ((Nat.coprime_primes p.2 r.1.2).2 (fun e => hnot (Subtype.ext e ▸ r.2))).pow_right _
        exact p.2.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpM)
      have hdvd : p.1 ^ M.factorization p.1 ∣ M := Nat.ordProj_dvd M p.1
      rw [ZMod.cast_natCast hdvd, ← map_natCast (PadicInt.toZModPow _)]
      symm; rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
      simpa [hfac p, hpS, PadicInt.coe_sub] using hm p hpS
    refine ⟨t₀ - δ / 2, t₀ + δ / 2, M, (m : ZMod M), by linarith, by linarith, hM, hw0_mem, ?_⟩
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    refine hUV ⟨hIcc hs, hwS fun p hpS => hk p hpS (w p) ?_⟩
    have hpM : p.1 ∣ M :=
      (dvd_pow_self _ (hk_pos p hpS).ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨p, hpS⟩))
    have heq := (hw p hpM).trans (hw0_mem p hpM).symm
    have hfe : M.factorization p.1 = k p hpS := by rw [hfac p, dif_pos (Finset.mem_coe.1 hpS)]
    exact hfe ▸ heq
  choose a b M r ha hb hM hr hsubW using fun p : K => hcov p.1 p.2
  obtain ⟨F, hFcov⟩ := hK_comp.elim_finite_subcover (fun p : K => Set.Ioo (a p) (b p) ×ˢ cyl (M p) (r p))
    (fun p => isOpen_Ioo.prod (isOpen_cyl (hM p) (r p)))
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, ⟨ha ⟨x, hx⟩, hb ⟨x, hx⟩⟩, hr ⟨x, hx⟩⟩)
  let M₀ : ℕ := ∏ i ∈ F, M i
  have hM₀ : M₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hM i
  haveI : NeZero M₀ := ⟨hM₀⟩
  let E : Finset ℝ := F.biUnion fun i => {a i, b i}
  let xs : List ℝ := E.sort (· ≤ ·)
  have hxs_nodup : xs.Nodup := Finset.sort_nodup _ _
  have hxs_sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort E (· ≤ ·)
  have hxs_lt : ∀ {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j] := by
    intro i j hi hj hij
    have hle : xs[i] ≤ xs[j] := List.pairwise_iff_getElem.1 hxs_sorted i j hi hj hij
    have hne : xs[i] ≠ xs[j] := fun e => hij.ne ((List.Nodup.getElem_inj_iff hxs_nodup).1 e)
    exact lt_of_le_of_ne hle hne
  have hxs_le : ∀ {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hxs_lt hi hj hlt).le
  have hK_ne : K.Nonempty := by
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hCempty
    obtain ⟨w, rfl⟩ := range_emb.ge (hsub hz).2
    exact ⟨w, hz⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hw⟩ := hK_ne
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 (hFcov hw)
    exact ⟨i, hi⟩
  have hxs_len : 2 ≤ xs.length := by
    obtain ⟨i, hi⟩ := hF_ne
    have haE : a i ∈ E := Finset.mem_biUnion.2 ⟨i, hi, by simp⟩
    have hbE : b i ∈ E := Finset.mem_biUnion.2 ⟨i, hi, by simp⟩
    have hne : a i ≠ b i := ((ha i).trans (hb i)).ne
    have hcard : 2 ≤ E.card := Finset.one_lt_card.2 ⟨a i, haE, b i, hbE, hne⟩
    simpa [xs] using hcard
  let n : ℕ := xs.length - 1
  have hn_lt (l : Fin n) : l.1 + 1 < xs.length := by omega
  let J : Finset (Fin n × ZMod M₀) := Finset.univ.filter fun j =>
    ∃ i ∈ F, a i ≤ xs[j.1.1]'(by omega) ∧ xs[j.1.1 + 1]'(hn_lt j.1) ≤ b i ∧
      (cyl M₀ j.2 ∩ cyl (M i) (r i)).Nonempty
  have hJ_subW (j : Fin n × ZMod M₀) (hj : j ∈ J) :
      Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2 ⊆ W := by
    obtain ⟨i, hiF, hai, hbi, hne⟩ := (Finset.mem_filter.1 hj).2
    have hcyl := cyl_subset_of_dvd_of_nonempty hM₀ (Finset.dvd_prod_of_mem _ hiF) hne
    exact (Set.prod_mono (Set.Icc_subset_Icc hai hbi) hcyl).trans (hsubW i)
  have hJ_cov : K ⊆ ⋃ j ∈ J, Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2 := by
    rintro ⟨t₀, w₀⟩ htw
    obtain ⟨i, hiF, ⟨ht_lo, ht_hi⟩, hw_i⟩ := Set.mem_iUnion₂.1 (hFcov htw)
    obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.1 (cyl_partition hM₀ ▸ Set.mem_univ w₀)
    have haE : a i ∈ E := Finset.mem_biUnion.2 ⟨i, hiF, by simp⟩
    have hbE : b i ∈ E := Finset.mem_biUnion.2 ⟨i, hiF, by simp⟩
    obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 haE)
    obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hbE)
    change ia < xs.length at hia
    change ib < xs.length at hib
    let L : Finset (Fin xs.length) := Finset.univ.filter fun l => xs[l.1] ≤ t₀
    have hL_ne : L.Nonempty := ⟨⟨ia, hia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ha_eq]; exact ht_lo.le⟩⟩
    let l₀ : Fin xs.length := L.max' hL_ne
    have hl₀_le : xs[l₀.1] ≤ t₀ := (Finset.mem_filter.1 (L.max'_mem hL_ne)).2
    have hl₀_lt_ib : l₀.1 < ib := by
      by_contra hge
      have := hxs_le hib l₀.2 (le_of_not_gt hge)
      rw [hb_eq] at this; linarith
    have hl₀_lt_n : l₀.1 < n := by omega
    have hsucc_gt : t₀ < xs[l₀.1 + 1]'(by omega) := by
      by_contra hle
      have hmem : (⟨l₀.1 + 1, by omega⟩ : Fin xs.length) ∈ L :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt hle⟩
      have hmax := Finset.le_max' L _ hmem
      exact Nat.not_succ_le_self l₀.1 hmax
    have hai : a i ≤ xs[l₀.1] := by
      have hmem : (⟨ia, hia⟩ : Fin xs.length) ∈ L :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ha_eq]; exact ht_lo.le⟩
      have hle := Finset.le_max' L _ hmem
      rw [← ha_eq]; exact hxs_le hia l₀.2 hle
    have hbi : xs[l₀.1 + 1]'(by omega) ≤ b i := by
      rw [← hb_eq]; exact hxs_le (by omega) hib (Nat.succ_le_of_lt hl₀_lt_ib)
    refine Set.mem_iUnion₂.2 ⟨(⟨l₀.1, hl₀_lt_n⟩, r₀),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hiF, hai, hbi, ⟨w₀, hr₀, hw_i⟩⟩,
      ⟨hl₀_le, hsucc_gt.le⟩, hr₀⟩
  have hJ_disj : Set.Pairwise (J : Set (Fin n × ZMod M₀))
      (Disjoint on fun j => Set.Ioo (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2) := by
    rintro ⟨l₁, r₁⟩ _ ⟨l₂, r₂⟩ _ hne
    by_cases hr : r₁ = r₂
    · subst hr
      have hl : l₁ ≠ l₂ := fun e => hne (by subst e; rfl)
      have hIoo : Disjoint (Set.Ioo (xs[l₁.1]'(by omega)) (xs[l₁.1 + 1]'(hn_lt l₁)))
          (Set.Ioo (xs[l₂.1]'(by omega)) (xs[l₂.1 + 1]'(hn_lt l₂))) := Set.disjoint_left.2 fun s h1 h2 => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with hlt | hlt
        · have := hxs_le (hn_lt l₁) (by omega) (Nat.succ_le_of_lt hlt)
          linarith [h1.2, h2.1]
        · have := hxs_le (hn_lt l₂) (by omega) (Nat.succ_le_of_lt hlt)
          linarith [h2.2, h1.1]
      exact hIoo.set_prod_left _ _
    · exact (cyl_pairwise_disjoint hM₀ hr).set_prod_right _ _
  have hsum_lt : ∑ j ∈ J, ((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ) < t := by
    have hsubU : (⋃ j ∈ J, Set.Ioo (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2) ⊆ W :=
      Set.iUnion₂_subset fun j hj => (Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl).trans (hJ_subW j hj)
    have hmeas_tile (j : Fin n × ZMod M₀) :
        μ (Set.Ioo (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2) =
          ENNReal.ofReal (((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ)) := by
      rw [Measure.prod_prod, Real.volume_Ioo, haarZHat_cyl hM₀ j.2,
        div_eq_mul_inv, ENNReal.ofReal_mul (sub_nonneg.2 (hxs_lt (by omega) (hn_lt j.1) (Nat.lt_succ_self _)).le),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM₀)), ENNReal.ofReal_natCast]
    have hsum_enn : ENNReal.ofReal (∑ j ∈ J, ((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ)) < ENNReal.ofReal t := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (sub_nonneg.2 (hxs_lt (by omega) (hn_lt j.1) (Nat.lt_succ_self _)).le) (Nat.cast_nonneg _)]
      calc ∑ j ∈ J, ENNReal.ofReal (((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ))
          = ∑ j ∈ J, μ (Set.Ioo (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2) :=
            Finset.sum_congr rfl fun j _ => (hmeas_tile j).symm
        _ = μ (⋃ j ∈ J, Set.Ioo (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2) :=
            (measure_biUnion_finset hJ_disj fun j _ => measurableSet_Ioo.prod (isOpen_cyl hM₀ j.2).measurableSet).symm
        _ ≤ μ W := measure_mono hsubU
        _ < ENNReal.ofReal t := hμW_lt
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).1 hsum_enn
  let Sval := ∑ j ∈ J, ((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ)
  have hSval_pos : 0 < t - Sval := sub_pos.2 hsum_lt
  have hJ1_pos : (0 : ℝ) < (J.card : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  refine eventually_fine.2 ⟨(t - Sval) / ((J.card : ℝ) + 1), div_pos hSval_pos hJ1_pos, fun x hx z => ?_⟩
  obtain ⟨r₀, hr₀⟩ := exists_base x z
  have hC_sub : site x z ⁻¹' C ⊆ ⋃ j ∈ J, site x z ⁻¹' (emb '' (Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2)) := by
    intro q hq
    rw [hC_eq] at hq
    obtain ⟨w, hwK, hwe⟩ := hq
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.1 (hJ_cov hwK)
    exact Set.mem_iUnion₂.2 ⟨j, hj, w, hwj, hwe⟩
  have hfin_tile (j : Fin n × ZMod M₀) :
      (site x z ⁻¹' (emb '' (Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2))).Finite :=
    (finite_sites (isCompact_Icc.prod isCompact_univ |>.image continuous_emb) x z).subset
      (Set.preimage_mono (Set.image_mono (Set.prod_mono Subset.rfl (Set.subset_univ _))))
  have hnc_le : ((site x z ⁻¹' C).ncard : ℝ) ≤
      ∑ j ∈ J, ((site x z ⁻¹' (emb '' (Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2))).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hC_sub (J.finite_toSet.biUnion fun j _ => hfin_tile j)).trans
      (ncard_biUnion_finset_le J _ fun j _ => hfin_tile j)
  have hxpos := inorm_pos x
  have h1 : inorm x * ((site x z ⁻¹' C).ncard : ℝ) ≤ Sval + J.card * inorm x := by
    calc inorm x * ((site x z ⁻¹' C).ncard : ℝ)
        ≤ inorm x * ∑ j ∈ J, ((site x z ⁻¹' (emb '' (Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2))).ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hnc_le hxpos.le
      _ = ∑ j ∈ J, inorm x * ((site x z ⁻¹' (emb '' (Set.Icc (xs[j.1.1]'(by omega)) (xs[j.1.1 + 1]'(hn_lt j.1)) ×ˢ cyl M₀ j.2))).ncard : ℝ) :=
          Finset.mul_sum ..
      _ ≤ ∑ j ∈ J, (((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ) + inorm x) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle := ncard_ap_in_box_cyl hr₀ hM₀ j.2 (hxs_lt (by omega) (hn_lt j.1) (Nat.lt_succ_self _)).le
          have hm := mul_le_mul_of_nonneg_left hle hxpos.le
          rw [mul_add, mul_one, mul_div_assoc', show inorm x * _ / ((M₀ : ℝ) * inorm x) =
            ((xs[j.1.1 + 1]'(hn_lt j.1)) - xs[j.1.1]'(by omega)) / (M₀ : ℝ) by
            rw [mul_comm (M₀ : ℝ), mul_div_mul_left _ _ hxpos.ne']] at hm
          exact hm
      _ = Sval + J.card * inorm x := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2 : (J.card : ℝ) * inorm x < t - Sval := by
    have hlt : (J.card : ℝ) < (J.card : ℝ) + 1 := lt_add_one _
    calc (J.card : ℝ) * inorm x ≤ (J.card : ℝ) * ((t - Sval) / ((J.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ < ((J.card : ℝ) + 1) * ((t - Sval) / ((J.card : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hlt (div_pos hSval_pos hJ1_pos)
      _ = t - Sval := mul_div_cancel₀ _ hJ1_pos.ne'
  linarith

/-! ### Exceptions, prime bubbles, step functions, and `integral_site` -/

def exceptions (y : Adele → α) (x : Idele) (z : Adele) (x' : Idele) (z' : Adele) : Finset ℚ :=
  {a ∈ box x z ∪ box x' z' | ¬(a ∈ box x z ∧ a ∈ box x' z' ∧ y (site x z a) = y (site x' z' a))}

theorem mem_exceptions {x' : Idele} : a ∈ exceptions y x z x' z' ↔
    (a ∈ box x z ∨ a ∈ box x' z') ∧ ¬(a ∈ box x z ∧ a ∈ box x' z' ∧ y (site x z a) = y (site x' z' a)) := by
  rw [exceptions, Finset.mem_filter, Finset.mem_union]

theorem inorm_le_of_small (h : u.1 - 1 ∈ small N δ) (l : δ ≤ 1) : inorm u ≤ 2 := by
  have hu : u.1 ∈ cube 2 := by
    have := sub_mem_cube (z' := -1) (s := 1) (cube_mono l (small_subset_cube h)) ⟨by simp, neg_mem (one_mem _)⟩
    simpa [sub_neg_eq_add, one_add_one_eq_two] using this
  rw [inorm, MonoidHom.coe_mk, OneHom.coe_mk]
  have hprod : ∀ s : Finset Place, ∏ p ∈ s, ‖ev p u.1‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      exact mul_le_one₀ (hu.2 p) (Finset.prod_nonneg fun _ _ => norm_nonneg _) ih
  have hfin : ∏ᶠ p : Place, ‖ev p u.1‖ ≤ 1 := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := (eventually_cofinite.1 (eventually_unit u)).toFinset) (by simp)]
    exact hprod _
  exact (mul_le_of_le_one_right (abs_nonneg _) hfin).trans (by simpa [Real.norm_eq_abs] using hu.1)

theorem IsTest.card_exceptions (t : IsTest N y) : ∃ C > 0, ∀ δ > 0, δ ≤ 1 → ∀ᶠ x in fine, ∀ z ∈ cube 1, ∀ z' ∈ cube 1, ∀ u : Idele,
    z' - z ∈ small N δ → u.1 - 1 ∈ small N δ → u⁻¹.1 - 1 ∈ small N δ →
      ((exceptions y x z (u * x) z').card : ℝ) ≤ C * δ * (box x z).card := by
  obtain ⟨C, p, h⟩ := t.volume_edge
  have vol := volume_cube_pos one_pos
  refine ⟨3 * (7 * C) / (volume.real (cube 1) / 2), by positivity, fun δ q l => ?_⟩
  have c : IsCompact (closure (edge N y (δ * 2 + δ))) := (isCompact_cube (r := 1)).closure_of_subset fun _ m => m.1
  have csub : closure (edge N y (δ * 2 + δ)) ⊆ cube 1 :=
    isCompact_cube.isClosed.closure_subset_iff.2 fun _ m => m.1
  obtain ⟨ε, e, few⟩ := eventually_fine.1 (sites_lt (t := 7 * C * δ) c csub <|
    ((measureReal_mono (closure_edge t.ne_zero (by positivity)) (volume_sep_ne_top _)).trans (h _ (by positivity))).trans_lt (by linarith [mul_pos p q]))
  filter_upwards [card_box_bounds, tendsto_inorm.eventually_le_const e,
    (tendsto_inorm.const_mul (2 : ℝ)).eventually_le_const (show (2 : ℝ) * 0 < ε by simpa)] with x big l₁ l₂ z m z' m' u near a b
  have f₁ := (few x l₁ z).le
  have f₂ := (few (u * x) (by have := inorm_pos x; grw [map_mul, inorm_le_of_small a l, l₂]) z').le
  have sub : (exceptions y x z (u * x) z' : Set ℚ) ⊆
      site x z ⁻¹' closure (edge N y (δ * 2 + δ)) ∪ site (u * x) z' ⁻¹' closure (edge N y (δ * 2 + δ)) := fun s k => by
    obtain ⟨k | k, n⟩ := mem_exceptions.1 k
    · exact .inl (subset_closure ⟨mem_box.1 k, _, site_sub_site m k a near, fun e => n ⟨k, mem_box.2 e.1, e.2.symm⟩⟩)
    · exact .inr (subset_closure ⟨mem_box.1 k, site x z s,
        by simpa using site_sub_site m' k b (neg_sub z' z ▸ neg_mem_small.2 near), fun e => n ⟨mem_box.2 e.1, k, e.2⟩⟩)
  have le := (ncard_le_ncard sub ((finite_sites c _ _).union (finite_sites c _ _))).trans (ncard_union_le ..)
  rw [ncard_coe_finset] at le
  replace f₂ := mul_le_mul (inorm_le_of_small b l) f₂ (mul_nonneg (inorm_pos _).le (Nat.cast_nonneg _)) (by positivity)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel_left] at f₂
  have pos := inorm_pos x
  refine le_of_mul_le_mul_left ?_ pos
  grw [mul_left_comm, ← (big z).1, le, Nat.cast_add, mul_add, f₁, f₂]
  field_simp; ring_nf; rfl

theorem integral_at_iff {p : Place} :
    ‖ev p (x.1 * algebraMap ℚ Adele a)‖ ≤ 1 ↔ Rat.padicValuation p.1 a ≤ WithZero.exp (ord p x) := by
  rw [map_mul, norm_mul, norm_ev, zpow_neg, inv_mul_le_one₀ (zpow_pos (pnorm_pos p) _), ev_algebraMap,
    Padic.norm_le_pow_iff_norm_lt_pow_add_one, Padic.norm_lt_zpow_iff_mulValuation_lt_exp]
  have hval : Padic.mulValuation (a : ℚ_[p.1]) = Rat.padicValuation p.1 a := by
    rw [← Padic.comap_mulValuation_eq_padicValuation]; rfl
  rw [hval]
  rcases eq_or_ne (Rat.padicValuation p.1 a) 0 with h0 | hne
  · rw [h0]; simp
  · obtain ⟨v, hv⟩ := WithZero.ne_zero_iff_exists.1 hne
    simp only [← hv, WithZero.exp, WithZero.coe_lt_coe, WithZero.coe_le_coe]
    exact Int.lt_add_one_iff

private theorem arch_site {p : Place} : arch (site (x * primeIdele p ^ j) z a) = arch (site x z a) := by simp [site]
private theorem ev_site {p q : Place} (h : q ≠ p) :
    ev q (site (x * primeIdele p ^ j) z a) = ev q (site x z a) := by simp [site, ev_primeIdele_ne h]

theorem mem_box_prime (p : Place) (j : ℕ) (m : z ∈ cube 1) :
    a ∈ box x z ↔ a ∈ box (x * primeIdele p ^ j) z ∧ Rat.padicValuation p.1 a ≤ WithZero.exp (ord p x) := by
  have key (x : Idele) : ‖ev p (site x z a)‖ ≤ 1 ↔ ‖ev p (x.1 * algebraMap ℚ Adele a)‖ ≤ 1 := by
    rw [site, map_add]
    exact ⟨fun h => by
      have h1 := IsUltrametricDist.norm_add_le_max (ev p z + ev p (x.1 * algebraMap ℚ Adele a)) (-ev p z)
      rw [show ev p z + ev p (x.1 * algebraMap ℚ Adele a) + -ev p z = ev p (x.1 * algebraMap ℚ Adele a) by abel, norm_neg] at h1
      exact h1.trans (max_le h (m.2 p)),
      fun h => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (m.2 p) h)⟩
  rw [← integral_at_iff, mem_box, mem_box]
  refine ⟨fun h => ⟨⟨by rw [arch_site]; exact h.1, fun q => ?_⟩, (key x).1 (h.2 p)⟩,
    fun h => ⟨by rw [← arch_site]; exact h.1.1, fun q => ?_⟩⟩ <;>
    rcases eq_or_ne q p with rfl | n
  · rw [key, Units.val_mul, mul_right_comm, map_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((key x).1 (h.2 _))
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' _).le)
  · rw [ev_site n]; exact h.2 q
  · exact (key x).2 h.2
  · rw [← ev_site n]; exact h.1.2 q

theorem IsTest.site_prime {p : Place} (t : IsTest N y) (n : ‖(N : ℚ_[p.1])‖ = 1) (m : z ∈ cube 1) (h : a ∈ box x z) :
    y (site (x * primeIdele p ^ j) z a) = y (site x z a) := by
  have k := mem_box.1 ((mem_box_prime p j m).1 h).1
  refine t.level _ (mem_box.1 h) _ k ⟨by simp [arch_site], fun q => ?_⟩
  rcases eq_or_ne q p with rfl | ne
  · rw [n]; exact sub_mem k.2 (mem_box.1 h).2 _
  · simp [ev_site ne]

theorem mem_bubble {p : Place} (h : a ∈ box (x * primeIdele p ^ j) z) :
    b ∈ box x (site (x * primeIdele p ^ j) z a) ↔
      a + b ∈ box (x * primeIdele p ^ j) z ∧ Rat.padicValuation p.1 b ≤ WithZero.exp (ord p x) := by
  rw [mem_box_prime p j (mem_box.1 h), mem_box_site]

theorem bubble_eq {p : Place} (h : a ∈ box (x * primeIdele p ^ j) z) :
    {b ∈ box (x * primeIdele p ^ j) z | Rat.padicValuation p.1 (b - a) ≤ WithZero.exp (ord p x)} =
      (box x (site (x * primeIdele p ^ j) z a)).map (Equiv.addLeft a).toEmbedding := by
  ext b
  rw [Finset.mem_map_equiv, mem_bubble h]; simp [neg_add_eq_sub]

theorem IsTest.site_bubble {p : Place} (t : IsTest N y) (n : ‖(N : ℚ_[p.1])‖ = 1)
    (h : a ∈ box (x * primeIdele p ^ j) z) (k : b ∈ box x (site (x * primeIdele p ^ j) z a)) :
    y (site (x * primeIdele p ^ j) z (a + b)) = y (site x (site (x * primeIdele p ^ j) z a) b) := by
  rw [← site_site, t.site_prime n (mem_box.1 h) k]

variable (x) in
def differences : Finset ℚ := (finite_sites (isCompact_cube (r := 2)) x 0).toFinset

theorem mem_differences : a ∈ differences x ↔ x.1 * algebraMap ℚ Adele a ∈ cube 2 := by simp [differences, site]

theorem box_subset (m : z ∈ cube 1) : box x z ⊆ differences x :=
  fun _ h => mem_differences.2 (by simpa using sub_mem_of_box h (zero_mem_box.2 m))

theorem IsTest.isStep_of_box (t : IsTest N y) (x : Idele) {F : Adele → β} (h : ∀ z ∈ cube 1, ∀ z' ∈ cube 1,
    box x z' = box x z → (∀ a ∈ box x z, y (site x z' a) = y (site x z a)) → F z' = F z) : IsStep F := by
  let Y (z) : Option α := if z ∈ cube 1 then y z else none
  have m : ∀ o, MeasurableSet {z | Y z = o}
    | none => by simpa [Y] using (measurableSet_cube (r := 1)).mem.not
    | some s => by simpa [Y] using t.measurableSet_eq s
  have step (a : differences x) : IsStep fun z => Y (site x z a) :=
    ⟨((t.finite.image some).insert none).subset (image_subset_iff.2 fun z _ => by
      simp only [Y, mem_preimage]; split_ifs with k
      exacts [.inr ⟨_, ⟨_, k, rfl⟩, rfl⟩, .inl rfl]), fun z _ => measurableSet_cube.inter ((continuous_site x a).measurable (m _))⟩
  refine (IsStep.pi step).of_dependsOn fun z p z' q e => ?_
  have key {z z' a} (p : z ∈ cube 1) (e : (fun a : differences x => Y (site x z' a)) = fun a : differences x => Y (site x z a)) (k : a ∈ box x z) :
      a ∈ box x z' ∧ y (site x z' a) = y (site x z a) := by simpa [Y, mem_box, mem_box.1 k] using congrFun e ⟨a, box_subset p k⟩
  exact h z p z' q (Finset.ext fun a => ⟨fun k => (key q e.symm k).1, fun k => (key p e k).1⟩) fun a k => (key p e k).2

theorem isStep_box (x : Idele) : IsStep (box x) := (IsTest.const one_ne_zero ()).isStep_of_box x fun _ _ _ _ e _ => e

theorem integral_site (x : Idele) {f : Adele → ℝ} (i : Integrable f law) :
    Integrable (fun z => (∑ a ∈ box x z, f (site x z a)) / (box x z).card) law ∧
      ∫ z, (∑ a ∈ box x z, f (site x z a)) / (box x z).card ∂law = ∫ z, f z ∂law := by
  let F (a : ℚ) := (cube 1).indicator fun z => (if -a ∈ box x z then ((box x z).card : ℝ)⁻¹ else 0) * f z
  have int (a) : Integrable (F a) := (integrable_indicator_iff measurableSet_cube).2
    (((isStep_box x).comp fun X => if -a ∈ X then (X.card : ℝ)⁻¹ else 0).integrableOn_mul (integrable_law_iff.1 i))
  have int' (a) (ha : a ∈ differences x) : Integrable fun z => F a (site x z a) :=
    memLp_one_iff_integrable.1 <| (memLp_one_iff_integrable.2 (int a)).comp_measurePreserving
      (measurePreserving_add_right_of_integral (mem_differences.1 ha).2)
  have left : (cube 1).indicator (fun z => (∑ a ∈ box x z, f (site x z a)) / (box x z).card) = fun z => ∑ a ∈ differences x, F a (site x z a) := by
    ext z
    simp only [F, indicator_apply, ← mem_box, mem_box_site, add_neg_cancel, zero_mem_box, card_box_site]
    split_ifs with m
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (box_subset m), ← Finset.mul_sum, div_eq_inv_mul]
    · simp
  have right : (cube 1).indicator f = fun z => ∑ a ∈ differences x, F a z := by
    ext z
    rw [Finset.sum_equiv (.neg ℚ) (t := differences x) (g := fun a => F (-a) z) (by simp [mem_differences, cube]) (by simp)]
    by_cases m : z ∈ cube 1
    · simp [F, m, Finset.inter_eq_right.2 (box_subset m), Finset.ne_empty_of_mem (zero_mem_box.2 m)]
    · simp [F, m]
  constructor
  · rw [integrable_law_iff, ← integrable_indicator_iff measurableSet_cube, left]; exact integrable_finsetSum _ fun a ha => int' a ha
  simp only [law, ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator measurableSet_cube]
  rw [left, right, integral_finsetSum _ fun a ha => int' a ha, integral_finsetSum _ fun a _ => int a]
  congr 1; exact Finset.sum_congr rfl fun a ha => integral_add_right_of_integral (mem_differences.1 ha).2 (F a)

end GaussianFoundations.Ideles
