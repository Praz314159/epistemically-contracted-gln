import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations
open Lin.Sub MeasureTheory Finset
variable {L : Lin} [World L] {σ : Type*} {s : Finset σ} {Y Y' B : σ → L.Sub Unit} {a : σ → ℝ} {t : ℝ}

theorem pairwise_induction {r : σ → σ → Prop} {p : Finset σ → Prop} (i : Set.Pairwise s r) (empty : p ∅)
    (cons : ∀ k u (n : k ∉ u), k ∈ s → (∀ j ∈ u, j ∈ s) → (∀ j ∈ u, r j k) → p u → p (cons k u n)) : p s := by
  classical
  exact Finset.induction_on' s empty fun k u m l n h => by simpa using cons k u n m l (fun j hj => i (l hj) m (by grind)) h

theorem Indep.of_prod {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ} (i : Indep (X.prod Y) Z) :
    Indep X Z ∧ Indep Y Z :=
  ⟨.of_apart (by simpa using (Apart Z).map (f := .fst) i), .of_apart (by simpa using (Apart Z).map (f := .snd) i)⟩

theorem adds_cons {k : σ} (n : k ∉ s) (hk : IsSubbundlePair (Y' k) (Y k)) (h : ∀ j ∈ s, IsSubbundlePair (Y' j) (Y j))
    (i : ∀ j ∈ s, Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k))) :
    Adds (Y' k) (Y k) (s.inf Y ⊓ s.sup Y') (s.inf Y) ((cons k s n).inf Y ⊓ (cons k s n).sup Y') ((cons k s n).inf Y) := by
  obtain ⟨i1, i2⟩ := (Indep.finsetInf fun j m => (i j m).of_prod.2).symm.of_prod
  obtain ⟨i3, i4⟩ := (Indep.finsetSup fun j m => (i j m).of_prod.1).symm.of_prod
  have b := (HarderNarasimhanLattice.Pair.finsetInf h).2
  have p := adds_inf hk ⟨Bdl.inf b (HarderNarasimhanLattice.Pair.finsetSup h).1, b, inf_le_left⟩ <| by
    generalize s.inf Y = A, s.sup Y' = A' at i1 i2 i3 i4 ⊢; indep
  have e := layer_pow_inf i2.symm i1.symm i4.symm i3.symm hk.3
  simp only [pow_unit] at e
  rw [inf_cons, sup_cons]
  convert p using 1
  have l := hk.3
  have m1 := sup_inf_assoc_of_le (s.sup Y') l
  have m2 := sup_inf_assoc_of_le (Y' k) (show s.inf Y ⊓ s.sup Y' ⊓ Y k ≤ s.inf Y by order)
  order

section
variable (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (i : Set.Pairwise s fun j k => Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k)))
include h i

theorem SlopesLe.product (H : ∀ k ∈ s, SlopesLe 0 (Y' k) (Y k) (a k)) : SlopesLe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k) :=
  pairwise_induction (p := fun s => SlopesLe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k)) i (by simpa using slopesLe_bot _)
    fun k u n m l i ih => by rw [sum_cons]; exact (adds_cons n (h k m) (fun j m => h j (l j m)) i).le (H k m) ih

theorem SlopesGe.product (H : ∀ k ∈ s, SlopesGe 0 (Y' k) (Y k) (a k)) : SlopesGe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k) :=
  pairwise_induction (p := fun s => SlopesGe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k)) i (slopesGe_top _)
    fun k u n m l i ih => by rw [sum_cons]; exact (adds_cons n (h k m) (fun j m => h j (l j m)) i).ge (H k m) ih

end

theorem slopes_product [Fintype σ] (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (i : Pairwise fun j k => Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k))) :
    slopes (univ.inf Y ⊓ univ.sup Y') (univ.inf Y) = (Measure.pi fun k => slopes (Y' k) (Y k)).map fun x => ∑ k, x k := by
  classical
  have hfin : slopes (univ.inf Y ⊓ univ.sup Y') (univ.inf Y) =
      (Measure.pi fun k : (univ : Finset σ) => slopes (Y' k) (Y k)).map fun x => ∑ k : (univ : Finset σ), x k := by
    refine pairwise_induction (p := fun s => slopes (s.inf Y ⊓ s.sup Y') (s.inf Y) =
        (Measure.pi fun k : s => slopes (Y' k) (Y k)).map fun x => ∑ k : s, x k) (i.set_pairwise _) ?_ fun k u n _ _ hi ih => ?_
    · have q := isSubbundlePair_bot (Bdl.top (L := L) (ι := Unit))
      have hae : ∀ᵐ y ∂slopes (⊥ : L.Sub Unit) ⊤, y = 0 := by
        filter_upwards [(slopesLe_iff_ae q).1 (slopesLe_bot _), (slopesGe_iff_ae q).1 (slopesGe_top _)] with y h1 h2
        exact h1.antisymm h2
      have huniv : slopes (⊥ : L.Sub Unit) ⊤ Set.univ = 1 := by
        have hu := slopes_univ q
        simp only [Measure.real, rk_top, rk_bot, sub_zero, Nat.card_unique, Nat.cast_one] at hu
        rw [← ENNReal.ofReal_one, ← hu, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hdirac : slopes (⊥ : L.Sub Unit) ⊤ = Measure.dirac 0 := by
        ext A hA
        rw [Measure.dirac_apply' _ hA]
        by_cases h0 : (0 : ℝ) ∈ A
        · rw [Set.indicator_of_mem h0, Pi.one_apply, ← huniv]
          exact measure_congr (hae.mono fun y hy => by simp [hy, h0])
        · rw [Set.indicator_of_notMem h0]
          exact measure_mono_null (fun y hy => by rintro rfl; exact h0 hy) hae
      rw [inf_empty, sup_empty, top_inf_eq, hdirac]
      symm
      have hzero : (fun x : (∅ : Finset σ) → ℝ => ∑ j : (∅ : Finset σ), x j) = fun _ => 0 := by ext; simp
      rw [hzero, Measure.map_const, Measure.pi_univ]
      simp
    · rw [(adds_cons n (h k) (fun j _ => h j) hi).slopes_eq, ih]
      let μ (j : σ) : Measure ℝ := slopes (Y' j) (Y j)
      let k0 : cons k u n := ⟨k, mem_cons_self k u⟩
      let emb (j : u) : cons k u n := ⟨j.1, mem_cons_of_mem j.2⟩
      let emb' : u ↪ cons k u n := ⟨emb, fun ⟨a, _⟩ ⟨b, _⟩ h => by simpa [emb] using h⟩
      have hk0 : k0 ∉ univ.map emb' := by
        simp only [Finset.mem_map, mem_univ, true_and, Subtype.exists, not_exists, k0, emb', emb, Function.Embedding.coeFn_mk]
        intro j hj hjk
        exact n ((Subtype.mk.inj hjk) ▸ hj)
      have huniv_fin : (univ : Finset (cons k u n)) = cons k0 (univ.map emb') hk0 := by
        ext ⟨j, hj⟩
        simp only [mem_univ, mem_cons, Finset.mem_map, true_iff, k0, emb', emb, Function.Embedding.coeFn_mk, Subtype.mk.injEq, Subtype.exists]
        rcases mem_cons.1 hj with rfl | hju
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hju, trivial, rfl⟩
      let e : (cons k u n → ℝ) ≃ᵐ ℝ × (u → ℝ) :=
        { toFun := fun x => (x k0, fun j => x (emb j))
          invFun := fun p j => if hj : j.1 = k then p.1 else p.2 ⟨j.1, (mem_cons.1 j.2).resolve_left hj⟩
          left_inv := fun x => by
            funext ⟨j, hj⟩
            by_cases hjk : j = k
            · subst hjk; simp [k0]
            · simp [hjk, emb]
          right_inv := fun ⟨a, f⟩ => by
            refine Prod.ext (by simp [k0]) (funext fun ⟨j, hj⟩ => ?_)
            have hjk : j ≠ k := fun h => n (h ▸ hj)
            simp [emb, hjk]
          measurable_toFun := (measurable_pi_apply k0).prodMk (measurable_pi_lambda fun j => measurable_pi_apply (emb j))
          measurable_invFun := by
            change Measurable fun (p : ℝ × (u → ℝ)) (j : cons k u n) =>
              if hj : j.1 = k then p.1 else p.2 ⟨j.1, (mem_cons.1 j.2).resolve_left hj⟩
            refine measurable_pi_lambda fun ⟨j, hj⟩ => ?_
            by_cases hjk : j = k
            · simp only [hjk, ↓reduceDIte]; exact measurable_fst
            · simp only [hjk, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd }
      have he : ((μ k).prod (Measure.pi fun j : u => μ j)).map e.symm = Measure.pi fun j : cons k u n => μ j := by
        refine (Measure.pi_eq fun t _ => ?_).symm
        rw [e.symm.map_apply]
        have hpre : e.symm ⁻¹' Set.univ.pi t = t k0 ×ˢ Set.univ.pi fun j : u => t (emb j) := by
          ext ⟨a, f⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, Subtype.forall, mem_cons]
          constructor
          · intro ht
            refine ⟨by simpa [e, k0] using ht k (.inl rfl), fun j hj => ?_⟩
            have hjk : j ≠ k := fun h => n (h ▸ hj)
            simpa [e, emb, hjk] using ht j (.inr hj)
          · rintro ⟨hk, hf⟩ j (rfl | hj)
            · simpa [e, k0] using hk
            · have hjk : j ≠ k := fun h => n (h ▸ hj)
              simpa [e, emb, hjk] using hf j hj
        rw [hpre, Measure.prod_prod, Measure.pi_pi, huniv_fin, prod_cons, Finset.prod_map]
        rfl
      have hconv : μ k ∗ ((Measure.pi fun j : u => μ j).map fun x => ∑ j : u, x j) =
          ((μ k).prod (Measure.pi fun j : u => μ j)).map fun p => p.1 + ∑ j : u, p.2 j := by
        rw [Measure.conv, ← Measure.map_id (μ := μ k),
          Measure.map_prod_map (μ k) (Measure.pi fun j : u => μ j) measurable_id (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
        rfl
      rw [hconv, ← he, Measure.map_map (by fun_prop) e.symm.measurable]
      congr 1; ext ⟨a, f⟩
      simp only [Function.comp_apply, huniv_fin, sum_cons, sum_map]
      congr 1
      · simp [e, k0]
      · refine sum_congr rfl fun j _ => ?_
        have hjk : j.1 ≠ k := fun h => n (h ▸ j.2)
        change f j = if h : j.1 = k then a else f j
        simp [hjk]
  rw [hfin]
  let e : (univ : Finset σ) ≃ σ := Equiv.subtypeUnivEquiv mem_univ
  have mp := MeasureTheory.measurePreserving_piCongrLeft (fun k => slopes (Y' k) (Y k)) e
  rw [← mp.map_eq, Measure.map_map (by fun_prop) mp.measurable]
  congr 1; ext x
  simp only [Function.comp_apply]
  refine Fintype.sum_equiv e (fun j : (univ : Finset σ) => x j)
    (fun k : σ => MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x k) fun j => ?_
  simp [MeasurableEquiv.piCongrLeft]

theorem Indep.prod_bot {R Q : L.Sub Unit} (i : Indep R Q) : Indep ((⊥ : L.Sub Unit).prod R) ((⊥ : L.Sub Unit).prod Q) := by indep
theorem Indep.prod_top {R Q : L.Sub Unit} (i : Indep R Q) : Indep (R.prod (⊤ : L.Sub Unit)) (Q.prod (⊤ : L.Sub Unit)) := by indep

theorem slopes_finsetInf [Fintype σ] (h : ∀ k, Bdl (B k)) (i : Pairwise fun j k => Indep (B j) (B k)) :
    slopes ⊥ (univ.inf B) = (Measure.pi fun k => slopes ⊥ (B k)).map fun x => ∑ k, x k := by
  simpa using slopes_product (fun k => isSubbundlePair_bot (h k)) fun _ _ n => (i n).prod_bot

theorem slopes_finsetSup [Fintype σ] (h : ∀ k, Bdl (B k)) (i : Pairwise fun j k => Indep (B j) (B k)) :
    slopes (univ.sup B) ⊤ = (Measure.pi fun k => slopes (B k) ⊤).map fun x => ∑ k, x k := by
  simpa using slopes_product (fun k => isSubbundlePair_top (h k)) fun _ _ n => (i n).prod_top

variable (h : ∀ k ∈ s, Bdl (B k)) (i : Set.Pairwise s fun j k => Indep (B j) (B k))
include h i

theorem SlopesLe.product_quot (H : ∀ k ∈ s, SlopesLe 0 (B k) ⊤ (a k)) : SlopesLe 0 (s.sup B) ⊤ (∑ k ∈ s, a k) := by
  simpa using SlopesLe.product (fun k m => isSubbundlePair_top (h k m)) (i.imp fun _ _ => .prod_top) H
theorem SlopesGe.product_quot (H : ∀ k ∈ s, SlopesGe 0 (B k) ⊤ (a k)) : SlopesGe 0 (s.sup B) ⊤ (∑ k ∈ s, a k) := by
  simpa using SlopesGe.product (fun k m => isSubbundlePair_top (h k m)) (i.imp fun _ _ => .prod_top) H
theorem SlopesLe.product_sub (H : ∀ k ∈ s, SlopesLe 0 ⊥ (B k) (a k)) : SlopesLe 0 ⊥ (s.inf B) (∑ k ∈ s, a k) := by
  simpa using SlopesLe.product (fun k m => isSubbundlePair_bot (h k m)) (i.imp fun _ _ => .prod_bot) H
theorem SlopesGe.product_sub (H : ∀ k ∈ s, SlopesGe 0 ⊥ (B k) (a k)) : SlopesGe 0 ⊥ (s.inf B) (∑ k ∈ s, a k) := by
  simpa using SlopesGe.product (fun k m => isSubbundlePair_bot (h k m)) (i.imp fun _ _ => .prod_bot) H

omit h i in
private theorem leibniz [DecidableEq σ] {k} (n : k ∉ s) (r e : σ → ℝ) : ∑ j ∈ cons k s n, (∏ l ∈ (cons k s n).erase j, r l) * e j =
    (∏ l ∈ s, r l) * e k + r k * ∑ j ∈ s, (∏ l ∈ s.erase j, r l) * e j := by
  rw [sum_cons, erase_cons, mul_sum]; congr! 2 with j m
  rw [erase_cons_of_ne n (by grind), prod_cons, mul_assoc]

theorem ht_finsetInf_indep [DecidableEq σ] : ht (s.inf B) = ∑ k ∈ s, (∏ j ∈ s.erase k, rk (B j)) * ht (B k) :=
  pairwise_induction (p := fun s => ht (s.inf B) = ∑ k ∈ s, (∏ j ∈ s.erase k, rk (B j)) * ht (B k)) i (by simp) fun k u n m l j ih => by
    rw [leibniz, inf_cons, (Indep.finsetInf j).symm.ht_inf (h k m) (Bdl.finsetInf fun j m => h j (l j m)), ih, rk_finsetInf_indep (i.mono l)]

theorem ht_finsetSup_indep [DecidableEq σ] : ht (s.sup B) = ∑ k ∈ s, (∏ j ∈ s.erase k, (1 - rk (B j))) * ht (B k) :=
  pairwise_induction (p := fun s => ht (s.sup B) = ∑ k ∈ s, (∏ j ∈ s.erase k, (1 - rk (B j))) * ht (B k)) i (by simp) fun k u n m l j ih => by
    rw [leibniz, sup_cons, (Indep.finsetSup j).symm.ht_sup (h k m) (Bdl.finsetSup fun j m => h j (l j m)), ih, rk_finsetSup_indep (i.mono l),
      sub_sub_cancel]

theorem ht_finsetSup_copies {r e : ℝ} (hr : ∀ k ∈ s, rk (B k) = r) (he : ∀ k ∈ s, ht (B k) = e) : ht (s.sup B) = #s * (1 - r) ^ (#s - 1) * e := by
  classical
  rw [ht_finsetSup_indep h i, mul_assoc, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k m => by rw [he k m, prod_eq_pow_card fun j m => by rw [hr j (mem_of_mem_erase m)], card_erase_of_mem m]

theorem ht_finsetInf_copies {r e : ℝ} (hr : ∀ k ∈ s, rk (B k) = r) (he : ∀ k ∈ s, ht (B k) = e) : ht (s.inf B) = #s * r ^ (#s - 1) * e := by
  classical
  rw [ht_finsetInf_indep h i, mul_assoc, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k m => by rw [he k m, prod_eq_pow_card fun j m => hr j (mem_of_mem_erase m), card_erase_of_mem m]

omit i in
theorem ht_atLeast_insert [DecidableEq σ] {k} (n : k ∉ s) (hk : Bdl (B k)) (i : ∀ j ∈ s, Indep (B j) (B k)) (r : ℕ) :
    ht (atLeast (insert k s) B (r + 1)) = (1 - rk (B k)) * ht (atLeast s B (r + 1)) + rk (B k) * ht (atLeast s B r) +
      (rk (atLeast s B r) - rk (atLeast s B (r + 1))) * ht (B k) := by
  have := (adds_pow_quot ⟨Bdl.atLeast h, Bdl.atLeast h, atLeast_antitone s B (r.le_add_right 1)⟩ hk
    ((Apart _).prod (Indep.atLeast i) (Indep.atLeast i))).ht_eq
  rw [atLeast_insert_indep n i]
  simp at this; linarith

theorem ht_atLeast_le : ∀ r, ht (atLeast s B r) ≤ ∑ k ∈ s, ht (B k) := by
  classical
  refine pairwise_induction (p := fun s => ∀ r, ht (atLeast s B r) ≤ ∑ k ∈ s, ht (B k)) i (by rintro (_ | r) <;> simp) fun k u n m l i ih r => ?_
  have := ht_nonneg (h k m)
  rw [sum_cons, cons_eq_insert]
  obtain _ | r := r
  · simpa using add_le_add this (ih 0)
  rw [ht_atLeast_insert (fun j m => h j (l j m)) n (h k m) i]
  nlinarith [ih r, ih (r + 1), rk_nonneg (B k), rk_le_one (B k), rk_le_one (atLeast u B r), rk_nonneg (atLeast u B (r + 1))]

theorem SlopesGe.atLeast (H : ∀ k ∈ s, SlopesGe 0 ⊥ (B k) t) (r : ℕ) : SlopesGe 0 ⊥ (atLeast s B r) (r * t) := by
  rw [← Finset.sup_bot (s.powersetCard r)]
  refine .finsetSup (fun u m => ?_) fun u m => isSubbundlePair_bot (Bdl.finsetInf fun k l => h k ((mem_powersetCard.1 m).1 l))
  obtain ⟨l, rfl⟩ := mem_powersetCard.1 m
  simpa using SlopesGe.product_sub (fun k m => h k (l m)) (i.mono l) fun k m => H k (l m)

end GaussianFoundations
