import GaussianModel.Foundations.Graphs.Boxes.Profile

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {A A' B : Set Z}

structure Piece (A : Set Z) : Prop where
  measurable : MeasurableSet A
  bounded : Bornology.IsBounded A

namespace Piece
theorem of_compact (h : IsCompact A) : Piece A := ⟨h.measurableSet, h.isBounded⟩
theorem empty : Piece (∅ : Set Z) := of_compact isCompact_empty
theorem ball (z : Z) (r : ℝ) : Piece (ball z r) := ⟨measurableSet_ball, isBounded_ball⟩
theorem inter (h : Piece A) (m : MeasurableSet B) : Piece (A ∩ B) := ⟨h.1.inter m, h.2.subset inter_subset_left⟩
theorem union (h : Piece A) (h' : Piece B) : Piece (A ∪ B) := ⟨h.1.union h'.1, h.2.union h'.2⟩
theorem left (h : Piece A) (u : Z) : Piece ((u * ·) ⁻¹' A) := ⟨h.1.preimage (by fun_prop), (isometry_mul_left u).antilipschitzWith.isBounded_preimage h.2⟩
theorem right (h : Piece A) (u : Z) : Piece ((· * u) ⁻¹' A) := ⟨h.1.preimage (by fun_prop), (isometry_mul_right u).antilipschitzWith.isBounded_preimage h.2⟩
theorem finite (h : Piece A) : volume A ≠ ⊤ := h.2.measure_lt_top.ne

theorem induction {K : Set Z} (k : IsCompact K) {P : Set Z → Prop} (empty : P ∅)
    (union : ∀ A B, Piece A → Piece B → Disjoint A B → P A → P B → P (A ∪ B))
    {r : ℝ} (hr : 0 < r) (small : ∀ x ∈ K, ∀ A, Piece A → A ⊆ Metric.ball x r → P A) : P K := by
  classical
  obtain ⟨s, m, c⟩ := k.elim_nhds_subcover (Metric.ball · r) fun z _ => ball_mem_nhds z hr
  suffices ∀ A, Piece A → A ⊆ ⋃ x ∈ s, Metric.ball x r → P A from this K (of_compact k) c
  clear c
  induction s using Finset.induction with
  | empty => simp +contextual [empty]
  | insert x s _ ih =>
    intro A h c
    have a := h.inter (ball x r).1
    have b := h.inter (ball x r).1.compl
    exact inter_union_compl A _ ▸ union _ _ a b (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (small x (m x (by simp)) _ a inter_subset_right)
      (ih (fun y h => m y (by simp [h])) _ b fun y h => (Finset.set_biUnion_insert x s _ ▸ c h.1).resolve_left h.2)

end Piece

structure Content (m : Set Z → ℝ) : Prop where
  nonneg {A : Set Z} : Piece A → 0 ≤ m A
  le : ∃ C, ∀ A, Piece A → m A ≤ C * volume.real A
  add {A B : Set Z} : Piece A → Piece B → Disjoint A B → m (A ∪ B) = m A + m B

namespace Content
variable {m m' : Set Z → ℝ}

theorem empty (h : Content m) : m ∅ = 0 := by simpa using h.add .empty .empty

theorem mul (h : Content m) {c : ℝ} (hc : 0 ≤ c) : Content fun A => c * m A :=
  ⟨fun a => mul_nonneg hc (h.1 a), h.2.elim fun C l => ⟨c * C, fun A a => by grw [l A a, mul_assoc]⟩, fun a b d => by rw [h.3 a b d, mul_add]⟩

theorem exists_measure (h : Content m) (a : Piece A) : ∃ μ : Measure Z, IsFiniteMeasure μ ∧ ∀ s, MeasurableSet s → μ s = .ofReal (m (A ∩ s)) := by
  obtain ⟨C, l⟩ := h.le
  refine ⟨.ofMeasurable (fun s _ => .ofReal (m (A ∩ s))) (by simp [h.empty]) fun f k d => ?_,
    ⟨by simp [Measure.ofMeasurable_apply]⟩, fun s k => Measure.ofMeasurable_apply s k⟩
  let t (n : ℕ) : Set Z := ⋃ i, f (i + n)
  have ht (n : ℕ) : MeasurableSet (t n) := .iUnion fun i => k (i + n)
  have hsplit (n : ℕ) : m (A ∩ ⋃ i, f i) = (∑ i ∈ Finset.range n, m (A ∩ f i)) + m (A ∩ t n) := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      have hu : t n = f n ∪ t (n + 1) := by
        ext x; simp only [t, mem_iUnion, mem_union]
        constructor
        · rintro ⟨_ | i, hx⟩
          · exact Or.inl (by simpa using hx)
          · exact Or.inr ⟨i, by convert hx using 2; omega⟩
        · rintro (hx | ⟨i, hx⟩)
          · exact ⟨0, by simpa using hx⟩
          · exact ⟨i + 1, by convert hx using 2; omega⟩
      have hd : Disjoint (A ∩ f n) (A ∩ t (n + 1)) :=
        (disjoint_iUnion_right.2 fun i => d (by omega : n ≠ i + (n + 1))).mono inter_subset_right inter_subset_right
      rw [ih, Finset.sum_range_succ, add_assoc, hu, inter_union_distrib_left, h.add (a.inter (k n)) (a.inter (ht (n + 1))) hd]
  have hanti : Antitone fun n => A ∩ t n := fun i j hij => inter_subset_inter_right A <|
    iUnion_subset fun r => subset_iUnion_of_subset (r + (j - i)) (by rw [add_assoc, Nat.sub_add_cancel hij])
  have hinter : (⋂ n, A ∩ t n) = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hx 0).2
    obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 hx (i + 1)).2
    exact Set.disjoint_left.1 (d (by omega : i + 0 ≠ j + (i + 1))) hi hj
  have hvol : Tendsto (fun n => volume.real (A ∩ t n)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n => volume (A ∩ t n)) atTop (𝓝 (volume (⋂ n, A ∩ t n))) :=
      tendsto_measure_iInter_atTop (fun n => (a.inter (ht n)).1.nullMeasurableSet) hanti ⟨0, (a.inter (ht 0)).finite⟩
    rw [hinter, measure_empty] at ht0
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
  have htail : Tendsto (fun n => m (A ∩ t n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => h.1 (a.inter (ht n))) (fun n => l _ (a.inter (ht n))) (by simpa using hvol.const_mul C)
  have hsum : HasSum (fun i => m (A ∩ f i)) (m (A ∩ ⋃ i, f i)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => h.1 (a.inter (k i))) _).2 <| by
      simpa [sub_zero] using ((tendsto_const_nhds (x := m (A ∩ ⋃ i, f i))).sub htail).congr fun n => by linarith [hsplit n]
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h.1 (a.inter (k i))) hsum.summable]

theorem lintegral (h : Content m) (a : Piece A) (b : Piece B) {T : Z → Z → Z} (c : Continuous (uncurry T)) (p : ∀ x, MeasurePreserving (T · x)) :
    ∫⁻ u, .ofReal (m (A ∩ T u ⁻¹' B)) = .ofReal (m A * volume.real B) := by
  obtain ⟨μ, _, e⟩ := h.exists_measure a
  have k := b.1.preimage c.measurable
  have := (Measure.prod_apply (μ := volume) (ν := μ) k).symm.trans (Measure.prod_apply_symm k)
  have v x : volume ((fun u => (u, x)) ⁻¹' (uncurry T ⁻¹' B)) = volume B := (p x).measure_preimage b.1.nullMeasurableSet
  simp only [v, lintegral_const, e _ .univ, e _ (measurable_prodMk_left k), inter_univ] at this
  rw [ENNReal.ofReal_mul (h.1 a), ofReal_measureReal b.finite, mul_comm]; exact this

theorem compare_left (h : Content m) (h' : Content m') (a : Piece A) (a' : Piece A')
    (l : ∀ x ∈ A, ∀ u, u * x ∈ A' → ∀ X, Piece X → m ((u * ·) ⁻¹' X) ≤ m' X) : m A * volume.real A' ≤ m' A' * volume.real A := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h'.1 a') measureReal_nonneg),
    ← h.lintegral a a' (T := fun u x => u * x) (by fun_prop) (measurePreserving_mul_right _),
    ← h'.lintegral a' a (T := fun u x => u⁻¹ * x) (by fun_prop) fun x => (measurePreserving_mul_right _ x).comp (Measure.measurePreserving_inv _)]
  refine lintegral_mono fun u => ?_
  obtain e | ⟨x, k, k'⟩ := (A ∩ (u * ·) ⁻¹' A').eq_empty_or_nonempty
  · simp [e, h.empty]
  · exact ENNReal.ofReal_le_ofReal (by simpa [preimage_preimage, inter_comm] using l x k u k' _ (a'.inter (a.left u⁻¹).1))

theorem compare_right (h : Content m) (h' : Content m') (a : Piece A) (a' : Piece A')
    (l : ∀ x ∈ A, ∀ u, x * u ∈ A' → ∀ X, Piece X → m ((· * u) ⁻¹' X) ≤ m' X) : m A * volume.real A' ≤ m' A' * volume.real A := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h'.1 a') measureReal_nonneg),
    ← h.lintegral a a' (T := fun u x => x * u) (by fun_prop) (measurePreserving_mul_left _),
    ← h'.lintegral a' a (T := fun u x => x * u⁻¹) (by fun_prop) fun x => (measurePreserving_mul_left _ x).comp (Measure.measurePreserving_inv _)]
  refine lintegral_mono fun u => ?_
  obtain e | ⟨x, k, k'⟩ := (A ∩ (· * u) ⁻¹' A').eq_empty_or_nonempty
  · simp [e, h.empty]
  · exact ENNReal.ofReal_le_ofReal (by simpa [preimage_preimage, inter_comm] using l x k u k' _ (a'.inter (a.right u⁻¹).1))

end Content

theorem eq_zero_of_density {D : Set Z → Set Z → ℝ}
    (left : ∀ A A' B, Piece A → Piece A' → Piece B → Disjoint A A' → D (A ∪ A') B = D A B + D A' B)
    (right : ∀ A B B', Piece A → Piece B → Piece B' → Disjoint B B' → D A (B ∪ B') = D A B + D A B')
    (small : ∀ ε > 0, ∀ p : Z × Z, ∃ r > 0, ∀ A B, Piece A → Piece B → A ⊆ ball p.1 r → B ⊆ ball p.2 r → |D A B| ≤ ε * (volume.real A * volume.real B))
    (a : IsCompact A) (b : IsCompact B) : D A B = 0 := by
  suffices ∀ ε > 0, |D A B| ≤ ε * (volume.real A * volume.real B) from
    abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall this))
  intro ε hε
  choose r hr H using small ε hε
  obtain ⟨δ, hδ, c⟩ := lebesgue_number_lemma_of_metric (a.prod b) (fun p => isOpen_ball (x := p) (ε := r p)) fun p _ => mem_iUnion.2 ⟨p, mem_ball_self (hr p)⟩
  refine Piece.induction a (P := fun A => |D A B| ≤ ε * (volume.real A * volume.real B))
    (by simpa using left _ _ _ .empty .empty (.of_compact b)) (fun A A' a a' d l l' => ?_) hδ fun x hx A a s => ?_
  · grw [left _ _ _ a a' (.of_compact b) d, measureReal_union d a'.1 a.finite a'.finite, abs_add_le]; linarith
  refine Piece.induction b (P := fun B => |D A B| ≤ ε * (volume.real A * volume.real B))
    (by simpa using right _ _ _ a .empty .empty) (fun B B' b b' d l l' => ?_) hδ fun y hy B b t => ?_
  · grw [right _ _ _ a b b' d, measureReal_union d b'.1 b.finite b'.finite, abs_add_le]; linarith
  obtain ⟨⟨x', y'⟩, k⟩ := c (x, y) ⟨hx, hy⟩
  rw [← ball_prod_same, ← ball_prod_same, prod_subset_prod_iff' (by simpa)] at k
  exact H (x', y') _ _ a b (s.trans k.1) (t.trans k.2)

end GaussianFoundations.Boxes
