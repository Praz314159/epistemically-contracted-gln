import GaussianModel.Foundations.PlanarCrossing.Division.Graph
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Finset Classical

namespace GaussianFoundations.Seed.Division

/-! ### Bit-field piece encoding and canonical division -/

lemma fld_succ (w y i : ℕ) : fld w y (i + 1) = fld w (y / 2 ^ w) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, ← pow_add, mul_add_one, add_comm]

section Pieces

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {ls : List L} {γ : ℕ}
variable {p : Par} {G : Finset ℕ} {n r : ℕ → ℕ → ℕ} {f : ℕ → ℕ}

def Labels (p : Par) (G : Finset ℕ) (n : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ v ∈ G, f v < 2 ^ (p.hb * 5)) ∧
  (∀ v ∈ G, p.vert (f v) = v) ∧
  ∀ v ∈ G, ∀ j < 3, fld p.hb (f v) j = fld p.hb (f (n v j)) 3

def pieces (p : Par) (G : Finset ℕ) (r : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Finset (Finset ℕ) :=
  (G.image (r · p.s)).image fun A => (G.filter (r · p.s = A)).image f

lemma labels_inj (h : Labels p G n f) : Set.InjOn f G := Set.LeftInvOn.injOn h.2.1

lemma labels_mem (h : Labels p G n f) {v A : ℕ} (hv : v ∈ G) :
    f v ∈ (G.filter (r · p.s = A)).image f ↔ r v p.s = A := by
  simp only [mem_image, mem_filter]
  exact ⟨fun ⟨u, hu, e⟩ => labels_inj h hu.1 hv e ▸ hu.2, fun e => ⟨v, ⟨hv, e⟩, rfl⟩⟩

lemma labels_val (h : Labels p G n f) (r : ℕ → ℕ → ℕ) (A : ℕ) :
    ((G.filter (r · p.s = A)).image f).val = (G.filter (r · p.s = A)).val.map f :=
  image_val_of_injOn ((labels_inj h).mono (filter_subset _ _))

lemma sum_pieces {M : Type} [AddCommMonoid M] (h : Labels p G n f) (r : ℕ → ℕ → ℕ) (F : Finset ℕ → M) :
    ∑ X ∈ pieces p G r f, F X = ∑ A ∈ G.image (r · p.s), F ((G.filter (r · p.s = A)).image f) := by
  refine sum_image fun A hA B _ e => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact (labels_mem h hv).1 ((Finset.ext_iff.1 e _).1 ((labels_mem h hv).2 rfl))

lemma bind_pieces (h : Labels p G n f) (r : ℕ → ℕ → ℕ) :
    (pieces p G r f).val.bind Finset.val = G.val.map f := by
  have hsing (S : Finset ℕ) : S.val.map f = ∑ v ∈ S, {f v} := (Multiset.bind_singleton _ f).symm
  refine (sum_pieces h r Finset.val).trans ?_
  simp only [labels_val h, hsing]
  exact sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem (r · p.s) hv) _

lemma exists_labels (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (hG : ∀ v ∈ G, v < 2 ^ p.a)
    (hr : ∀ v ∈ G, ∀ t, r v t < 2 ^ p.d) :
    ∃ f, Labels p G n f ∧ ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t := by
  have hpack : ∀ m w (a : ℕ → ℕ), (∀ i < m, a i < 2 ^ w) →
      (∑ i ∈ range m, a i * 2 ^ (w * i)) < 2 ^ (w * m) ∧
      ∀ i < m, fld w (∑ k ∈ range m, a k * 2 ^ (w * k)) i = a i := by
    intro m
    induction m with
    | zero => intro w a _; simp
    | succ m ih =>
      intro w a ha
      obtain ⟨hlt, hfld⟩ := ih w (fun k => a (k + 1)) fun k hk => ha (k + 1) (Nat.succ_lt_succ hk)
      set S := ∑ k ∈ range m, a (k + 1) * 2 ^ (w * k)
      have hsum : (∑ k ∈ range (m + 1), a k * 2 ^ (w * k)) = a 0 + 2 ^ w * S := by
        rw [Finset.sum_range_succ', mul_zero, pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.mul_succ, pow_add]
        ring
      have h0 : a 0 < 2 ^ w := ha 0 (Nat.zero_lt_succ m)
      rw [hsum]
      refine ⟨?_, fun i hi => ?_⟩
      · calc a 0 + 2 ^ w * S < 2 ^ w * (S + 1) := by
              rw [mul_add_one, add_comm]; exact Nat.add_lt_add_left h0 _
          _ ≤ 2 ^ w * 2 ^ (w * m) := Nat.mul_le_mul_left _ hlt
          _ = 2 ^ (w * (m + 1)) := by rw [← pow_add, Nat.mul_succ, add_comm]
      · cases i with
        | zero => simp [fld, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
        | succ i =>
          rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
          exact hfld i (Nat.lt_of_succ_lt_succ hi)
  let H (v : ℕ) : ℕ := ∑ t ∈ range (p.s + 1), r v t * 2 ^ (p.d * t)
  have hH : ∀ v ∈ G, H v < 2 ^ p.hb ∧ ∀ t ≤ p.s, fld p.d (H v) t = r v t := fun v hv => by
    obtain ⟨hlt, hfld⟩ := hpack (p.s + 1) p.d (r v) fun t _ => hr v hv t
    exact ⟨hlt, fun t ht => hfld t (Nat.lt_succ_of_le ht)⟩
  let field (v i : ℕ) : ℕ := if i < 3 then H (n v i) else if i = 3 then H v else v
  let f (v : ℕ) : ℕ := ∑ i ∈ range 5, field v i * 2 ^ (p.hb * i)
  have ha_le : p.a ≤ p.hb :=
    le_trans (by dsimp [Par.d]; omega) (Nat.le_mul_of_pos_right p.d (Nat.succ_pos _))
  have hf : ∀ v ∈ G, f v < 2 ^ (p.hb * 5) ∧ ∀ i < 5, fld p.hb (f v) i = field v i := fun v hv =>
    hpack 5 p.hb (field v) fun i _ => by
      dsimp only [field]
      split_ifs with h1 h2
      · exact (hH _ (hn v hv i h1)).1
      · exact (hH v hv).1
      · exact lt_of_lt_of_le (hG v hv) (Nat.pow_le_pow_right (by norm_num) ha_le)
  refine ⟨f, ⟨fun v hv => (hf v hv).1, fun v hv => ?_, fun v hv j hj => ?_⟩, fun v hv t ht => ?_⟩
  · simpa [Par.vert, field] using (hf v hv).2 4 (by omega)
  · rw [(hf v hv).2 j (by omega), (hf (n v j) (hn v hv j hj)).2 3 (by omega)]
    simp [field, hj]
  · rw [Par.own, Par.nb, (hf v hv).2 3 (by omega)]
    simpa [field] using (hH v hv).2 t ht

lemma labels_step_iff (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (h : Labels p G n f)
    (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t) {X : Finset ℕ} (hX : X ⊆ G.image f)
    {t v : ℕ} (ht : t < p.s) (hv : v ∈ G) (hx : f v ∈ X)
    (all : ∀ u ∈ G, r u t % 2 ^ p.a = r v t % 2 ^ p.a → f u ∈ X) :
    Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (f v) ↔
      Step (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t v := by
  have hnb : ∀ u ∈ G, ∀ j < 3, ∀ m ≤ p.s, p.nb (f u) j m = r (n u j) m := by
    intro u hu j hj m hm
    rw [Par.nb, h.2.2 u hu j hj]
    exact hr (n u j) (hn u hu j hj) m hm
  have hsum : ∀ (φ ψ : ℕ → ℕ), (∀ u ∈ G, φ (f u) = ψ u) →
      (∑ y ∈ X, if p.own y t % 2 ^ p.a = r v t % 2 ^ p.a then φ y else 0) =
        ∑ u ∈ G, if r u t % 2 ^ p.a = r v t % 2 ^ p.a then ψ u else 0 := by
    intro φ ψ hφ
    rw [sum_subset hX fun y hy hyX => ?_, sum_image fun _ hu _ hw => labels_inj h hu hw]
    · exact sum_congr rfl fun u hu => by rw [hr u hu t ht.le, hφ u hu]
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      exact if_neg fun heq => hyX (all u hu (hr u hu t ht.le ▸ heq))
  have hmass : mass (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (r v t % 2 ^ p.a) =
      mass (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t (r v t % 2 ^ p.a) :=
    hsum _ _ fun u hu => by
      congr 2
      exact sum_congr rfl fun j hj => by rw [hnb u hu j (mem_range.1 hj) t ht.le]
  have hpull : ∀ B, pull (2 ^ p.a) X p.own p.nb t (r v t % 2 ^ p.a) B =
      pull (2 ^ p.a) G r (fun v j => r (n v j)) t (r v t % 2 ^ p.a) B := fun B =>
    hsum _ _ fun u hu => sum_congr rfl fun j hj => by
      rw [hnb u hu j (mem_range.1 hj) t ht.le, hnb u hu j (mem_range.1 hj) (t + 1) ht]
  simp only [Step, Choice, hr v hv t ht.le, hr v hv (t + 1) ht, hmass, hpull]

theorem pieces_only (h : Labels p G n f) (hs : OnSurface ports G ls γ) (hw : Wire ports G n)
    (ht : Solves G n p r) (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t)
    {H : Multiset (Finset ℕ)} (pass : ∀ X ∈ H, p.Passes ports X)
    (cover : (H.bind Finset.val).map p.vert = G.val)
    (paired : Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) :
    H = (pieces p G r f).val := by
  sorry

end Pieces

theorem piecesClaim : PiecesClaim := by
  sorry

theorem divisionClaim : DivisionClaim := by
  sorry

end GaussianFoundations.Seed.Division
