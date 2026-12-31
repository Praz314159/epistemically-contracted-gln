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
  sorry

lemma labels_step_iff (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (h : Labels p G n f)
    (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t) {X : Finset ℕ} (hX : X ⊆ G.image f)
    {t v : ℕ} (ht : t < p.s) (hv : v ∈ G) (hx : f v ∈ X)
    (all : ∀ u ∈ G, r u t % 2 ^ p.a = r v t % 2 ^ p.a → f u ∈ X) :
    Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (f v) ↔
      Step (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t v := by
  sorry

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
