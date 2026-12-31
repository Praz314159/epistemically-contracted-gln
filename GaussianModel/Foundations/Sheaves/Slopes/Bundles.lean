import GaussianModel.Foundations.Sheaves.Slopes.Steps
import GaussianModel.Foundations.Sheaves.Supports
import GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {a : ℝ}

section
variable [Core L] {X' X : L.Sub ι}

namespace Pres
variable (p : Pres L ι) {Y : L.Sub p.κ}

theorem sat_push (b : Bdl Y) : sat (p.push Y) = Y.map p.f := sat_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩

theorem rk_push (b : Bdl Y) (l : p.K ≤ Y) (l' : Y ≤ p.X) : rk (sat (p.push Y)) = rk Y - rk p.K := by
  rw [p.sat_push b, ← p.inf_ker l l']; linarith [rk_exact p.f Y]

theorem scales {D} (hD : D = fun k => -p.V k) (h : IsSubbundlePair Y p.X) (k : p.K ≤ Y) : HarderNarasimhanLattice.Scales (hn D) lattice Y p.X p.push 1 := by
  subst hD
  refine .of_h0 h zero_le_one (fun Z b l l' => ⟨trivial, p.push_mono b l, p.push_mono p.bdl l', ?_, ?_⟩) fun w => ?_
  · rw [p.rk_push b (k.trans l) l', p.rk_push h.left k h.le]; ring
  · rw [p.height_push b (k.trans l) l', p.height_push h.left k h.le]; ring
  rw [one_mul]
  refine lattice.h0_le (.of_true (p.push_mono p.bdl h.le)) fun G _ l (l' : G ≤ p.val) => le_trans ?_ <|
    (hn _).le_h0 h (p.bundle_lift G) (le_inf h.le (map_le_iff.1 (p.sat_push h.left ▸ sat.mono l))) (p.lift_le G) w
  have d := p.height_push (p.bundle_lift G) (p.K_le_lift G) (p.lift_le G)
  have r := p.rk_push (p.bundle_lift G) (p.K_le_lift G) (p.lift_le G)
  rw [p.push_lift] at d; rw [p.sat_push (p.bundle_lift G), p.map_lift l'] at r
  rw [p.rk_push h.left k h.le, p.height_push h.left k h.le, r]
  linarith [height_anti (le_inf l' (le_sheaf_sat G)) (by simp)]

theorem alike {G : L.Sheaf ι} (h : p.val ⊓ sheaf (sat G) = G) : HarderNarasimhanLattice.Alike (hn fun k => -p.V k) lattice (p.lift G) p.X G p.val 1 := by
  have := (p.scales rfl ⟨p.bundle_lift G, p.bdl, p.lift_le G⟩ (p.K_le_lift G)).toAlike
  rwa [p.push_lift, h] at this

end Pres

theorem scales_sheaf (h : IsSubbundlePair X' X) : HarderNarasimhanLattice.Scales (hn 0) lattice X' X sheaf 1 := by
  let p : Pres L ι := ⟨ι, fun _ => 0, X, 1, fun _ => le_rfl, h.right⟩
  have e : p.push = sheaf := funext fun Y => by
    change (sheaf Y ⊓ ideals p.V).map 1 = sheaf Y
    rw [Lin.Sub.map_one]
    exact inf_eq_left.2 fun _ _ => by simp [p]
  exact e ▸ p.scales (funext fun _ => neg_zero.symm) h (by simp [Pres.K, p])

theorem H0_sheaf (h : IsSubbundlePair X' X) (w : ℝ) : H0 (sheaf X') (sheaf X) w = h0 X' X w := ((scales_sheaf h).h0_eq w).trans (one_mul _)
theorem H0_bot_sheaf (h : Bdl X) (w : ℝ) : H0 ⊥ (sheaf X) w = h0 ⊥ X w := by simpa using H0_sheaf (isSubbundlePair_bot h) w
theorem H1_bot_sheaf (h : Bdl X) (w : ℝ) : H1 ⊥ (sheaf X) w = h1 ⊥ X w := by
  simpa using ((scales_sheaf (isSubbundlePair_bot h)).toAlike.h1_eq w).trans (one_mul _)

theorem above_sheaf (h : IsSubbundlePair X' X) : Above (sheaf X') (sheaf X) a ↔ SlopesGe 0 X' X a :=
  ⟨((scales_sheaf h).toAlike.symm one_ne_zero).ge, (scales_sheaf h).toAlike.ge⟩

variable (f : Mat ι κ) (h : Bdl X)
include h

private theorem subq_inf_ker : IsSubbundlePair (X ⊓ ker f) X := ⟨by in_class, h, inf_le_left⟩
private theorem sheaf_inf_ker : sheaf X ⊓ ker f = sheaf (X ⊓ ker f) := by rw [sheaf_inf h (by in_class), sheaf_ker]

theorem H0_map_sheaf (w : ℝ) : H0 ⊥ ((sheaf X).map f) w = h0 (X ⊓ ker f) X w := by
  have e := (lattice_mor f).h0_map_sup (b := sheaf X) (a' := ⊥) trivial trivial (by linarith [height_fibre f (sheaf X) ⊥]) w
  rw [sup_bot_eq, show sheaf X ⊓ comap f ⊥ = sheaf (X ⊓ ker f) from sheaf_inf_ker f h] at e
  exact e.trans (H0_sheaf (subq_inf_ker f h) w)

end

variable [Moves L] {F' F : L.Sheaf ι} {S : Set Site}

theorem move_Step (g) (F' F : L.Sheaf ι) (a : ℝ) : move g (Step F' F a) = Step (move g F') (move g F) a := by
  by_cases h : F' ≤ F
  · refine ((HarderNarasimhanLattice.Scales.of_surjective (S := lattice) (T := lattice) (φ := fun G => move g G) (.of_true h) zero_le_one
      (fun G _ l l' => ⟨trivial, (move g).mono l, (move g).mono l', by simp, by simp⟩)
      (fun G _ l l' => ⟨move g⁻¹ G, trivial, (move_le_move (g := g)).1 (by simpa using l),
        (move_le_move (g := g)).1 (by simpa using l'), by simp⟩)).step_eq a).symm
  · have junk {F' F : L.Sheaf ι} (h : ¬F' ≤ F) : Step F' F a = F' :=
      dite_eq_right fun h' => h (h'.choose_spec.1.2.1.trans h'.choose_spec.1.2.2.1)
    rw [junk h, junk (by simpa using h)]

protected theorem Lies.Step (h' : Lies S F') (h : Lies S F) (a : ℝ) : Lies S (Step F' F a) := by
  obtain ⟨T, l, c, e⟩ := h; obtain ⟨T', l', c', e'⟩ := h'
  exact ⟨T ∪ T', Set.union_subset l l', c.union c', fun g hg => by
    rw [move_Step, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩

end GaussianFoundations.Sheaf
