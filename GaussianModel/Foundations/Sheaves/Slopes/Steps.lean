import GaussianModel.Foundations.Sheaves.Presentations
import GaussianModel.Foundations.Slopes.HarderNarasimhanSteps
import GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub Topology
open Filter (Tendsto atTop)
variable {L : Lin} [World L] [Core L] {ι κ α : Type} [Finite ι] [Finite κ]

def lattice : HarderNarasimhanLattice (fun _ : L.Sheaf ι => True) (fun F => rk (sat F)) fun F => -height F where
  sup _ _ := trivial
  inf _ _ := trivial
  mono _ _ h := rk_mono (sat.mono h)
  modular _ _ := by simp only [Lin.Mor.map_sup, Lin.Mor.map_inf, rk_sup_add_inf]
  supermodular {F G} _ _ := by linarith [height_sup_add_inf F G]
  torsion _ _ h e := neg_lt_neg (height_lt h (sat_eq_of_rk_le h.le e.ge).ge)
  bounded _ := ⟨0, by simp⟩

abbrev H0 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := lattice.h0 F' F w
abbrev H1 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := lattice.h1 F' F w
abbrev Below (F' F : L.Sheaf ι) (a : ℝ) : Prop := lattice.Le F' F a
abbrev Above (F' F : L.Sheaf ι) (a : ℝ) : Prop := lattice.QuotientSlopesGe F' F a
abbrev Step (F' F : L.Sheaf ι) (a : ℝ) : L.Sheaf ι := lattice.step F' F a

variable {F' F G : L.Sheaf ι} {a w : ℝ}

theorem rk_sat_fibre (f : Mat ι κ) (F : L.Sheaf ι) (K : L.Sheaf κ) :
    rk (sat (F ⊓ K.comap f)) + rk (sat (F.map f ⊔ K)) = rk (sat F) + rk (sat K) := by
  have h := rk_exact f (sat F ⊓ (sat K).comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  rw [Lin.Mor.map_inf, Lin.Mor.map_sup, Lin.Mor.map_map, Lin.Mor.map_comap]
  linarith [rk_exact f (sat F), rk_sup_add_inf ((sat F).map f) (sat K)]

theorem lattice_mor (f : Mat ι κ) : HarderNarasimhanLattice.Mor (lattice (L := L)) lattice (map f) (comap f) :=
  ⟨gc f, id, fun _ _ => trivial, fun _ _ => rk_sat_fibre .., fun {F K} _ _ => by linarith [height_fibre f F K]⟩

theorem H0_bot (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ F w = w * rk (sat F) - height F + H1 ⊥ F w := by
  have := lattice.h0_sub_h1 ⊥ F w
  simp only [height_bot, Lin.Mor.map_bot, rk_bot] at this; linarith

theorem H1_anti (h : F' ≤ F) : Antitone (H1 F' F) := lattice.h1_anti (.of_true h)

theorem H0_reindex (e : ι ≃ κ) (h : F' ≤ F) (w : ℝ) : H0 (F'.reindex e) (F.reindex e) w = H0 F' F w := by
  have k : F ⊓ (F'.reindex e).comap (.pull e.symm) = F' := by
    rw [reindex_eq_map, comap_map, inf_comm, sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.2]
    intro x m
    have z : ∀ k, x (e.symm k) = 0 := by simpa [funext_iff] using m.2
    rw [show x = 0 from funext (e.symm.surjective.forall.2 z)]; exact zero_mem _
  have s : F.map (.pull e.symm) ⊔ F'.reindex e = F.reindex e := by
    rw [← reindex_eq_map]; exact sup_eq_left.2 (comap_mono _ h)
  simpa only [k, s] using (lattice_mor (.pull e.symm)).h0_map_sup (b := F) (a' := F'.reindex e) trivial trivial
    (by linarith [height_fibre (.pull e.symm) F (F'.reindex e)]) w

theorem H1_reindex (e : ι ≃ κ) (h : F' ≤ F) (w : ℝ) : H1 (F'.reindex e) (F.reindex e) w = H1 F' F w := by
  have k : F ⊓ (F'.reindex e).comap (.pull e.symm) = F' := by
    rw [reindex_eq_map, comap_map, inf_comm, sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.2]
    intro x m
    have z : ∀ k, x (e.symm k) = 0 := by simpa [funext_iff] using m.2
    rw [show x = 0 from funext (e.symm.surjective.forall.2 z)]; exact zero_mem _
  have s : F.map (.pull e.symm) ⊔ F'.reindex e = F.reindex e := by
    rw [← reindex_eq_map]; exact sup_eq_left.2 (comap_mono _ h)
  simpa only [k, s] using (lattice_mor (.pull e.symm)).h1_map_sup (b := F) (a' := F'.reindex e) trivial trivial
    (by linarith [height_fibre (.pull e.symm) F (F'.reindex e)]) w

theorem H1_torsion (h : F' ≤ F) (s : sat F ≤ sat F') (w : ℝ) : H1 F' F w = 0 := by
  refine (lattice.h1_le (.of_true h) fun G _ l l' => ?_).antisymm (lattice.h1_nonneg (.of_true h) w)
  have t := s.trans (sat.mono l)
  rw [t.antisymm (sat.mono l')]; linarith [height_anti l' t]

theorem H1_le_of_sat_le (h : F' ≤ G) (h' : G ≤ F) (s : sat F ≤ sat G) (w : ℝ) : H1 F' F w ≤ H1 F' G w := by
  simpa [H1_torsion h' s] using lattice.h1_subadd (.of_true h) (.of_true h') w

theorem H1_quot_torsion (h : F' ≤ G) (h' : G ≤ F) (s : sat G ≤ sat F') (w : ℝ) : H1 G F w = H1 F' F w :=
  (lattice.h1_quot_le (.of_true h) (.of_true h') w).antisymm (by simpa [H1_torsion h s] using lattice.h1_subadd (.of_true h) (.of_true h') w)

theorem below_bot (F : L.Sheaf ι) : Below ⊥ F 0 := fun _ _ _ _ => by simp

theorem above_of_height (h : height F = 0) (F' : L.Sheaf ι) : Above F' F 0 := fun _ _ _ _ => by simp [h]

theorem Below.saturated (H : Below F' F a) (h : F' ≤ F) : F ⊓ sheaf (sat F') = F' := by
  have l := le_inf h (le_sheaf_sat F')
  have s : sat (F ⊓ sheaf (sat F')) = sat F' := by simpa using sat.mono h
  have := H _ trivial l inf_le_left
  dsimp only at this
  rw [s] at this; exact (eq_of_le l s.le (by linarith)).symm

namespace Pres
variable (p : Pres L ι) {Y Y' : L.Sub p.κ}

def lift (G : L.Sheaf ι) : L.Sub p.κ := p.X ⊓ (sat G).comap p.f

def push (Y : L.Sub p.κ) : L.Sheaf ι := (sheaf Y ⊓ ideals p.V).map p.f

theorem bundle_lift (G : L.Sheaf ι) : Bdl (p.lift G) := Bdl.inf p.bdl (Bdl.comap (isBundle_sat G))
theorem K_le_lift (G : L.Sheaf ι) : p.K ≤ p.lift G := inf_le_inf_left _ (comap_mono _ bot_le)
theorem lift_le (G : L.Sheaf ι) : p.lift G ≤ p.X := inf_le_left
theorem push_mono (b : Bdl Y) (h : Y' ≤ Y) : p.push Y' ≤ p.push Y := map_mono _ (inf_le_inf_right _ (sheaf_mono b h))
theorem map_lift (h : G ≤ p.val) : (p.lift G).map p.f = sat G := by rw [lift, map_inf_comap, ← sat_val, inf_eq_right.2 (sat.mono h)]

theorem push_lift (G : L.Sheaf ι) : p.push (p.lift G) = p.val ⊓ sheaf (sat G) := by
  rw [push, lift, sheaf_inf p.bdl (Bdl.comap (isBundle_sat G)), sheaf_comap _ (isBundle_sat G), inf_right_comm, map_inf_comap, val]

omit [Core L] in
theorem inf_ker (l : p.K ≤ Y) (l' : Y ≤ p.X) : Y ⊓ ker p.f = p.K := le_antisymm (inf_le_inf_right _ l') (le_inf l inf_le_right)

theorem height_push (b : Bdl Y) (l : p.K ≤ Y) (l' : Y ≤ p.X) : height (p.push Y) = deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) Y := by
  rw [← p.inf_ker l l']; exact height_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩

end Pres

instance : (lattice (L := L) (ι := ι)).IsComplete where
  out {F' F x c ρ δ} h hx hr hc hd := by
    obtain ⟨p, rfl⟩ := exists_pres F
    let D k := -p.V k
    let S : HarderNarasimhanLattice (fun X : L.Sub p.κ => Bdl X) rk (deg D) := .ofRank (fun h h' => ⟨Bdl.sup h h', Bdl.inf h h', deg_sup_add_inf D h h'⟩)
      ⟨0, fun X b => by linarith [height_inf_ideals p.nonneg b, height_nonneg (sheaf X ⊓ ideals p.V)]⟩
    have r {Y} (l : p.K ≤ Y) (l' : Y ≤ p.X) : rk p.K + rk (Y.map p.f) = rk Y := by rw [← p.inf_ker l l', rk_exact]
    obtain ⟨Y, b, l, l', e, d⟩ := (S.isComplete_of_closed (isClosed_le_deg D)).out (x := fun n => p.lift (x n))
      ⟨p.bundle_lift F', p.bdl, p.lift_le F'⟩ (fun n => ⟨p.bundle_lift _, inf_le_inf_left _ (comap_mono _ (sat.mono (hx n).2.1)), p.lift_le _⟩)
      ((hr.const_add (rk p.K)).congr fun n => by
        rw [← r (Y := p.lift _ ⊔ p.lift _) ((p.K_le_lift _).trans le_sup_left) (sup_le (p.lift_le _) (p.lift_le _)), Lin.Sub.map_sup,
          p.map_lift (hx _).2.2, p.map_lift (hx _).2.2, Lin.Mor.map_sup])
      (hc.const_add (deg D p.K)) fun n => by
        have e := p.height_push (p.bundle_lift (x n)) (p.K_le_lift _) (p.lift_le _)
        rw [p.push_lift] at e; linarith [hd n, height_anti (le_inf (hx n).2.2 (le_sheaf_sat _)) (by simp)]
    have k := (p.K_le_lift _).trans l
    refine ⟨p.push Y, trivial, le_trans ?_ (p.push_mono b l), p.push_mono p.bdl l', ?_, by linarith [p.height_push b k l']⟩
    · rw [p.push_lift]; exact le_inf h.le (le_sheaf_sat _)
    · rw [show sat (p.push Y) = Y.map p.f from Pres.sat_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩]; linarith [r k l']

theorem tendsto_H1 (h : F' ≤ F) : Tendsto (H1 F' F) atTop (𝓝 0) := lattice.tendsto_h1 (.of_true h)

theorem H1_pi [Fintype α] {F' F : α → L.Sheaf ι} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H1 (pi F') (pi F) w = ∑ k, H1 (F' k) (F k) w := by
  have h0_eq : H0 (pi F') (pi F) w = ∑ k, H0 (F' k) (F k) w := by
    apply le_antisymm
    · refine (lattice.h0_finsetInf_le trivial (fun k _ => .of_true (comap_mono _ (h k))) w).trans ?_
      rw [Subsingleton.elim (Fintype.ofFinite α) ‹_›]
      exact Finset.sum_le_sum fun k _ => (lattice_mor _).h0_comap_le trivial (.of_true (h k)) w
    have m {A B : α → L.Sheaf ι} (h : ∀ k, A k ≤ B k) : pi A ≤ pi B := fun _ x => mem_pi.2 fun k => h k (mem_pi.1 x k)
    refine le_trans ?_ (lattice.le_h0 (.of_true (m h)) trivial (m fun k => lattice.le_step (.of_true (h k)) (-w))
      (m fun k => lattice.step_le (.of_true (h k)) (-w)) w)
    simp only [height_pi, Lin.Mor.map_pi, rk_pi, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by
      have := lattice.h0_step (.of_true (h k)) (-w)
      simp only [neg_neg] at this; linarith
  dsimp only [H1, HarderNarasimhanLattice.h1]
  dsimp only [H0] at h0_eq
  rw [h0_eq]
  simp only [height_pi, Lin.Mor.map_pi, rk_pi, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

end GaussianFoundations.Sheaf
