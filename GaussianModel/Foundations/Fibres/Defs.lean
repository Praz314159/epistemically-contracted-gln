import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.Fibres.FlatFamilies
import GaussianModel.Foundations.Fibres.Point

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology Fibres
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {F : Lin} [Tensor F]

namespace Curve
variable (c : Curve L Z)

abbrev Valued (F : Lin) [Tensor F] := PPoint c.C.toClass c.Alg F

def place (v : L.Place) : c.Valued (Fib v) :=
  ⟨fun X => val v X, fun _ _ _ => c.alg_of_const, by simp, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _,
    fun f _ h => val_map v f (c.C.neutral h)⟩

@[simp] theorem place_apply (v : L.Place) (X : L.Sub ι) : c.place v X = val v X := rfl

def Meet (x : c.Valued F) (s : Z) (x' : c.Valued F) (s' : Z) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → x (c.tr s B) = x' (c.tr s' B)

def periods (x : c.Valued F) : Subgroup Z where
  carrier := {u | ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → x (c.tr u B) = x B}
  one_mem' := by simp
  mul_mem' h h' _ _ B m := by rw [← c.tr_tr, h' _ (c.alg_tr _ m), h _ m]
  inv_mem' {u} h _ _ B m := by simpa using (h _ (c.alg_tr u⁻¹ m)).symm

def stab (v : L.Place) : Subgroup Z := c.periods (c.place v)

variable {x : c.Valued F} {v : L.Place} {u z z' : Z}

theorem mem_periods : u ∈ c.periods x ↔ ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → x (c.tr u B) = x B := .rfl
theorem mem_stab : u ∈ c.stab v ↔ ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → val v (c.tr u B) = val v B := .rfl

theorem meet_self : c.Meet x z x z' ↔ z⁻¹ * z' ∈ c.periods x :=
  ⟨fun h _ _ B m => by simpa using (h _ (c.alg_tr z⁻¹ m)).symm, fun h _ _ B m => by simpa using (h _ (c.alg_tr z m)).symm⟩

theorem val_tr_mul (h : u ∈ c.stab v) (z : Z) (B : L.Sub ι) : val v (c.tr (z * u) B) = val v (c.tr z B) := by
  by_cases m : c.Alg B
  · simpa using h _ (c.alg_tr z m)
  · simp [c.tr_of_not_alg m]

end Curve

class Fibres (c : Curve L Z) [MovingDivisors c] : Prop where
  enough_sections {ι : Type} [Finite ι] {B : L.Sub ι} {ε} : c.Reg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∀ᶠ k in atTop, ∀ (v : L.Place) (S) (N : (Fib v).Sub (Fin k)), On Sᶜ B → On S N →
      (rk B - ε) * corank N - ε ≤ exc (val v (c.σ.Γ k (sheaf B))) (N.left ι)
  tendsto_corank {F : Lin} [Tensor F] {β : Type} [Fintype β] {x : β → c.Valued F} {D : β → c.Div} {S : β → Set Z} :
    (∀ i j, ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x i X = x j X) → (∀ i, IsCompact (S i)) → (∀ i, (D i).PureOn (S i)) →
    (Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, ¬c.Meet (x i) s (x j) s') →
    Tendsto (fun k => corank (inter fun i => x i ((D i).K k))) atTop (𝓝 (∑ i, (D i).mass))
  exists_near_recurrence {r : ℝ} : 0 < r → ∃ (K : L.Sub Unit) (δ : ℝ), c.Expr K ∧ On c.σ.sitesᶜ K ∧ 0 < δ ∧
    (∀ (v : L.Place) (z z'), dist (val v (c.tr z K)) (val v (c.tr z' K)) ≤ δ → ∃ u ∈ c.stab v, dist u (z⁻¹ * z') < r) ∧
    ∀ᶠ y : c.Point in c.generic, ∀ v z z', dist (val v (c.tr z K)) (val v (y (c.tr z' K))) ≤ δ → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < r
  isolation {r : ℝ} : 0 < r → ∃ (U : Finset Z) (δ : ℝ), 1 ∈ U ∧ 0 < δ ∧ ∀ᶠ y : c.Point in c.generic, ∀ v z z',
    (∀ u ∈ U, dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ δ) → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < r

namespace Curve
export Fibres (enough_sections tendsto_corank exists_near_recurrence isolation)

theorem tendsto_corank_val (c : Curve L Z) [MovingDivisors c] [Fibres c] {β : Type} [Fintype β] {D : β → c.Div} {S : β → Set Z} (v : L.Place)
    (hS : ∀ i, IsCompact (S i)) (hD : ∀ i, (D i).PureOn (S i)) (h : Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, s⁻¹ * s' ∉ c.stab v) :
    Tendsto (fun k => corank (inter fun i => val v ((D i).K k))) atTop (𝓝 (∑ i, (D i).mass)) :=
  c.tendsto_corank (x := fun _ => c.place v) (by simp) hS hD (by simpa only [c.meet_self])

end Curve
end GaussianFoundations
