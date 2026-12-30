import GaussianModel.Foundations.Ideles.Defs

noncomputable section
namespace GaussianFoundations
open Ideles Filter Topology MeasureTheory

def HeckeEquidistribution : Prop := ∀ f : Class → ℝ, Continuous f → HasCompactSupport f →
  Tendsto (fun z => ∑' p : Place, Real.log (pnorm p) / pnorm p * f (primeClass p * z⁻¹)) (comap pos atTop) (𝓝 (∫ u, f u))

def WeilBound : Prop := ∀ (χ : Class →ₜ* Circle) (ε : ℝ), 0 < ε → ∃ f : Class → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε) ∧
    ∃ C y : ℝ, ∀ z, y ≤ pos z → ∑' p : Place, Real.log (pnorm p) * f (primeClass p * z⁻¹) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2)

def primeMass (S : Set Place) : ℝ := ∑ᶠ p ∈ S, Real.log (pnorm p) / pnorm p

class PrimeFacts : Prop where
  equidistribution : HeckeEquidistribution
  tendsto_flow {Z : Flow} (q : Onto Z) (f : Z → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun z => ∑' p : Place, Real.log (pnorm p) / pnorm p * f (q.map (primeClass p) * z⁻¹))
      (comap Z.pos atTop) (𝓝 (∫ u, f u))
  mertens (ε : ℝ) : 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b →
    |primeMass {p : Place | Real.log (pnorm p) ∈ Set.Ioc a b} - (b - a)| ≤ ε * (b - a + 1)
  exists_prime (c : ℝ) : 1 < c → ∀ᶠ x : ℝ in atTop, ∃ p : Place, x < pnorm p ∧ pnorm p ≤ c * x

theorem finite_pnorm_le (x : ℝ) : {p : Place | (pnorm p : ℝ) ≤ x}.Finite :=
  ((Finset.Iic ⌊x⌋₊).finite_toSet.preimage Subtype.val_injective.injOn).subset fun _ h =>
    Finset.mem_Iic.2 (Nat.le_floor h)

theorem finite_log_le (y : ℝ) : {p : Place | Real.log (pnorm p) ≤ y}.Finite :=
  (finite_pnorm_le y.exp).subset fun _ => Real.le_exp_of_log_le

theorem finite_support {M : Type*} [Zero M] {f : Class → M} (h : HasCompactSupport f) (z : Class) :
    {p : Place | f (primeClass p * z⁻¹) ≠ 0}.Finite := by
  obtain ⟨y, b⟩ := h.bddAbove_image continuous_pos.continuousOn
  exact (finite_log_le (y + pos z)).subset fun p n => by simpa using b ⟨_, subset_tsupport _ n, rfl⟩

end GaussianFoundations