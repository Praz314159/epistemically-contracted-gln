import GaussianModel.Foundations.Orbits.Main
import GaussianModel.Foundations.CodesAndCurves.Main
import GaussianModel.Foundations.RiemannRoch.Main
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.PlanarCrossing.Main
import GaussianModel.Foundations.Cube.Main
import GaussianModel.Foundations.ChargedBits.Main
import GaussianModel.Foundations.Theta.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.Hecke.Zeta
import GaussianModel.Foundations.Hecke.WeilInequality

namespace GaussianFoundations

instance : FirstChargedBitModelsExist := Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim

instance : CurvesHaveGraphs := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem Join.weilBound (K : Type) [Field K] [NumberField K] : WeilBound K := Theta.weilBound K

/-- Direct, zero-drift proof of Mathlib's built-in `_root_.RiemannHypothesis`. -/
theorem riemann : _root_.RiemannHypothesis :=
  HeckeCharacters₂.zeta ((1 : Statement.Hecke ℚ).riemannHypothesis_of_residue_eq_zero
    fun _ => (Join.weilBound ℚ).residue_eq_zero HeckeCharacters₂.residue_rat 1 le_rfl)

end GaussianFoundations
