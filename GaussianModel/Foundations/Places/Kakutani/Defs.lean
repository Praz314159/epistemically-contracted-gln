import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

namespace GaussianFoundations.Places
open MeasureTheory
open scoped ENNReal

class Cone (D : Type) extends AddCommMonoid D, Lattice D where
  le_iff_exists_add {J K : D} : J ≤ K ↔ ∃ E, K = J + E
  add_inf (J K E : D) : J + K ⊓ E = (J + K) ⊓ (J + E)
  le_of_add_le_add {J K E : D} : J + K ≤ J + E → K ≤ E
  size : D → ℝ
  size_add (J K : D) : size (J + K) = size J + size K
  size_strictMono : StrictMono size
  complete {J : ℕ → D} : Antitone J → ∃ K, (∀ n, K ≤ J n) ∧ Filter.Tendsto (fun n => size (J n)) .atTop (nhds (size K))

structure Spectrum (D : Type) [Cone D] where
  Ω : Type
  [topology : TopologicalSpace Ω]
  [measure : MeasureSpace Ω]
  [opensMeasurable : OpensMeasurableSpace Ω]
  [openPos : (volume : Measure Ω).IsOpenPosMeasure]
  semifinite {s : Set Ω} : MeasurableSet s → volume s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ volume t ≠ 0 ∧ volume t ≠ ∞
  ord : D → Ω → ℝ≥0∞
  continuous_ord (J) : Continuous (ord J)
  ord_add (J K v) : ord (J + K) v = ord J v + ord K v
  ord_inf (J K v) : ord (J ⊓ K) v = min (ord J v) (ord K v)
  ord_sup (J K v) : ord (J ⊔ K) v = max (ord J v) (ord K v)
  lintegral_ord (J) : ∫⁻ v, ord J v = ENNReal.ofReal (Cone.size J)
  exists_restrict (J) {s : Set Ω} : MeasurableSet s → ∃ K, ∀ᵐ v, ord K v = s.indicator (ord J) v
  exists_ord_ne {s : Set Ω} : IsOpen s → s.Nonempty → ∃ J, ∃ v ∈ s, ord J v ≠ 0
  exists_continuous {f : Ω → ℝ≥0∞} : Measurable f → ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v

attribute [instance] Spectrum.topology Spectrum.measure Spectrum.opensMeasurable Spectrum.openPos

end GaussianFoundations.Places
