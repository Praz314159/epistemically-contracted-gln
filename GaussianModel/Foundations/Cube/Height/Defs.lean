import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology

abbrev RealShiftAlgebra (R : Type) [Ring R] := AddMonoidAlgebra R ℝ

def sh (R : Type) [Ring R] (e : ℝ) : RealShiftAlgebra R := AddMonoidAlgebra.single e 1

abbrev ConstFun (J Λ : Type) := ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → (κ → J) → ℝ

variable {R J : Type} [Ring R]

structure IsLength (O : Subring (RealShiftAlgebra R)) (ρ : ConstFun J R) (ℓ : ConstFun J (RealShiftAlgebra R)) : Prop where
  sh_mem (e : ℝ) : 0 ≤ e → sh R e ∈ O
  bounded (x : RealShiftAlgebra R) : ∃ e, sh R e * x ∈ O
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) : 0 ≤ ℓ m C
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (a : Matrix ι' ι (RealShiftAlgebra R))
    (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) : (∀ i j, a i j ∈ O) → ℓ (a * m) C ≤ ℓ m C
  submod {ι ι' ι'' κ : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ]
    (m : Matrix ι κ (RealShiftAlgebra R)) (m' : Matrix ι' κ (RealShiftAlgebra R)) (n : Matrix ι'' κ (RealShiftAlgebra R)) (C : κ → J) :
    ℓ (fromRows m (fromRows m' n)) C + ℓ n C ≤ ℓ (fromRows m n) C + ℓ (fromRows m' n) C
  right {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (m : Matrix ι κ (RealShiftAlgebra R)) (n : Matrix ι' κ (RealShiftAlgebra R)) (a : Matrix κ κ' (RealShiftAlgebra R)) (C : κ → J)
    (C' : κ' → J) : (∀ k k', a k k' = 0 ∨ C k = C' k' ∧ ∃ e, 0 ≤ e ∧ a k k' = sh R e) →
    ℓ (fromRows (m * a) (n * a)) C' - ℓ (n * a) C' ≤ ℓ (fromRows m n) C - ℓ n C
  steep {κ : Type} [Fintype κ] [DecidableEq κ] (C : κ → J) (b : ℝ) : 0 ≤ b →
    ℓ (sh R (-b) • (1 : Matrix κ κ (RealShiftAlgebra R))) C = b * ρ (1 : Matrix κ κ R) C
  slope {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) :
    Tendsto (fun b : ℝ => ℓ (f.map (AddMonoidAlgebra.single (-b))) C / b) atTop (𝓝 (ρ f C))

structure Lengths {P : Type} [Fintype P] (O : Option P → Subring (RealShiftAlgebra R)) (ρ : ConstFun J R) where
  ℓ : Option P → ConstFun J (RealShiftAlgebra R)
  isLength (p : Option P) : IsLength (O p) ρ (ℓ p)
  linear {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) (b : ℝ) : 0 ≤ b →
    ℓ none (f.map (AddMonoidAlgebra.single (-b))) C = b * ρ f C
  defect {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) :
    ∑ p, (ℓ none m C - ℓ (some p) m C) ≤ 0

end GaussianFoundations.Cube
