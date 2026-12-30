import Mathlib.NumberTheory.Padics.PadicNorm
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations
open Filter Nat

abbrev Place := { p : ℕ // Nat.Prime p }

instance instFactPrimePlace (p : Place) : Fact p.1.Prime := ⟨p.2⟩

abbrev Spot := Option Place

variable {ι κ μ : ℕ → Type}

def Spot.abs : Spot → ℚ → ℝ
  | some p, x => (padicNorm p.1 x : ℝ)
  | none, x => |(x : ℝ)|

namespace Spot
variable (v : Spot) (x y : ℚ)

theorem abs_nonneg : 0 ≤ v.abs x := by cases v; exacts [_root_.abs_nonneg _, Rat.cast_nonneg.2 (padicNorm.nonneg x)]
@[simp] theorem abs_zero : v.abs 0 = 0 := by cases v <;> simp [abs]
@[simp] theorem abs_one : v.abs 1 = 1 := by cases v <;> simp [abs]
@[simp] theorem abs_neg : v.abs (-x) = v.abs x := by cases v <;> simp [abs]

theorem abs_mul : v.abs (x * y) = v.abs x * v.abs y := by
  cases v <;> simp [abs, _root_.abs_mul, padicNorm.mul]

theorem abs_mul_le : v.abs (x * y) ≤ v.abs x * v.abs y := (v.abs_mul x y).le

theorem abs_sum_le {α : Type} (s : Finset α) (x : α → ℚ) {c d : ℝ} (hs : s.card ≤ Real.exp c) (h : ∀ a ∈ s, v.abs (x a) ≤ Real.exp d) :
    v.abs (∑ a ∈ s, x a) ≤ Real.exp (Finsupp.single none (1 : ℝ) v * c + d) := by
  cases v with
  | some p =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, zero_mul, zero_add]
    exact Finset.sum_induction _ (fun x => abs (some p) x ≤ Real.exp d)
      (fun a b ha hb => (mod_cast padicNorm.nonarchimedean (p := p.1) (q := a) (r := b) :
        (padicNorm p.1 (a + b) : ℝ) ≤ max (padicNorm p.1 a : ℝ) (padicNorm p.1 b : ℝ)).trans (max_le ha hb))
      (by simp [Real.exp_nonneg]) h
  | none =>
    simp only [abs, Rat.cast_sum, Finsupp.single_eq_same, one_mul, Real.exp_add]
    calc |∑ a ∈ s, (x a : ℝ)| ≤ ∑ a ∈ s, |(x a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ s.card • Real.exp d := Finset.sum_le_card_nsmul _ _ _ h
      _ = s.card * Real.exp d := nsmul_eq_mul ..
      _ ≤ Real.exp c * Real.exp d := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)

end Spot

def Admissible (a : ∀ n, Matrix (ι n) (κ n) ℚ) : Prop := ∃ D : Spot →₀ ℝ, ∀ v n i j, Spot.abs v (a n i j) ≤ Real.exp (D v * n !)

def SizeLe (a : ∀ n, Matrix (ι n) (κ n) ℚ) (D : Spot →₀ ℝ) : Prop :=
  ∀ v, ∀ c > D v, ∀ᶠ n in atTop, ∀ i j, Spot.abs v (a n i j) ≤ Real.exp (c * n !)

namespace Admissible
variable {a b : ∀ n, Matrix (ι n) (κ n) ℚ}

theorem of_zero_one (h : ∀ n i j, a n i j = 0 ∨ a n i j = 1) : Admissible a :=
  ⟨0, fun v n i j => by obtain h | h := h n i j <;> simp [h]⟩

theorem neg (h : Admissible a) : Admissible (-a) := by simpa [Admissible] using h

theorem add (ha : Admissible a) (hb : Admissible b) : Admissible (a + b) := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨.single none 1 + D ⊔ E, fun v n i j => ?_⟩
  have : (1 : ℝ) ≤ n ! := mod_cast n.factorial_pos
  simpa [add_mul] using v.abs_sum_le .univ ![a n i j, b n i j] (c := n !) (d := (D ⊔ E) v * n !)
    (by simp; linarith [Real.add_one_le_exp n !])
    (by simpa using ⟨(hD v n i j).trans (by gcongr; simp), (hE v n i j).trans (by gcongr; simp)⟩)

theorem mul [∀ n, Fintype (κ n)] {b : ∀ n, Matrix (κ n) (μ n) ℚ} (ha : Admissible a) (hb : Admissible b) (c : ℝ)
    (h : ∀ n, Fintype.card (κ n) ≤ Real.exp (c * n !)) : Admissible fun n => a n * b n := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨c • .single none 1 + (D + E), fun v n i j => ?_⟩
  refine (v.abs_sum_le .univ _ (h n) (d := D v * n ! + E v * n !) fun k _ => (v.abs_mul_le _ _).trans ?_).trans (le_of_eq ?_)
  · rw [Real.exp_add]; exact mul_le_mul (hD ..) (hE ..) (v.abs_nonneg _) (Real.exp_nonneg _)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

end Admissible

def Large : Subring (∀ n, Matrix (Fin n !) (Fin n !) ℚ) where
  carrier := {a | Admissible a}
  zero_mem' := .of_zero_one (by simp)
  one_mem' := .of_zero_one fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' ha hb := ha.mul hb 1 fun n => by simp; linarith [Real.add_one_le_exp n !]

structure LargeMatrices (L : Lin) [Sited L] [Degrees L] extends PrimeDivisors L Spot where
  site : Site
  act : Large →+* AddMonoid.End L.M
  graph : Large → L.Sub (Unit ⊕ Unit)
  mem_graph (a x) : x ∈ graph a ↔ act a (x (.inl ())) = x (.inr ())
  on_graph (a) : On {site} (graph a)
  bdl_graph (a) : Bdl (graph a)
  act_congr {a b : Large} : (∀ᶠ n in atTop, a.1 n = b.1 n) → act a = act b
  deg_graph {a : Large} {D : Spot →₀ ℝ} : SizeLe a.1 D →
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ div D) (graph a) = 0

end GaussianFoundations
