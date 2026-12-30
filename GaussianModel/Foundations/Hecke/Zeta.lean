import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.LinearCombination
import GaussianModel.Foundations.Hecke.WeilInequality

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology MeasureTheory Set

theorem zetaCleared_ne_zero_of_mem_Ioo (σ : ℝ) (mem : σ ∈ Ioo (1 / 2 : ℝ) 1) :
    zetaCleared σ ≠ 0 := by
  let x (n : ℕ) := Real.log (n + 1)
  have mono : StrictMono x := fun a b l => by dsimp only [x]; gcongr
  let U := ⋃ n, Ioc (x (2 * n)) (x (2 * n + 1))
  have sub : U ⊆ Ioi (x 0) :=
    iUnion_subset fun n _ k => (mono.monotone (Nat.zero_le _)).trans_lt k.1
  have c : Converges (volume.restrict U) id 1 0 := fun s l => by
    simpa [IntegrableOn] using (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) _).mono_set sub
  have eq (s : ℂ) (l : 1 < s.re) :
      s * laplace (volume.restrict U) id 1 s = (1 - 2 * exp (-s * Real.log 2)) * riemannZeta s := by
    let f (n) := exp (-s * x n)
    have Z : HasSum f (riemannZeta s) := by
      have := (hasSum_nat_add_iff' 1).2 (LSeriesHasSum_one l)
      simpa [f, x, exp_neg, cpow_def_of_ne_zero (Nat.cast_add_one_ne_zero _),
        ofReal_log (Nat.cast_add_one_pos _).le, mul_comm] using this
    have O : HasSum (fun n => f (2 * n + 1)) _ :=
      (Z.mul_left (exp (-s * Real.log 2))).congr_fun fun n => by
        simp only [f, x]
        rw [← exp_add, ← mul_add, ← ofReal_add, ← Real.log_mul two_ne_zero (by positivity)]
        push_cast
        ring_nf
    obtain ⟨a, A : HasSum (fun n => f (2 * n)) a⟩ :=
      Z.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have S := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
      (mono.monotone.pairwise_disjoint_on_Ioc_succ.comp_of_injective (mul_right_injective₀ two_ne_zero))
      (c s (by linarith))).mul_left s
    refine (S.unique ((A.sub O).congr_fun fun n => ?_)).trans
      (by linear_combination (A.even_add_odd O).unique Z)
    have hne := ne_zero_of_one_lt_re l
    simp only [id, Pi.one_apply, mul_one, Order.succ_eq_add_one]
    rw [← intervalIntegral.integral_of_le (mono (lt_add_one _)).le,
      integral_exp_mul_complex (neg_ne_zero.2 hne)]
    simp only [f]
    field_simp
    ring
  have p : 0 < σ := one_half_pos.trans mem.1
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
    (g := fun s => (1 - 2 * exp (-s * Real.log 2)) * zetaCleared s)
    (f := fun s => (s - 1) * s * laplace (volume.restrict U) id 1 s)
    (fun s l => .mul (by fun_prop) (c.analyticAt measurable_id s l))
    (fun s _ => .mul (by fun_prop) (differentiable_zetaCleared.analyticAt s))
    (convex_halfSpace_re_gt 0).isPreconnected (two_pos (α := ℝ))
    ((eventually_re (β := 1) (by simp)).mono fun s l => by
      dsimp only
      have hs1 : s ≠ 1 := fun h => by simp [h] at l
      rw [mul_assoc, eq s l, zetaCleared_eq hs1]
      ring)
    (x := (σ : ℂ)) p
  have hne1 : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast mem.2.ne)
  have hlap : laplace (volume.restrict U) id 1 σ ≠ 0 := by
    refine (laplace_ofReal (μ := volume.restrict U) (X := id) 1 σ).trans_ne ?_
    have : NeZero (volume U) := ⟨fun z => by
      simpa [mono.le_iff_le, sub_nonpos] using measure_iUnion_null_iff.1 z 0⟩
    simpa using (integral_exp_pos ((integrableOn_exp_mul_Ioi (neg_neg_of_pos p) _).mono_set sub)).ne'
  exact right_ne_zero_of_mul
    (heq.symm.trans_ne (mul_ne_zero (mul_ne_zero hne1 (ofReal_ne_zero.2 p.ne')) hlap))

theorem riemannHypothesis_of_weilBound [Ideles.Facts ℚ] (W : WeilBound ℚ) :
    _root_.RiemannHypothesis := by
  have right (s : ℂ) (n : s ≠ 1) (z : riemannZeta s = 0) : s.re ≤ 1 / 2 := by
    refine not_lt.1 fun l => ?_
    rcases lt_or_ge s.re 1 with u | ge
    · have hne := W.zetaCleared_ne_zero zetaCleared_ne_zero_of_mem_Ioo l u
      rw [zetaCleared_eq n, z, mul_zero] at hne
      exact hne rfl
    · exact riemannZeta_ne_zero_of_one_le_re ge z
  refine fun s z trivial n => (right s n z).antisymm ?_
  have s0 : s ≠ 0 := by
    rintro rfl
    simp [riemannZeta_zero] at z
  rw [riemannZeta_def_of_ne_zero s0, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at z
  obtain z | ⟨_ | k, rfl⟩ := z
  · have := right (1 - s) (by simpa)
      (by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 n.symm),
        completedRiemannZeta_one_sub, z, zero_div])
    rw [sub_re, one_re] at this
    linarith
  · simp at s0
  · exact (trivial ⟨k, by simp⟩).elim

end GaussianFoundations.HeckeCharacters₂
