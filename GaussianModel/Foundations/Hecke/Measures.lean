import Mathlib.NumberTheory.Chebyshev
import GaussianModel.Foundations.Hecke.Defs
import GaussianModel.Foundations.Hecke.WienerIkehara

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set

def primes : Measure Class :=
  .sum fun p : Place =>
    ENNReal.ofReal (Real.log (pnorm p) / pnorm p) • .dirac (primeClass p)

def half : Measure Class :=
  volume.restrict (pos ⁻¹' Ioi 0)

theorem primeMass_nonneg (S : Set Place) : 0 ≤ primeMass S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity

theorem sum_log_pnorm_le {x : ℝ} (p : 0 ≤ x) {T : Finset Place}
    (h : ∀ v ∈ T, (pnorm v : ℝ) ≤ x) :
    ∑ v ∈ T, Real.log (pnorm v) ≤ Real.log 4 * x := by
  grw [← Chebyshev.theta_le_log4_mul_x p, Chebyshev.theta]
  rw [← Finset.sum_image (f := fun n : ℕ => Real.log n)
    (g := fun v : Place => pnorm v)
    (fun _ _ _ _ e => Subtype.ext e)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.log_natCast_nonneg _)
  intro q hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
  exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨v.2.pos, Nat.le_floor (h v hv)⟩, v.2⟩

variable [Facts]

theorem integral_primes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : Class → E) :
    ∫ u, f u ∂primes = ∑' p : Place, (Real.log (pnorm p) / pnorm p) • f (primeClass p) :=
  (integral_sum_dirac (by simp)).trans
    (tsum_congr fun p => by rw [ENNReal.toReal_ofReal (by positivity)])

theorem hasSum_primes {f : Class → ℂ} (i : Integrable f primes) :
    HasSum (fun p : Place => (Real.log (pnorm p) / pnorm p) • f (primeClass p))
      (∫ u, f u ∂primes) :=
  (hasSum_integral_measure i).congr_fun fun p => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]

theorem primes_apply {S : Set Class} {y : ℝ} (h : ∀ u ∈ S, pos u ≤ y) :
    primes S = .ofReal (primeMass {p : Place | primeClass p ∈ S}) := by
  have f : {p : Place | primeClass p ∈ S}.Finite :=
    (finite_log_le y).subset fun p m => by simpa using h _ m
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ f,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, primes,
    Measure.sum_apply_of_countable, tsum_eq_sum (s := f.toFinset) (by simp +contextual)]
  exact Finset.sum_congr rfl (by simp +contextual)

theorem tame_primes : Tame primes pos := by
  refine ⟨by unfold primes; infer_instance, continuous_pos.measurable,
    Measure.ae_sum_iff.2 fun p => Measure.ae_smul_measure (by simp [Real.log_natCast_nonneg]) _,
    .ofReal (Real.log 4 * Real.exp 1), by simp, fun a => ?_⟩
  have f : {p : Place | primeClass p ∈ pos ⁻¹' Icc a (a + 1)}.Finite :=
    (finite_log_le (a + 1)).subset fun p m => by simpa using m.2
  have b (p) (m : p ∈ f.toFinset) : Real.log (pnorm p) ∈ Icc a (a + 1) :=
    pos_primeClass p ▸ f.mem_toFinset.1 m
  rw [primes_apply fun _ m => m.2, primeMass, finsum_mem_eq_finite_toFinset_sum _ f]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (∑ p ∈ f.toFinset, Real.log (pnorm p)) / Real.exp a := by
        rw [Finset.sum_div]
        gcongr with p m
        exact (Real.le_log_iff_exp_le (mod_cast p.2.pos)).1 (b p m).1
    _ ≤ _ := by
        grw [sum_log_pnorm_le (Real.exp_nonneg _) fun p m => Real.le_exp_of_log_le (b p m).2,
          Real.exp_add]
        exact le_of_eq (by field_simp)

theorem tame_half : Tame half pos :=
  ⟨by unfold half; infer_instance, continuous_pos.measurable,
    ae_restrict_of_forall_mem (continuous_pos.measurable measurableSet_Ioi) fun _ h => (mem_Ioi.1 h).le,
    1, by simp, fun a =>
    (Measure.restrict_apply_le ..).trans
      (by simp [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Icc])⟩

end GaussianFoundations.HeckeCharacters₂