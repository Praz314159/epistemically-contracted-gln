import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import GaussianModel.Foundations.Hecke.Defs
import GaussianModel.Foundations.Hecke.WienerIkehara

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Ideles Filter Topology MeasureTheory Set

variable {K : Type} [Field K] [NumberField K]

instance : Countable (DegOne K) :=
  countable_univ_iff.1 <|
    (countable_iUnion fun n : ℕ => (finite_pnorm_le K n).countable).mono
      fun v _ => mem_iUnion.2 ⟨pnorm v.1, le_refl (_ : ℝ)⟩

variable (K) in
def primes : Measure (Class K) :=
  .sum fun v : DegOne K =>
    ENNReal.ofReal (Real.log (pnorm v.1) / pnorm v.1) • .dirac (primeClass v.1)

variable (K) in
def half : Measure (Class K) :=
  volume.restrict (pos ⁻¹' Ioi 0)

theorem primeMass_nonneg (S : Set (DegOne K)) : 0 ≤ primeMass S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity

theorem ideal_span_nat_absNorm (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)),
    Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

theorem asIdeal_eq_span_natGenerator (v : Place ℚ) :
    v.asIdeal = Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : 𝓞 ℚ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h : v.asIdeal.map (e : 𝓞 ℚ →+* ℤ) =
      Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} :=
    (Rat.HeightOneSpectrum.span_natGenerator v).symm
  have h2 := congrArg (Ideal.map (e.symm : ℤ →+* 𝓞 ℚ)) h
  rw [Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id, Ideal.map_span, Set.image_singleton] at h2
  simpa using h2

theorem pnorm_eq_natGenerator (v : Place ℚ) : pnorm v = Rat.HeightOneSpectrum.natGenerator v := by
  rw [pnorm, asIdeal_eq_span_natGenerator, ideal_span_nat_absNorm]

theorem prime_pnorm (v : Place ℚ) : (pnorm v).Prime :=
  pnorm_eq_natGenerator v ▸ Rat.HeightOneSpectrum.prime_natGenerator v

theorem pnorm_rat_injective : Function.Injective (pnorm (K := ℚ)) := by
  intro v w h
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  refine Subtype.ext ?_
  change Rat.HeightOneSpectrum.natGenerator v = Rat.HeightOneSpectrum.natGenerator w
  rwa [← pnorm_eq_natGenerator, ← pnorm_eq_natGenerator]

def placeOfPrime (p : ℕ) (hp : p.Prime) : Place ℚ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

@[simp]
theorem pnorm_placeOfPrime {p : ℕ} (hp : p.Prime) : pnorm (placeOfPrime p hp) = p := by
  rw [pnorm_eq_natGenerator]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

@[simp]
theorem placeOfPrime_pnorm (v : Place ℚ) : placeOfPrime (pnorm v) (prime_pnorm v) = v :=
  pnorm_rat_injective (pnorm_placeOfPrime (prime_pnorm v))

theorem sum_log_pnorm_le {x : ℝ} (p : 0 ≤ x) {T : Finset (DegOne ℚ)}
    (h : ∀ v ∈ T, (pnorm v.1 : ℝ) ≤ x) :
    ∑ v ∈ T, Real.log (pnorm v.1) ≤ Real.log 4 * x := by
  grw [← Chebyshev.theta_le_log4_mul_x p, Chebyshev.theta]
  rw [← Finset.sum_image (f := fun n : ℕ => Real.log n)
    (g := fun v : DegOne ℚ => pnorm v.1)
    (fun v _ w _ e => Subtype.ext (pnorm_rat_injective e))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.log_natCast_nonneg _)
  intro q hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
  exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨v.2.pos, Nat.le_floor (h v hv)⟩, v.2⟩

variable [Facts K]

theorem integral_primes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : Class K → E) :
    ∫ u, f u ∂primes K = ∑' v : DegOne K, (Real.log (pnorm v.1) / pnorm v.1) • f (primeClass v.1) :=
  (integral_sum_dirac (by simp)).trans
    (tsum_congr fun v => by rw [ENNReal.toReal_ofReal (by positivity)])

theorem hasSum_primes {f : Class K → ℂ} (i : Integrable f (primes K)) :
    HasSum (fun v : DegOne K => (Real.log (pnorm v.1) / pnorm v.1) • f (primeClass v.1))
      (∫ u, f u ∂primes K) :=
  (hasSum_integral_measure i).congr_fun fun v => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]

theorem primes_apply {S : Set (Class K)} {y : ℝ} (h : ∀ u ∈ S, pos u ≤ y) :
    primes K S = .ofReal (primeMass {v : DegOne K | primeClass v.1 ∈ S}) := by
  have f : {v : DegOne K | primeClass v.1 ∈ S}.Finite :=
    (finite_log_le K y).subset fun v m => by simpa using h _ m
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ f,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, primes,
    Measure.sum_apply_of_countable, tsum_eq_sum (s := f.toFinset) (by simp +contextual)]
  exact Finset.sum_congr rfl (by simp +contextual)

theorem tame_primes [Facts ℚ] : Tame (primes ℚ) pos := by
  refine ⟨by unfold primes; infer_instance, continuous_pos.measurable,
    Measure.ae_sum_iff.2 fun v => Measure.ae_smul_measure (by simp [Real.log_natCast_nonneg]) _,
    .ofReal (Real.log 4 * Real.exp 1), by simp, fun a => ?_⟩
  have f : {v : DegOne ℚ | primeClass v.1 ∈ pos ⁻¹' Icc a (a + 1)}.Finite :=
    (finite_log_le ℚ (a + 1)).subset fun v m => by simpa using m.2
  have b (v) (m : v ∈ f.toFinset) : Real.log (pnorm v.1) ∈ Icc a (a + 1) :=
    pos_primeClass v.1 ▸ f.mem_toFinset.1 m
  rw [primes_apply fun _ m => m.2, primeMass, finsum_mem_eq_finite_toFinset_sum _ f]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (∑ v ∈ f.toFinset, Real.log (pnorm v.1)) / Real.exp a := by
        rw [Finset.sum_div]
        gcongr with v m
        exact (Real.le_log_iff_exp_le (mod_cast v.2.pos)).1 (b v m).1
    _ ≤ _ := by
        grw [sum_log_pnorm_le (Real.exp_nonneg _) fun v m => Real.le_exp_of_log_le (b v m).2,
          Real.exp_add]
        exact le_of_eq (by field_simp)

theorem tame_half (K : Type) [Field K] [NumberField K] [Facts K] : Tame (half K) pos :=
  ⟨by unfold half; infer_instance, continuous_pos.measurable,
    ae_restrict_of_forall_mem (continuous_pos.measurable measurableSet_Ioi) fun _ h => (mem_Ioi.1 h).le,
    1, by simp, fun a =>
    (Measure.restrict_apply_le ..).trans
      (by simp [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Icc])⟩

end GaussianFoundations.HeckeCharacters₂
