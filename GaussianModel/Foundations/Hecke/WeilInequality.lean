import GaussianModel.Foundations.Hecke.LaplaceTransforms

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set Complex

variable (f : Class ℚ → ℝ) (C : ℝ) {s : ℂ}

def primeSum (z : Class ℚ) : ℝ :=
  ∑' v : DegOne ℚ, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)

def slack (z : Class ℚ) : ℝ :=
  Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2) - primeSum f z

def mellinTransform (s : ℂ) : ℂ :=
  ∫ u, exp (s * pos u) * f u

structure Bounds : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg : 0 ≤ f
  ne_zero : f ≠ 0
  small (u) : f u ≠ 0 → pos u < Real.log 2
  slack (z) : 0 ≤ slack f C z

variable {f C}

theorem hasSum_primeSum (k : HasCompactSupport f) (z) :
    HasSum (fun v : DegOne ℚ => Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹))
      (primeSum f z) :=
  (summable_of_hasFiniteSupport
    ((finite_support k z).subset fun _ h => right_ne_zero_of_mul h)).hasSum

theorem _root_.GaussianFoundations.WeilBound.exists_bounds (W : WeilBound ℚ) {P : ℝ → Prop}
    (near : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∃ f C, Bounds f C ∧ ∀ u, f u ≠ 0 → P (pos u) := by
  obtain ⟨ε, p, near⟩ :=
    Metric.eventually_nhds_iff.1 (near.and (eventually_lt_nhds (Real.log_pos one_lt_two)))
  obtain ⟨f, c, k, f₀, n, small, C, y, le⟩ := W 1 ε p
  have near (u h) := @near (pos u) (by simpa [Real.dist_eq] using (small u h).2)
  obtain ⟨B, b⟩ := c.bddAbove_range_of_hasCompactSupport k
  have B₀ : 0 ≤ B := (f₀ 1).trans (b ⟨1, rfl⟩)
  let T := (finite_log_le ℚ (y + ε)).toFinset
  let A := ∑ v ∈ T, Real.log (pnorm v.1) * B
  refine ⟨f, max C A, ⟨c, k, f₀, n, fun u h => (near u h).2, fun z => sub_nonneg.2 ?_⟩,
    fun u h => (near u h).1⟩
  obtain l | l := le_total y (pos z)
  · grw [← le_max_left]
    exact le z l
  refine le_add_of_nonneg_of_le
    (mul_nonneg (Real.exp_nonneg _)
      (integral_nonneg fun u => mul_nonneg (Real.exp_nonneg _) (f₀ u))) ?_
  grw [← le_max_right, primeSum, tsum_eq_sum' (s := T) fun v n => ?_, Finset.sum_mul]
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases e : f (primeClass v.1 * z⁻¹) = 0
    · rw [e, mul_zero]
      positivity
    have : Real.log 2 ≤ Real.log (pnorm v.1) := by
      gcongr
      exact mod_cast v.2.two_le
    have lt := (near _ e).2
    simp only [pos_mul, pos_primeClass, pos_inv] at lt
    grw [b ⟨_, rfl⟩, ← Real.one_le_exp (by linarith), mul_one]
  have := (abs_lt.1 (small _ (right_ne_zero_of_mul n)).2).2
  simp [T] at this ⊢
  linarith

theorem mellinTransform_ofReal (σ : ℝ) :
    mellinTransform f σ = (∫ u, Real.exp (σ * pos u) * f u : ℝ) := by
  simp [mellinTransform, ← integral_complex_ofReal]

variable [Facts ℚ]

namespace Bounds
variable (h : Bounds f C)
include h

theorem integrable {w : Class ℚ → ℂ} (c : Continuous w) : Integrable fun u => w u * f u :=
  (c.mul (continuous_ofReal.comp h.continuous)).integrable_of_hasCompactSupport
    (h.compact.comp_left ofReal_zero).mul_left

theorem analyticAt_mellin (s) : AnalyticAt ℂ (mellinTransform f) s := by
  have : Converges volume (-pos ·) (fun u => (f u : ℂ)) (s.re - 1) := fun s _ =>
    h.integrable (by fun_prop)
  exact (this.analyticAt (by fun_prop) s (by simp)).congr
    (.of_forall fun s => by simp [mellinTransform, laplace])

theorem re_mellin_pos (p : ∀ u, f u ≠ 0 → 0 < (exp (s * pos u)).re) :
    0 < (mellinTransform f s).re :=
  re_integral_pos h.continuous h.compact h.nonneg h.ne_zero (by fun_prop) p

theorem laplace_primeSum (l : 1 < s.re) :
    Integrable (fun z => exp (-s * pos z) * primeSum f z) (half ℚ) ∧
    laplace (half ℚ) pos (fun z => (primeSum f z : ℂ)) s =
      mellinTransform f s * laplace (primes ℚ) pos (fun _ => (1 : ℂ)) (s - 1) := by
  let g (u) : ℂ := exp (s * pos u) * f u
  let c (v : DegOne ℚ) : ℂ := Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1))
  have ig : Integrable g := h.integrable (by fun_prop)
  have iv (v : DegOne ℚ) := (ig.comp_div_left (primeClass v.1)).const_mul (c v)
  have hL : HasSum c (laplace (primes ℚ) pos (fun _ => (1 : ℂ)) (s - 1)) := by
    simpa [c] using hasSum_laplace 1 l
  have sum : Summable fun v => ∫ z, ‖c v * g (primeClass v.1 / z)‖ := by
    simp only [norm_mul (c _), integral_const_mul, integral_div_left_eq_self (‖g ·‖)]
    exact hL.summable.norm.mul_right _
  have H (z) : HasSum (fun v => c v * g (primeClass v.1 / z)) (exp (-s * pos z) * primeSum f z) :=
    ((hasSum_ofReal.2 (hasSum_primeSum h.compact z)).mul_left (exp (-s * pos z))).congr_fun fun v => by
      simp only [c, g, ← div_eq_mul_inv, pos_div, pos_primeClass, ofReal_sub, ofReal_mul, mul_sub,
        exp_sub, neg_mul, exp_neg]
      field_simp
  refine ⟨(integrable_of_hasSum iv sum H).restrict, ?_⟩
  have hI := hasSum_integral_of_summable_integral_norm iv sum
  simp only [(H _).tsum_eq, integral_const_mul, integral_div_left_eq_self g] at hI
  rw [laplace, half, setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => ?_, mul_comm]
  · exact hI.unique (hL.mul_right _)
  suffices ∀ v : DegOne ℚ, f (primeClass v.1 * z⁻¹) = 0 by simp [primeSum, this]
  refine fun v => by_contra fun e => ?_
  have : Real.log 2 ≤ Real.log (pnorm v.1) := by
    gcongr
    exact mod_cast v.2.two_le
  have lt := h.small _ e
  simp at lt n
  linarith

theorem residues :
    Converges (half ℚ) pos (fun z => (HeckeCharacters₂.slack f C z : ℂ)) 1 ∧
    Residues (laplace (half ℚ) pos fun z => (HeckeCharacters₂.slack f C z : ℂ)) fun s =>
      mellinTransform f 1 * (if s = 1 then 1 else 0) -
        mellinTransform f s * ((if s = 1 then 1 else 0) - analyticOrderNatAt zetaCleared s) := by
  have e (s : ℂ) (z) :
      exp (-s * pos z) * (HeckeCharacters₂.slack f C z : ℂ) =
        mellinTransform f 1 * (exp (-(s - 1) * pos z) * (1 : ℂ)) +
          C * (exp (-(s - 1 / 2) * pos z) * (1 : ℂ)) -
          exp (-s * pos z) * primeSum f z := by
    have hm := mellinTransform_ofReal (f := f) 1
    simp only [ofReal_one, one_mul] at hm
    simp only [hm, HeckeCharacters₂.slack, neg_sub', sub_neg_eq_add, add_mul, exp_add]
    push_cast
    ring_nf
  have a (s : ℂ) (l : 1 < s.re) :=
    (((tame_half ℚ).converges_char 1 (s - 1) (by simpa)).const_mul (mellinTransform f 1))
  have b (s : ℂ) (l : 1 < s.re) :=
    (((tame_half ℚ).converges_char 1 (s - 1 / 2) (by simp; linarith)).const_mul (C : ℂ))
  have a' (s : ℂ) (l : 1 < s.re) :
      Integrable (fun z => mellinTransform f 1 * (exp (-(s - 1) * pos z) * (1 : ℂ))) (half ℚ) := by
    simpa using a s l
  have b' (s : ℂ) (l : 1 < s.re) :
      Integrable (fun z => (C : ℂ) * (exp (-(s - 1 / 2) * pos z) * (1 : ℂ))) (half ℚ) := by
    simpa using b s l
  refine ⟨fun s l => by simp only [e]; exact ((a' s l).add (b' s l)).sub (h.laplace_primeSum l).1,
    ((((residues_half_one (c := 1) le_rfl).const_mul (mellinTransform f 1)).add
      ((residues_half_one (c := 1 / 2) (by norm_num)).const_mul C)).sub
      (residues_primes_one.mul h.analyticAt_mellin)).congr (fun s l => ?_) fun s l => ?_⟩
  · rw [← (h.laplace_primeSum l).2]
    simp only [laplace, e]
    rw [integral_sub ((a' s l).fun_add (b' s l)) (h.laplace_primeSum l).1,
      integral_add (a' s l) (b' s l), integral_const_mul, integral_const_mul]
  have hne : s ≠ (1 / 2 : ℂ) := fun h => by
    have := congrArg Complex.re h
    norm_num at this
    linarith
  rw [if_neg hne]
  simp

theorem converges (hreal : ∀ σ ∈ Ioo (1 / 2 : ℝ) 1, zetaCleared σ ≠ 0) :
    Converges (half ℚ) pos (fun z => (HeckeCharacters₂.slack f C z : ℂ)) (1 / 2) := by
  obtain ⟨c, r⟩ := h.residues
  refine r.converges continuous_pos.measurable (tame_half ℚ).nonneg h.slack c le_rfl fun σ l => ?_
  have hz : zetaCleared σ ≠ 0 := by
    rcases lt_trichotomy σ 1 with hlt | rfl | hgt
    · exact hreal σ ⟨l, hlt⟩
    · simp [zetaCleared, DirichletCharacter.LFunctionTrivChar₁]
    · have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast hgt.ne'
      rw [zetaCleared_eq hne]
      exact mul_ne_zero (sub_ne_zero.2 hne) (riemannZeta_ne_zero_of_one_le_re (by simpa using hgt.le))
  have hord : analyticOrderNatAt zetaCleared σ = 0 := analyticOrderNatAt_zetaCleared_eq_zero.2 hz
  rw [hord]
  by_cases h1 : (σ : ℂ) = 1
  · simp [h1]
  · simp [h1]

end Bounds

theorem _root_.GaussianFoundations.WeilBound.zetaCleared_ne_zero (W : WeilBound ℚ)
    (hreal : ∀ σ ∈ Ioo (1 / 2 : ℝ) 1, zetaCleared σ ≠ 0) {s : ℂ}
    (l : 1 / 2 < s.re) (u : s.re < 1) : zetaCleared s ≠ 0 := by
  have c : ContinuousAt (fun x : ℝ => (exp (s * x)).re) 0 := by fun_prop
  obtain ⟨f, C, h, p⟩ := W.exists_bounds (c.eventually_const_lt (u := 0) (by simp))
  have hzero := h.residues.2.eq_zero le_rfl
    ((h.converges hreal).analyticAt continuous_pos.measurable) l
  have hne : s ≠ 1 := fun e => u.ne (by simp [e])
  have hm0 : mellinTransform f s ≠ 0 := ne_zero_of_re_pos (h.re_mellin_pos p)
  simp only [hne, ↓reduceIte, mul_zero, zero_sub, mul_neg, sub_neg_eq_add, zero_add] at hzero
  have hord : (analyticOrderNatAt zetaCleared s : ℂ) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left hm0
  exact analyticOrderNatAt_zetaCleared_eq_zero.1 (Nat.cast_eq_zero.1 hord)

end GaussianFoundations.HeckeCharacters₂
