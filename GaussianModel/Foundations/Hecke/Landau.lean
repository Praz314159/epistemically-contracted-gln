import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory

def Residues (F r : ℂ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ, (∀ s, 1 < s.re → G s = F s) ∧
    ∀ ρ, 1 / 2 < ρ.re → ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = r ρ ∧ G =ᶠ[𝓝[≠] ρ] fun s => B s / (s - ρ)

theorem eventually_re {β : ℝ} {ρ : ℂ} (h : β < ρ.re) : ∀ᶠ s in 𝓝 ρ, β < s.re :=
  continuous_re.continuousAt.eventually (lt_mem_nhds h)

theorem eq_of_punctured {F G : ℂ → ℂ} {s} (f : ContinuousAt F s) (g : ContinuousAt G s)
    (e : F =ᶠ[𝓝[≠] s] G) : F s = G s :=
  ((f.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE g).1 e).eq_of_nhds

theorem eventually_punctured {P : ℂ → Prop} {ρ : ℂ} (h : ∀ᶠ s in 𝓝[≠] ρ, P s) :
    ∀ᶠ s in 𝓝 ρ, ∀ᶠ w in 𝓝[≠] s, P w := by
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_nhdsNE_eventually_nhds_iff.2 h)] with s k
  obtain rfl | n := eq_or_ne s ρ
  exacts [h, nhdsWithin_le_nhds (k n)]

namespace Residues
variable {F F' H r r' : ℂ → ℂ} {β : ℝ} {ρ : ℂ}

theorem congr (h : Residues F r) (e : ∀ s, 1 < s.re → F s = F' s)
    (k : ∀ ρ, 1 / 2 < ρ.re → r ρ = r' ρ) : Residues F' r' :=
  h.imp fun _ h => ⟨fun s l => (h.1 s l).trans (e s l), fun ρ l => k ρ l ▸ h.2 ρ l⟩

theorem of_analytic (h : ∀ s, 1 / 2 < s.re → AnalyticAt ℂ F s) : Residues F fun _ => 0 :=
  ⟨F, by simp, fun ρ l => ⟨fun s => (s - ρ) * F s, .mul (by fun_prop) (h ρ l), by simp,
    eventually_nhdsWithin_of_forall fun s n => (mul_div_cancel_left₀ _ (sub_ne_zero.2 n)).symm⟩⟩

theorem add : Residues F r → Residues F' r' → Residues (fun s => F s + F' s) fun s => r s + r' s
  | ⟨G, e, h⟩, ⟨G', e', h'⟩ => ⟨G + G', fun s l => by simp [e s l, e' s l], fun ρ l => by
    obtain ⟨B, a, b, c⟩ := h ρ l
    obtain ⟨B', a', b', c'⟩ := h' ρ l
    exact ⟨B + B', a.add a', by simp [b, b'], (c.add c').trans (.of_forall (by simp [add_div]))⟩⟩

theorem mul (an : ∀ s, AnalyticAt ℂ H s) :
    Residues F r → Residues (fun s => H s * F s) fun s => H s * r s
  | ⟨G, e, h⟩ => ⟨H * G, fun s l => by simp [e s l], fun ρ l =>
    have ⟨B, a, b, c⟩ := h ρ l
    ⟨H * B, (an ρ).mul a, by simp [b], c.mono fun s k => by simp [k, mul_div_assoc]⟩⟩

theorem const_mul (h : Residues F r) (c : ℂ) :
    Residues (fun s => c * F s) fun s => c * r s :=
  h.mul fun _ => analyticAt_const

theorem sub (h : Residues F r) (k : Residues F' r') :
    Residues (fun s => F s - F' s) fun s => r s - r' s := by
  simpa [sub_eq_add_neg] using h.add (k.const_mul (-1))

theorem pole (a : ℂ) : Residues (fun s => (s - a)⁻¹) fun s => if s = a then 1 else 0 :=
  ⟨_, fun _ _ => rfl, fun ρ _ => by
    obtain rfl | n := eq_or_ne ρ a
    · exact ⟨1, analyticAt_const, by simp, by simp⟩
    exact ⟨fun s => (s - ρ) * (s - a)⁻¹, .mul (by fun_prop) (.inv (by fun_prop) (sub_ne_zero.2 n)),
      by simp [n], eventually_nhdsWithin_of_forall fun s n =>
        (mul_div_cancel_left₀ _ (sub_ne_zero.2 n)).symm⟩⟩

theorem _root_.GaussianFoundations.HeckeCharacters₂.logDeriv_local
    (d : AnalyticAt ℂ F ρ) (ne : analyticOrderAt F ρ ≠ ⊤) :
    ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = (analyticOrderNatAt F ρ : ℂ) ∧
      logDeriv F =ᶠ[𝓝[≠] ρ] fun s => B s / (s - ρ) := by
  obtain ⟨g, a, z, e⟩ := d.analyticOrderAt_ne_top.1 ne
  refine ⟨fun s => analyticOrderNatAt F ρ + (s - ρ) * (deriv g s / g s),
    .add analyticAt_const (.mul (by fun_prop) (a.deriv.div a z)), by simp,
    eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [logDeriv_congr_nhds e, a.eventually_analyticAt, a.continuousAt.eventually_ne z]
    with s e a z n
  have n : s - ρ ≠ 0 := sub_ne_zero.2 n
  simp only [e, smul_eq_mul]
  rw [logDeriv_fun_mul (f := fun w => (w - ρ) ^ analyticOrderNatAt F ρ) s (pow_ne_zero _ n) z
      (by fun_prop) a.differentiableAt,
    logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply]
  field_simp

theorem logDeriv (d : Differentiable ℂ F) (ne : ∀ s, analyticOrderAt F s ≠ ⊤) :
    Residues (logDeriv F) fun s => analyticOrderNatAt F s :=
  ⟨_, fun _ _ => rfl, fun ρ _ => logDeriv_local (d.analyticAt ρ) (ne ρ)⟩

theorem exists_local (h : Residues F r) (half : 1 / 2 ≤ β)
    (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (l : 1 / 2 < ρ.re) :
    ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = r ρ ∧ ∀ᶠ s in 𝓝 ρ, β < s.re → (s - ρ) * F s = B s := by
  obtain ⟨G, e, h⟩ := h
  have me : MeromorphicOn (F - G) {s | β < s.re} := fun s l =>
    have ⟨B, a, _, c⟩ := h s (half.trans_lt l)
    (an s l).meromorphicAt.sub ((a.meromorphicAt.fun_div (by fun_prop)).congr c.symm)
  obtain ⟨B, a, b, c⟩ := h ρ l
  refine ⟨B, a, b, ?_⟩
  filter_upwards [a.eventually_analyticAt, eventually_punctured (c.and self_mem_nhdsWithin)]
    with s a c l
  obtain ⟨x, lt⟩ := exists_gt (max β 1)
  rw [max_lt_iff] at lt
  have : meromorphicOrderAt (F - G) s = ⊤ := by_contra fun n =>
    me.meromorphicOrderAt_ne_top_of_isPreconnected (y := x)
      (convex_halfSpace_re_gt _).isPreconnected l lt.1 n
      (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds
        ((eventually_re (ρ := x) lt.2).mono fun s l => sub_eq_zero.2 (e s l).symm)))
  refine eq_of_punctured (F := fun s => (s - ρ) * F s) (.mul (by fun_prop) (an s l).continuousAt)
    a.continuousAt ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 this, c] with w x y
  rw [sub_eq_zero.1 x, y.1, mul_div_cancel₀ _ (sub_ne_zero.2 y.2)]

theorem eq_zero (h : Residues F r) (half : 1 / 2 ≤ β)
    (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (l : β < ρ.re) : r ρ = 0 := by
  obtain ⟨B, -, b, c⟩ := h.exists_local half an (half.trans_lt l)
  simp [← b, ← c.self_of_nhds l]

theorem _root_.GaussianFoundations.HeckeCharacters₂.analyticAt_dslope (a : AnalyticAt ℂ F ρ) :
    AnalyticAt ℂ (dslope F ρ) ρ :=
  a.elim fun _ h => ⟨_, h.has_fpower_series_dslope_fslope⟩

end Residues

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (F : Ω → ℂ) (β : ℝ)

def laplace (s : ℂ) : ℂ := ∫ z, exp (-s * X z) * F z ∂μ

def Converges : Prop := ∀ s : ℂ, β < s.re → Integrable (fun z => exp (-s * X z) * F z) μ

variable {μ X F β} {s : ℂ}

theorem integrable_of_hasSum {ι E : Type*} [Countable ι] [NormedAddCommGroup E] {f : ι → Ω → E} {g : Ω → E}
    (i : ∀ n, Integrable (f n) μ) (sum : Summable fun n => ∫ z, ‖f n z‖ ∂μ) (h : ∀ z, HasSum (f · z) (g z)) : Integrable g μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun T : Finset ι => T.aestronglyMeasurable_fun_sum fun n _ => (i n).1)
    (.of_forall h), (lintegral_mono fun z => (h z).tsum_eq ▸ enorm_tsum_le_tsum_enorm).trans_lt ?_⟩
  rw [lintegral_tsum fun n => (i n).1.enorm]
  simpa only [ofReal_integral_norm_eq_lintegral_enorm (i _)] using sum.tsum_ofReal_lt_top

theorem re_integral_pos [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {f : Ω → ℝ} {w : Ω → ℂ} (c : Continuous f) (k : HasCompactSupport f) (p : 0 ≤ f) (n : f ≠ 0) (d : Continuous w)
    (h : ∀ z, f z ≠ 0 → 0 < (w z).re) : 0 < (∫ z, w z * f z ∂μ).re := by
  obtain ⟨z, n⟩ := Function.ne_iff.1 n
  refine lt_of_lt_of_eq ?_ (integral_re (f := fun z => w z * f z)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left ofReal_zero).mul_left))
  simp only [RCLike.re_to_complex, re_mul_ofReal]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop) k.mul_left (fun u => ?_) (mul_ne_zero (h z n).ne' n)
  by_cases e : f u = 0
  exacts [by simp [e], mul_nonneg (h u e).le (p u)]

theorem laplace_ofReal (R : Ω → ℝ) (σ : ℝ) : laplace μ X (R ·) σ = (∫ z, Real.exp (-σ * X z) * R z ∂μ : ℝ) := by
  simp [laplace, ← integral_complex_ofReal]

variable (m : Measurable X)
include m

theorem Converges.deriv (h : Converges μ X F β) : Converges μ X (fun z => -X z * F z) β := fun s l => by
  obtain ⟨δ, p, lt⟩ := exists_between (sub_pos.2 l)
  refine (((h (s - δ) (by simp; linarith)).norm.add (h (s + δ) (by simp; linarith)).norm).const_mul δ⁻¹).mono' ?_ (.of_forall fun z => ?_)
  · simp only [mul_left_comm (exp _)]; exact .mul (by fun_prop) (h s l).1
  have : δ * |X z| ≤ Real.exp (δ * X z) + Real.exp (-(δ * X z)) := by
    obtain e | e := abs_choice (X z) <;> rw [e] <;>
      linarith [Real.add_one_le_exp (δ * X z), Real.add_one_le_exp (-(δ * X z)), Real.exp_pos (δ * X z), Real.exp_pos (-(δ * X z))]
  rw [le_inv_mul_iff₀ p]
  convert mul_le_mul_of_nonneg_right this (norm_nonneg (exp (-s * X z) * F z)) using 1 <;>
    simp [norm_exp, sub_eq_add_neg, add_mul, Real.exp_add] <;> ring

theorem Converges.hasDerivAt (h : Converges μ X F β) (l : β < s.re) :
    HasDerivAt (laplace μ X F) (laplace μ X (fun z => -X z * F z) s) s := by
  obtain ⟨δ, p, lt⟩ := exists_between (sub_pos.2 l)
  have k := h.deriv m
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s z => exp (-s * X z) * (-X z * F z)) (Metric.ball_mem_nhds s p)
    ((eventually_re l).mono fun s l => (h s l).1) (h s l) (k s l).1 (.of_forall fun z w b => ?_)
    ((k (s - δ) (by simp; linarith)).norm.add (k (s + δ) (by simp; linarith)).norm) (.of_forall fun z w _ => ?_)).2
  · have b := abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 b))
    simp only [Pi.add_apply, norm_mul (exp _), ← add_mul, norm_exp, re_mul_ofReal, neg_re, sub_re, add_re, ofReal_re] at b ⊢
    gcongr
    obtain c | c := le_total 0 (X z)
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _)
    · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 (by nlinarith))
  · exact (((hasDerivAt_neg w).mul_const (X z : ℂ)).cexp.mul_const (F z)).congr_deriv (by ring)

theorem Converges.analyticAt (h : Converges μ X F β) (s : ℂ) (l : β < s.re) : AnalyticAt ℂ (laplace μ X F) s :=
  analyticAt_iff_eventually_differentiableAt.2 ((eventually_re l).mono fun _ l => (h.hasDerivAt m l).differentiableAt)

theorem Converges.iterate (h : Converges μ X F β) (n : ℕ) : Converges μ X (fun z => (-X z) ^ n * F z) β ∧
    ∀ s, β < s.re → iteratedDeriv n (laplace μ X F) s = laplace μ X (fun z => (-X z) ^ n * F z) s := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simp only [pow_succ', mul_assoc, iteratedDeriv_succ]
    exact ⟨ih.1.deriv m, fun s l => ((ih.1.hasDerivAt m l).congr_of_eventuallyEq ((eventually_re l).mono ih.2)).deriv⟩

variable {R : Ω → ℝ} (X₀ : ∀ᵐ z ∂μ, 0 ≤ X z) (R₀ : ∀ z, 0 ≤ R z)
include X₀ R₀

theorem landau (h : Converges μ X (R ·) β) {A : ℂ → ℂ} (a : AnalyticAt ℂ A β)
    (e : ∀ᶠ s in 𝓝 (β : ℂ), β < s.re → A s = laplace μ X (R ·) s) : ∃ γ < β, Converges μ X (R ·) γ := by
  obtain ⟨δ, p, b⟩ := Metric.eventually_nhds_iff.1 (a.eventually_analyticAt.and e.eventually_nhds)
  have l : β < ((β + δ / 4 : ℝ) : ℂ).re := by simpa
  have d : dist ((β + δ / 4 : ℝ) : ℂ) β = δ / 4 := by simp [p.le]
  have T := (hasSum_taylorSeries_on_ball (f := A) (c := (β + δ / 4 : ℝ)) (r := 3 * δ / 4) (z := (β + δ / 4 : ℝ) - δ / 2)
    (fun s k => (b (by linarith [dist_triangle s (β + δ / 4 : ℝ) β, Metric.mem_ball.1 k])).1.differentiableWithinAt)
    (by simp [abs_of_pos p]; linarith)).summable
  have E : A =ᶠ[𝓝 ((β + δ / 4 : ℝ) : ℂ)] laplace μ X (R ·) := (eventually_re l).mp (b (by linarith)).2
  let f (n : ℕ) (z) : ℝ := (δ / 2 * X z) ^ n / n.factorial * (Real.exp (-(β + δ / 4) * X z) * R z)
  have eq (n z) : (f n z : ℂ) = (n.factorial : ℂ)⁻¹ * ((-(δ / 2)) ^ n * (exp (-(β + δ / 4 : ℝ) * X z) * ((-X z) ^ n * R z))) := by
    simp only [f]; rw [← neg_mul_neg (δ / 2), mul_pow]; push_cast; ring
  have i (n) : Integrable (fun z => (f n z : ℂ)) μ := by
    simp only [eq]; exact (((h.iterate m n).1 _ l).const_mul _).const_mul _
  have sum : Summable fun n => ((∫ z, ‖f n z‖ ∂μ : ℝ) : ℂ) := T.congr fun n => by
    rw [integral_congr_ae (g := f n) (X₀.mono fun z k => Real.norm_of_nonneg (by have := R₀ z; positivity)), ← integral_complex_ofReal,
      E.iteratedDeriv_eq, (h.iterate m n).2 _ l]
    simp only [eq, integral_const_mul, sub_sub_cancel_left, laplace, smul_eq_mul]
  have H (z) : HasSum (f · z) _ := (NormedSpace.expSeries_div_hasSum_exp (δ / 2 * X z)).mul_right (Real.exp (-(β + δ / 4) * X z) * R z)
  have i := integrable_of_hasSum (fun n => by simpa using (i n).re) (summable_ofReal.1 sum) H
  refine ⟨β - δ / 4, by linarith, fun s k => i.mono' ?_ (X₀.mono fun z c => ?_)⟩
  · refine (AEStronglyMeasurable.mul (f := fun z => exp (((β + δ / 4 : ℝ) - s) * X z)) (by fun_prop) (h _ l).1).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply, ← mul_assoc, ← exp_add]; ring_nf
  · rw [norm_mul, Complex.norm_of_nonneg (R₀ z), norm_exp, ← Real.exp_eq_exp_ℝ, ← mul_assoc, ← Real.exp_add, re_mul_ofReal, neg_re]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (R₀ z)

theorem Residues.converges {r : ℂ → ℂ} (h : Residues (laplace μ X (R ·)) r) (c : Converges μ X (R ·) 1) (half : 1 / 2 ≤ β)
    (z : ∀ σ > β, r σ = 0) : Converges μ X (R ·) β := fun s l => by
  by_contra n
  let S := {γ | Converges μ X (R ·) γ}
  have low : s.re ∈ lowerBounds S := fun γ k => not_lt.1 fun l => n (k s l)
  have lt : β < sInf S := l.trans_le (le_csInf ⟨1, c⟩ low)
  have k : Converges μ X (R ·) (sInf S) := fun w l => (exists_lt_of_csInf_lt (s := S) ⟨1, c⟩ l).elim fun _ k => k.1 w k.2
  obtain ⟨B, a, b, e⟩ := h.exists_local (ρ := (sInf S : ℝ)) (half.trans lt.le) (k.analyticAt m) (half.trans_lt lt)
  obtain ⟨γ, x, y⟩ := landau m X₀ R₀ k (analyticAt_dslope a) (e.mono fun w e l => by
    have n : w ≠ (sInf S : ℝ) := fun e => l.ne' (congrArg re e)
    rw [dslope_of_ne _ n, slope_def_field, b, z _ lt, sub_zero, ← e l, mul_div_cancel_left₀ _ (sub_ne_zero.2 n)])
  exact x.not_ge (csInf_le ⟨_, low⟩ y)

end GaussianFoundations.HeckeCharacters₂
