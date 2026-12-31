import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

noncomputable section
namespace GaussianFoundations
open Filter Topology MeasureTheory Measure Set Metric
open scoped Pointwise

structure Flow : Type 1 where
  carrier : Type
  [group : Group carrier]
  [metric : MetricSpace carrier]
  [proper : ProperSpace carrier]
  [left : IsIsometricSMul carrier carrier]
  [right : IsIsometricSMul carrierᵐᵒᵖ carrier]
  pos : carrier → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  abs_pos_sub_le : ∀ z z', |pos z - pos z'| ≤ dist z z'
  isCompact_ker : IsCompact {z | pos z = 0}
  real : ℝ → carrier
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  dist_real : ∀ s t, dist (real s) (real t) = |s - t|

namespace Flow

instance : CoeSort Flow Type := ⟨carrier⟩
attribute [coe] carrier
attribute [instance] group metric proper left right
attribute [simp] pos_mul pos_real dist_real

section
variable (Z : Flow)

theorem dist_mul_mul_le (a b a' b' : Z) : dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  simpa using dist_triangle (a * b) (a' * b) (a' * b')

theorem uniformContinuous_div : UniformContinuous fun p : Z × Z => p.1 / p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).uniformContinuous
  calc dist (p.1 / p.2) (q.1 / q.2)
      = dist (p.1 * p.2⁻¹) (q.1 * q.2⁻¹) := by simp [div_eq_mul_inv]
    _ ≤ dist p.1 q.1 + dist p.2⁻¹ q.2⁻¹ := Z.dist_mul_mul_le _ _ _ _
    _ = dist p.1 q.1 + dist p.2 q.2 := by rw [dist_inv_inv]
    _ ≤ dist p q + dist p q := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = ↑(2 : NNReal) * dist p q := by simp [two_mul]

instance : IsUniformGroup Z := ⟨Z.uniformContinuous_div⟩

instance : IsTopologicalGroup Z := inferInstance

def posHom : Z →* Multiplicative ℝ := .mk' (fun z => .ofAdd (Z.pos z)) Z.pos_mul

@[simp] theorem pos_one : Z.pos 1 = 0 := map_one Z.posHom
@[simp] theorem pos_inv (z : Z) : Z.pos z⁻¹ = -Z.pos z := map_inv Z.posHom z
@[simp] theorem pos_div (z z' : Z) : Z.pos (z / z') = Z.pos z - Z.pos z' := map_div Z.posHom z z'
@[simp] theorem pos_pow (z : Z) (n : ℕ) : Z.pos (z ^ n) = n * Z.pos z := by
  rw [← nsmul_eq_mul]; exact map_pow Z.posHom z n
@[simp] theorem pos_zpow (z : Z) (n : ℤ) : Z.pos (z ^ n) = n * Z.pos z := by
  rw [← zsmul_eq_mul]; exact map_zpow Z.posHom z n

@[simp] theorem real_zero : Z.real 0 = 1 := by simpa using (Z.real_add 0 0).symm
theorem real_neg (t : ℝ) : Z.real (-t) = (Z.real t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← Z.real_add])

@[fun_prop] theorem continuous_pos : Continuous Z.pos :=
  (LipschitzWith.mk_one Z.abs_pos_sub_le).continuous

def exp (z : Z) : ℝ := Real.exp (Z.pos z)

theorem exp_pos (z : Z) : 0 < Z.exp z := Real.exp_pos _
@[simp] theorem exp_one : Z.exp 1 = 1 := by simp [exp]
@[simp] theorem exp_mul (z z' : Z) : Z.exp (z * z') = Z.exp z * Z.exp z' := by
  simp [exp, Real.exp_add]
@[simp] theorem exp_inv (z : Z) : Z.exp z⁻¹ = (Z.exp z)⁻¹ := by simp [exp, Real.exp_neg]
@[simp] theorem exp_real (t : ℝ) : Z.exp (Z.real t) = Real.exp t := by simp [exp]
@[fun_prop] theorem continuous_exp : Continuous Z.exp := Z.continuous_pos.rexp

def Lie : Prop := ∃ V ∈ 𝓝 (1 : Z), ∀ S : Subgroup Z, (S : Set Z) ⊆ V → S = ⊥

theorem lie_of_real_image {V : Set Z} (hV : V ∈ 𝓝 (1 : Z))
    (hsub : ∀ z ∈ V, |Z.pos z| < 1 ∧ z = Z.real (Z.pos z)) : Z.Lie := by
  refine ⟨V, hV, fun S hS => (Subgroup.eq_bot_iff_forall S).2 fun z hz => ?_⟩
  have hpos : Z.pos z = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := Archimedean.arch (1 : ℝ) (abs_pos.2 hne)
    have hlt := (hsub _ (hS (S.pow_mem hz n))).1
    rw [Z.pos_pow, abs_mul, Nat.abs_cast] at hlt
    rw [nsmul_eq_mul] at hn
    linarith
  simpa [hpos] using (hsub z (hS hz)).2

theorem isCompact_preimage_pos {s : Set ℝ} (h : IsCompact s) : IsCompact (Z.pos ⁻¹' s) := by
  have hcont : Continuous fun p : ℝ × Z => Z.real p.1 * p.2 :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun p q => by
      have h1 : dist (Z.real p.1) (Z.real q.1) ≤ dist p q := by
        simpa [Real.dist_eq, Prod.dist_eq] using le_max_left (dist p.1 q.1) (dist p.2 q.2)
      have h2 : dist p.2 q.2 ≤ dist p q := by
        simpa [Prod.dist_eq] using le_max_right (dist p.1 q.1) (dist p.2 q.2)
      have h3 := Z.dist_mul_mul_le (Z.real p.1) p.2 (Z.real q.1) q.2
      push_cast
      linarith).continuous
  have heq : Z.pos ⁻¹' s = (fun p : ℝ × Z => Z.real p.1 * p.2) '' (s ×ˢ {z | Z.pos z = 0}) := by
    ext z
    simp only [mem_preimage, mem_image, mem_prod, mem_setOf_eq, Prod.exists]
    refine ⟨fun hz => ⟨Z.pos z, (Z.real (Z.pos z))⁻¹ * z, ⟨hz, by simp⟩, by simp⟩, ?_⟩
    rintro ⟨t, k, ⟨ht, hk⟩, rfl⟩
    simpa [hk] using ht
  rw [heq]
  exact (h.prod Z.isCompact_ker).image hcont

theorem isCompact_setOf_pos_mem_Icc (a b : ℝ) :
    IsCompact {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} :=
  Z.isCompact_preimage_pos isCompact_Icc

def unitSlab : TopologicalSpace.PositiveCompacts Z :=
  ⟨⟨Z.pos ⁻¹' Icc 0 1, Z.isCompact_setOf_pos_mem_Icc 0 1⟩, Z.real (1 / 2),
    interior_maximal (preimage_mono Ioo_subset_Icc_self)
      (isOpen_Ioo.preimage Z.continuous_pos) (by norm_num)⟩

instance : MeasurableSpace Z := borel Z
instance : BorelSpace Z := ⟨rfl⟩
instance : MeasureSpace Z := ⟨haarMeasure Z.unitSlab⟩
instance : IsHaarMeasure (volume : Measure Z) := isHaarMeasure_haarMeasure _

@[fun_prop] theorem measurable_pos : Measurable Z.pos := Z.continuous_pos.measurable
@[fun_prop] theorem measurable_exp : Measurable Z.exp := Z.continuous_exp.measurable

theorem measurePreserving_pos : MeasurePreserving Z.pos := by
  refine ⟨Z.measurable_pos, ?_⟩
  set μ : Measure ℝ := Measure.map Z.pos volume
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    rw [Measure.map_apply Z.measurable_pos hK.measurableSet]
    exact (Z.isCompact_preimage_pos hK).measure_lt_top⟩
  have : IsAddLeftInvariant μ := ⟨fun t => by
    have hcomp : (t + ·) ∘ Z.pos = Z.pos ∘ (Z.real t * ·) := by ext z; simp
    rw [Measure.map_map (measurable_const_add t) Z.measurable_pos, hcomp,
      ← Measure.map_map Z.measurable_pos (measurable_const_mul _),
      map_mul_left_eq_self]⟩
  have hIcc : μ TopologicalSpace.PositiveCompacts.Icc01 = 1 := by
    rw [Measure.map_apply Z.measurable_pos
      TopologicalSpace.PositiveCompacts.Icc01.isCompact.measurableSet]
    exact haarMeasure_self (K₀ := Z.unitSlab)
  rw [addHaarMeasure_unique μ TopologicalSpace.PositiveCompacts.Icc01, hIcc, one_smul,
    addHaarMeasure_eq_volume]

theorem volume_preimage_pos {s : Set ℝ} (h : MeasurableSet s) :
    volume (Z.pos ⁻¹' s) = volume s :=
  Z.measurePreserving_pos.measure_preimage h.nullMeasurableSet

theorem volume_pos_mem_Icc (a b : ℝ) :
    volume {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} = ENNReal.ofReal (b - a) :=
  (Z.volume_preimage_pos measurableSet_Icc).trans Real.volume_Icc

theorem eq_volume (μ : Measure Z) [IsMulLeftInvariant μ]
    (h : MeasurePreserving Z.pos μ) : μ = volume := by
  haveI : SigmaFinite μ := .of_map μ h.measurable.aemeasurable (h.map_eq.symm ▸ inferInstance)
  refine ((haarMeasure_eq_iff Z.unitSlab μ).2 ?_).symm
  change μ (Z.pos ⁻¹' Icc 0 1) = 1
  rw [h.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num

theorem map_mul_right_volume (g : Z) :
    Measure.map (· * g) (volume : Measure Z) = volume := by
  haveI : IsFiniteMeasureOnCompacts (Measure.map (· * g) (volume : Measure Z)) :=
    ⟨fun K hK => by
      rw [Measure.map_apply (measurable_mul_const g) hK.measurableSet]
      exact ((Homeomorph.mulRight g).isCompact_preimage.2 hK).measure_lt_top⟩
  have hsmul := isMulLeftInvariant_eq_smul (Measure.map (· * g) (volume : Measure Z)) volume
  have h1 : (Measure.map (· * g) (volume : Measure Z)) Z.unitSlab =
      volume (Z.unitSlab : Set Z) := by
    rw [Measure.map_apply (measurable_mul_const g) Z.unitSlab.isCompact.measurableSet]
    have hpre : (· * g) ⁻¹' (Z.unitSlab : Set Z) =
        (Z.real (Z.pos g) * ·) ⁻¹' (Z.unitSlab : Set Z) := by
      ext z
      change Z.pos (z * g) ∈ Icc 0 1 ↔ Z.pos (Z.real (Z.pos g) * z) ∈ Icc 0 1
      simp [add_comm]
    rw [hpre, measure_preimage_mul]
  have hvol : (volume : Measure Z) Z.unitSlab = 1 := haarMeasure_self
  have hc : haarScalarFactor (Measure.map (· * g) (volume : Measure Z)) volume = 1 := by
    have := congrArg (fun μ : Measure Z => μ Z.unitSlab) hsmul
    simpa [h1, hvol] using this.symm
  simpa [hc] using hsmul

instance : IsMulRightInvariant (volume : Measure Z) := ⟨Z.map_mul_right_volume⟩

theorem inv_volume :
    (volume : Measure Z).inv = volume := by
  refine Z.eq_volume _ ⟨Z.measurable_pos, ?_⟩
  have hcomp : Z.pos ∘ Inv.inv = Neg.neg ∘ Z.pos := by ext z; simp
  rw [Measure.inv_def, Measure.map_map Z.measurable_pos measurable_inv, hcomp,
    ← Measure.map_map measurable_neg Z.measurable_pos, Z.measurePreserving_pos.map_eq,
    Measure.map_neg_eq_self]

instance : IsInvInvariant (volume : Measure Z) := ⟨Z.inv_volume⟩

end

theorem measurePreserving_of_surjective {Z Z' : Flow} (f : Z →ₜ* Z')
    (hf : Function.Surjective f) (hpos : ∀ z, Z'.pos (f z) = Z.pos z) :
    MeasurePreserving f := by
  have hf_meas : Measurable f := f.continuous.measurable
  have : IsMulLeftInvariant (Measure.map f volume) := ⟨fun g' => by
    obtain ⟨g, rfl⟩ := hf g'
    have hcomp : (f g * ·) ∘ f = f ∘ (g * ·) := funext fun z => (map_mul f g z).symm
    rw [Measure.map_map (measurable_const_mul _) hf_meas, hcomp,
      ← Measure.map_map hf_meas (measurable_const_mul _), map_mul_left_eq_self]⟩
  refine ⟨hf_meas, Z'.eq_volume (Measure.map f volume) ⟨Z'.measurable_pos, ?_⟩⟩
  rw [Measure.map_map Z'.measurable_pos hf_meas, show Z'.pos ∘ f = Z.pos from funext hpos]
  exact Z.measurePreserving_pos.map_eq

section ProdFlow
variable (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem isOpen_iff_prodGroupNorm (ν : GroupNorm G) (hν : Continuous ν)
    (s : Set (Multiplicative ℝ × G)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y,
      max |x.1.toAdd - y.1.toAdd| (ν (x.2⁻¹ * y.2)) < ε → y ∈ s := by
  refine ⟨fun hs x hx => ?_, fun h => isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  · obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := isOpen_prod_iff.1 hs x.1 x.2 hx
    obtain ⟨ε₁, hε₁, hball₁⟩ :=
      Metric.isOpen_iff.1
        (hu.preimage (continuous_id : Continuous fun t : ℝ => Multiplicative.ofAdd t))
        x.1.toAdd hxu
    obtain ⟨ε₂, hε₂, hball₂⟩ : ∃ ε₂ > 0, ∀ g : G, ν (x.2⁻¹ * g) < ε₂ → g ∈ v := by
      rcases vᶜ.eq_empty_or_nonempty with hne | hne
      · exact ⟨1, one_pos, fun g _ => by simpa [compl_empty_iff.1 hne]⟩
      · obtain ⟨g₀, hg₀, hmin⟩ := hv.isClosed_compl.isCompact.exists_isMinOn hne
          (hν.comp (continuous_const.mul continuous_id)).continuousOn
        refine ⟨ν (x.2⁻¹ * g₀),
          map_pos_of_ne_one ν (inv_mul_eq_one.not.2 fun h => hg₀ (h ▸ hxv)),
          fun g hg => by_contra fun hgv => not_le.2 hg (hmin hgv)⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy => ?_⟩
    rcases max_lt_iff.1 hy with ⟨h1, h2⟩
    refine huv ⟨hball₁ (a := y.1.toAdd) ?_, hball₂ y.2 (h2.trans_le (min_le_right _ _))⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact h1.trans_le (min_le_left _ _)
  · obtain ⟨ε, hε, hball⟩ := h x hx
    have hcont : Continuous fun y : Multiplicative ℝ × G =>
        max |x.1.toAdd - y.1.toAdd| (ν (x.2⁻¹ * y.2)) :=
      (continuous_const.sub (continuous_id.comp continuous_fst)).abs.max
        (hν.comp (continuous_const.mul continuous_snd))
    exact ⟨(fun y => max |x.1.toAdd - y.1.toAdd| (ν (x.2⁻¹ * y.2))) ⁻¹' Iio ε,
      hball, isOpen_Iio.preimage hcont, by simpa using hε⟩

theorem isCompact_closedBall_prodGroupNorm (ν : GroupNorm G) (hν : Continuous ν)
    (x : Multiplicative ℝ × G) (r : ℝ) :
    IsCompact {y : Multiplicative ℝ × G |
      max |y.1.toAdd - x.1.toAdd| (ν (y.2⁻¹ * x.2)) ≤ r} := by
  have h2 : IsClosed {g : G | ν (g⁻¹ * x.2) ≤ r} :=
    isClosed_le (hν.comp (continuous_inv.mul continuous_const)) continuous_const
  convert (isCompact_closedBall x.1 r).prod h2.isCompact
  ext y
  simp [← dist_toAdd, Real.dist_eq, max_le_iff]

abbrev prodMetric (ν : GroupNorm G) (hν : Continuous ν) :
    MetricSpace (Multiplicative ℝ × G) :=
  MetricSpace.ofDistTopology
    (fun x y => max |x.1.toAdd - y.1.toAdd| (ν (x.2⁻¹ * y.2)))
    (by simp)
    (fun x y => by rw [abs_sub_comm, ← map_inv_eq_map ν]; simp)
    (fun x y z =>
      (max_le_max (abs_sub_le _ _ _) (by
        simpa [mul_assoc] using map_mul_le_add ν (x.2⁻¹ * y.2) (y.2⁻¹ * z.2))).trans
        max_add_add_le_max_add_max)
    (isOpen_iff_prodGroupNorm G ν hν)
    (fun x y e => Prod.ext
      (by simpa [sub_eq_zero] using le_antisymm ((le_max_left ..).trans e.le) (abs_nonneg _))
      (inv_mul_eq_one.1 ((map_eq_zero_iff_eq_one ν).1
        (le_antisymm ((le_max_right ..).trans e.le) (apply_nonneg ν _)))))

def ofGroupNorm (ν : GroupNorm G) (hν : Continuous ν) : Flow :=
  letI := prodMetric G ν hν
  { carrier := Multiplicative ℝ × G
    proper := ⟨fun x r => isCompact_closedBall_prodGroupNorm G ν hν x r⟩
    left := ⟨fun c => .of_dist_eq fun a b => by
      change max |(c.1.toAdd + a.1.toAdd) - (c.1.toAdd + b.1.toAdd)|
        (ν ((c.2 * a.2)⁻¹ * (c.2 * b.2))) = max |a.1.toAdd - b.1.toAdd| (ν (a.2⁻¹ * b.2))
      simp [add_sub_add_left_eq_sub, mul_assoc]⟩
    right := ⟨fun c => .of_dist_eq fun a b => by
      change max |(a.1.toAdd + c.unop.1.toAdd) - (b.1.toAdd + c.unop.1.toAdd)|
        (ν ((a.2 * c.unop.2)⁻¹ * (b.2 * c.unop.2))) =
        max |a.1.toAdd - b.1.toAdd| (ν (a.2⁻¹ * b.2))
      simp [add_sub_add_right_eq_sub, mul_comm, mul_left_comm, mul_assoc]⟩
    pos := fun z => z.1.toAdd
    pos_mul := fun _ _ => rfl
    abs_pos_sub_le := fun _ _ => le_max_left ..
    isCompact_ker := by
      convert (isCompact_singleton (x := (1 : Multiplicative ℝ))).prod (isCompact_univ (X := G))
      ext; simp
    real := fun t => (.ofAdd t, 1)
    real_add := by simp
    pos_real := fun _ => rfl
    real_comm := fun t z => Prod.ext (mul_comm ..) (by simp)
    dist_real := fun s t => by
      change max |s - t| (ν (1⁻¹ * 1)) = |s - t|
      simp }

instance (ν : GroupNorm G) (hν : Continuous ν) : IsMulCommutative (ofGroupNorm G ν hν) :=
  inferInstanceAs (IsMulCommutative (Multiplicative ℝ × G))

theorem exists_groupNorm [TopologicalSpace.MetrizableSpace G] :
    ∃ ν : GroupNorm G, Continuous ν := by
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let L : G → C(G, G) := fun g => ⟨(g * ·), continuous_const_mul g⟩
  have hdist : ∀ a b c : G, dist (L (a * c)) (L (b * c)) = dist (L a) (L b) := fun a b c => by
    simp only [ContinuousMap.dist_eq_iSup, L, ContinuousMap.coe_mk, mul_assoc]
    exact (Equiv.mulLeft c).iSup_comp (g := fun x => dist (a * x) (b * x))
  refine ⟨{
    toFun := fun g => dist (L g) (L 1)
    map_one' := dist_self _
    mul_le' := fun g h => by
      simpa [← hdist g 1 h] using dist_triangle (L (g * h)) (L (1 * h)) (L 1)
    inv' := fun g => by
      simpa [dist_comm] using (hdist g⁻¹ 1 g).symm
    eq_one_of_map_eq_zero' := fun g hg => by
      simpa [L] using ContinuousMap.ext_iff.1 (dist_eq_zero.1 hg) 1
  }, (ContinuousMap.continuous_of_continuous_uncurry L continuous_mul).dist continuous_const⟩

def prod [TopologicalSpace.MetrizableSpace G] : Flow :=
  ofGroupNorm G (exists_groupNorm G).choose (exists_groupNorm G).choose_spec

instance [TopologicalSpace.MetrizableSpace G] : IsMulCommutative (prod G) :=
  inferInstanceAs (IsMulCommutative (Multiplicative ℝ × G))

end ProdFlow

end Flow
end GaussianFoundations
