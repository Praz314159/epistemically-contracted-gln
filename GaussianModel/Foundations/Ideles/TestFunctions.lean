import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ConditionalProbability
import GaussianModel.Foundations.Ideles.Defs

noncomputable section
namespace GaussianFoundations.Ideles
open Filter Topology Function Set MeasureTheory Asymptotics
open scoped Classical

instance : MeasurableSpace Adele := borel _
instance : BorelSpace Adele := ⟨rfl⟩
instance : MeasurableSpace ZHat := borel _
instance : BorelSpace ZHat := ⟨rfl⟩

private def univCompactZHat : TopologicalSpace.PositiveCompacts ZHat :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def haarZHat : Measure ZHat := Measure.addHaarMeasure univCompactZHat

instance : IsProbabilityMeasure haarZHat := ⟨Measure.addHaarMeasure_self⟩

instance : haarZHat.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

def adeleMeasure : Measure Adele := ((volume : Measure ℝ).prod haarZHat).map emb

instance : MeasureSpace Adele := ⟨adeleMeasure⟩

theorem volume_adele_apply {s : Set Adele} (hs : MeasurableSet s) :
    volume s = ((volume : Measure ℝ).prod haarZHat) (emb ⁻¹' s) :=
  Measure.map_apply continuous_emb.measurable hs

theorem volume_adele_apply_eq_map (s : Set Adele) :
    volume s = (((volume : Measure ℝ).prod haarZHat).map emb) s := rfl

theorem measure_preimage_add_of_integral {z₀ : Adele} (hz₀ : z₀ ∈ integral) (s : Set Adele) :
    volume ((· + z₀) ⁻¹' s) = volume s := by
  obtain ⟨w₀, rfl⟩ := range_emb.ge hz₀
  have hmeas : MeasurableEmbedding emb := isOpenEmbedding_emb.measurableEmbedding
  have hpre : emb ⁻¹' ((· + emb w₀) ⁻¹' s) = (· + w₀) ⁻¹' (emb ⁻¹' s) := by
    ext w; simp [map_add]
  rw [volume_adele_apply_eq_map, volume_adele_apply_eq_map,
    hmeas.map_apply, hmeas.map_apply, hpre, measure_preimage_add_right]

theorem measurePreserving_add_right_of_integral {z₀ : Adele} (hz₀ : z₀ ∈ integral) :
    MeasurePreserving (· + z₀) volume volume := by
  refine ⟨measurable_add_const z₀, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_add_const z₀) hs]
  exact measure_preimage_add_of_integral hz₀ s

theorem integral_add_right_of_integral {z₀ : Adele} (hz₀ : z₀ ∈ integral) (f : Adele → ℝ) :
    ∫ z, f (z + z₀) = ∫ z, f z := by
  obtain ⟨w₀, rfl⟩ := range_emb.ge hz₀
  have hmeas : MeasurableEmbedding emb := isOpenEmbedding_emb.measurableEmbedding
  change ∫ z, f (z + emb w₀) ∂(((volume : Measure ℝ).prod haarZHat).map emb) =
    ∫ z, f z ∂(((volume : Measure ℝ).prod haarZHat).map emb)
  rw [hmeas.integral_map, hmeas.integral_map]
  simp only [← map_add]
  exact integral_add_right_eq_self (fun w => f (emb w)) w₀

theorem measurableSet_cube {r : ℝ} : MeasurableSet (cube r) := isCompact_cube.measurableSet

theorem volume_cube_ennreal {r : ℝ} (hr : 0 ≤ r) : volume (cube r) = ENNReal.ofReal (2 * r) := by
  rw [volume_adele_apply measurableSet_cube, emb_preimage_cube, Measure.prod_prod,
    measure_univ, mul_one, Real.volume_Icc]
  congr 1; ring

theorem volume_cube {r : ℝ} (hr : 0 ≤ r) : volume.real (cube r) = 2 * r := by
  rw [Measure.real, volume_cube_ennreal hr, ENNReal.toReal_ofReal (by positivity)]

theorem volume_cube_ne_top {r : ℝ} : volume (cube r) ≠ ⊤ := by
  rcases le_total 0 r with hr | hr
  · rw [volume_cube_ennreal hr]; exact ENNReal.ofReal_ne_top
  · refine measure_ne_top_of_subset (cube_mono (hr.trans zero_le_one)) ?_
    rw [volume_cube_ennreal zero_le_one]; exact ENNReal.ofReal_ne_top

theorem volume_cube_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (cube r) := by
  rw [volume_cube hr.le]; positivity

theorem volume_sep_ne_top (P : Adele → Prop) : volume {z ∈ cube 1 | P z} ≠ ⊤ :=
  measure_ne_top_of_subset (sep_subset ..) volume_cube_ne_top

def law : Measure Adele := ProbabilityTheory.cond volume (cube 1)

instance : IsProbabilityMeasure law :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [volume_cube_ennreal zero_le_one]; simp) volume_cube_ne_top

theorem ae_mem_cube : ∀ᵐ z ∂law, z ∈ cube 1 := ProbabilityTheory.ae_cond_mem measurableSet_cube

theorem law_real (s : Set Adele) : law.real s = volume.real (cube 1 ∩ s) / 2 := by
  simp [Measure.real, law, ProbabilityTheory.cond_apply measurableSet_cube, div_eq_inv_mul,
    volume_cube_ennreal zero_le_one]

theorem integrable_law_iff {f : Adele → ℝ} : Integrable f law ↔ IntegrableOn f (cube 1) :=
  integrable_inv_smul_measure (by rw [volume_cube_ennreal zero_le_one]; simp) volume_cube_ne_top

def jumps {α : Type*} (N : ℕ) (y : Adele → α) (δ : ℝ) : Set Adele :=
  {z ∈ cube 1 | ∃ z' ∈ cube 1, z' - z ∈ small N δ ∧ y z' ≠ y z}

def edge {α : Type*} (N : ℕ) (y : Adele → α) (δ : ℝ) : Set Adele :=
  {z ∈ cube 1 | ∃ z', z' - z ∈ small N δ ∧ ¬(z' ∈ cube 1 ∧ y z' = y z)}

structure IsTest {α : Type*} (N : ℕ) (y : Adele → α) : Prop where
  ne_zero : N ≠ 0
  level : ∀ z ∈ cube 1, ∀ z' ∈ cube 1, z' - z ∈ small N 0 → y z' = y z
  finite : (y '' cube 1).Finite
  measurableSet_eq : ∀ t, MeasurableSet {z ∈ cube 1 | y z = t}
  isBigO : (fun δ => volume.real (jumps N y δ)) =O[𝓝[>] 0] id

private theorem isBigO_volume_of_eventually_le {s : ℝ → Set Adele} {f : ℝ → ℝ} (o : f =O[𝓝[>] 0] id)
    (h : ∀ᶠ δ in 𝓝[>] 0, volume.real (s δ) ≤ f δ) :
    (fun δ => volume.real (s δ)) =O[𝓝[>] 0] id :=
  (IsBigO.of_norm_eventuallyLE (h.mono fun δ l => by simpa [abs_of_nonneg] using l)).trans o

private theorem shell (c : ℝ) {ρ : ℝ} (p : 0 < ρ) {s : ℝ → Set Adele}
    (h : ∀ δ, ∀ z ∈ s δ, z ∈ integral ∧ ∃ z', ‖arch (z' - z)‖ ≤ δ ∧ ¬(‖arch z' - c‖ ≤ ρ ↔ ‖arch z - c‖ ≤ ρ)) :
    (fun δ => volume.real (s δ)) =O[𝓝[>] 0] id := by
  let f (δ : ℝ) := 2 * ((ρ + δ) - (ρ - δ))
  have hf : f =O[𝓝[>] 0] id := by
    have : f = fun δ => 4 * δ := funext fun δ => by dsimp [f]; ring
    rw [this]; exact (isBigO_refl id _).const_mul_left 4
  refine isBigO_volume_of_eventually_le hf ?_
  filter_upwards [Ioo_mem_nhdsGT p] with δ ⟨a, b⟩
  dsimp only [f]
  rw [mul_sub, ← volume_cube (by linarith), ← volume_cube (by linarith),
    ← measureReal_sdiff (cube_mono (by linarith)) measurableSet_cube volume_cube_ne_top]
  refine ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset volume_cube_ne_top)
    ((measure_mono fun z m => ?_).trans_eq (measure_preimage_add_of_integral (z₀ := -withArch c 0)
      (by simp [mem_integral]) _))
  obtain ⟨i, z', l, n⟩ := h δ z m
  have := abs_le.1 ((abs_norm_sub_norm_le (arch z' - c) (arch z - c)).trans (by simpa using l))
  have e : arch (z + -withArch c 0) = arch z - c := by simp [sub_eq_add_neg]
  refine ⟨⟨?_, by simpa [mem_integral] using i⟩, fun k => ?_⟩
  · rw [e]; by_contra! k; exact n (iff_of_false (by linarith) (by linarith))
  · have k := k.1; rw [e] at k; exact n (iff_of_true (by linarith) (by linarith))

namespace IsTest
variable {α β : Type*} {N M : ℕ} {y y₁ : Adele → α} {y' : Adele → β}

theorem measurableSet (h : IsTest N y) (P : α → Prop) : MeasurableSet {z ∈ cube 1 | P (y z)} := by
  convert (h.finite.sep P).measurableSet_biUnion fun t _ => h.measurableSet_eq t
  refine Subset.antisymm (fun z m => mem_iUnion₂.2 ⟨y z, ⟨⟨z, m.1, rfl⟩, m.2⟩, m.1, rfl⟩)
    (iUnion₂_subset fun t p z m => ⟨m.1, m.2 ▸ p.2⟩)

theorem of_dependsOn (h : IsTest N y) (n : M ≠ 0) (d : N ∣ M)
    (k : ∀ z ∈ cube 1, ∀ z' ∈ cube 1, y z' = y z → y' z' = y' z) : IsTest M y' := by
  have e (z) (m : z ∈ cube 1) : y' (invFunOn y (cube 1) (y z)) = y' z := k _ m _ (invFunOn_apply_mem m) (invFunOn_apply_eq m)
  refine ⟨n, fun z a z' b m => k z a z' b (h.level z a z' b (small_mono d le_rfl m)), ?_, fun t => ?_,
    isBigO_volume_of_eventually_le h.isBigO <| .of_forall fun δ =>
      measureReal_mono (fun z ⟨a, z', b, m, n⟩ => ⟨a, z', b, small_mono d le_rfl m, mt (k z a z' b) n⟩) (volume_sep_ne_top _)⟩
  · rw [← image_congr e, ← image_image (fun t => y' (invFunOn y (cube 1) t))]; exact h.finite.image _
  · convert h.measurableSet fun s => y' (invFunOn y (cube 1) s) = t using 1
    exact sep_ext_iff.2 fun z m => by rw [e z m]

theorem mono (h : IsTest N y) (n : M ≠ 0) (d : N ∣ M) : IsTest M y := h.of_dependsOn n d fun _ _ _ _ => id
theorem comp (h : IsTest N y) (f : α → β) : IsTest N fun z => f (y z) := h.of_dependsOn h.ne_zero dvd_rfl fun _ _ _ _ => congrArg f
theorem congr (h : IsTest N y) (e : EqOn y y₁ (cube 1)) : IsTest N y₁ :=
  h.of_dependsOn h.ne_zero dvd_rfl fun _ a _ b k => by rwa [← e a, ← e b]

theorem pi {ι : Type*} [Finite ι] {α : ι → Type*} {y : ∀ i, Adele → α i} (n : N ≠ 0) (h : ∀ i, IsTest N (y i)) :
    IsTest N fun z i => y i z := by
  have := Fintype.ofFinite ι
  refine ⟨n, fun z a z' b m => funext fun i => (h i).level z a z' b m,
    (Finite.pi' fun i => (h i).finite).subset (image_subset_iff.2 fun z m i => ⟨z, m, rfl⟩), fun t => ?_,
    isBigO_volume_of_eventually_le (.fun_sum (s := .univ) fun i _ => (h i).isBigO) (.of_forall fun δ => le_trans (measureReal_mono ?_
      (measure_ne_top_of_subset (iUnion_subset fun _ => sep_subset _ _) volume_cube_ne_top))
      (measureReal_iUnion_fintype_le fun i => jumps N (y i) δ))⟩
  · convert (measurableSet_cube (r := 1)).inter (.iInter fun i => (h i).measurableSet_eq (t i))
    ext z; simp +contextual [funext_iff]
  · rintro z ⟨a, z', b, m, n⟩
    obtain ⟨i, n⟩ := ne_iff.1 n
    exact mem_iUnion.2 ⟨i, a, z', b, m, n⟩

theorem prod (h : IsTest N y) (k : IsTest N y') : IsTest N fun z => (y z, y' z) :=
  (pi (y := fun (b : Bool) z => cond b (Sum.inl (y z)) (.inr (y' z))) h.ne_zero (Bool.rec (k.comp _) (h.comp _))).of_dependsOn
    h.ne_zero dvd_rfl fun _ _ _ _ e => Prod.ext (Sum.inl.inj (congrFun e true)) (Sum.inr.inj (congrFun e false))

theorem of_finite (n : N ≠ 0) (h : ∀ z ∈ cube 1, ∀ z' ∈ cube 1, z' - z ∈ multiples N → y z' = y z) : IsTest N y := by
  have := isCompact_iff_compactSpace.1 (isCompact_cube (r := 1))
  have c : IsLocallyConstant fun z : cube 1 => y z := (IsLocallyConstant.iff_exists_open _).2 fun z =>
    ⟨(fun z' : cube 1 => z'.1 - z) ⁻¹' multiples N, (isOpen_multiples n).preimage (by fun_prop), by simp, fun z' => h z z.2 z' z'.2⟩
  refine ⟨n, fun z a z' b m => h z a z' b m.2, image_eq_range .. ▸ c.range_finite, fun t => ?_,
    isBigO_volume_of_eventually_le (isBigO_zero ..) (.of_forall fun δ => ?_)⟩
  · convert measurableSet_cube.subtype_image (c.isOpen_fiber t).measurableSet
    ext z; constructor
    · rintro ⟨m, e⟩; exact ⟨⟨z, m⟩, e, rfl⟩
    · rintro ⟨⟨z', m⟩, e, rfl⟩; exact ⟨m, e⟩
  · simp [eq_empty_of_forall_notMem (s := jumps N y δ) fun z ⟨a, z', b, m, n⟩ => n (h z a z' b m.2)]

theorem const (n : N ≠ 0) (t : α) : IsTest N fun _ : Adele => t := of_finite n (by simp)

theorem ball (n : N ≠ 0) (c : ℝ) {ρ : ℝ} (p : 0 < ρ) : IsTest N fun z : Adele => ‖arch z - c‖ ≤ ρ where
  ne_zero := n
  level z _ z' _ m := by rw [show arch z' = arch z by simpa [sub_eq_zero] using m.1]
  finite := toFinite _
  measurableSet_eq t := measurableSet_cube.inter <| (measurableSet_setOfPred.1
    (isClosed_le (f := fun z : Adele => ‖arch z - c‖) (by fun_prop) continuous_const).measurableSet) (measurableSet_singleton t)
  isBigO := shell c p fun _ _ ⟨a, z', _, m, n⟩ => ⟨a.2, z', m.1, mt propext n⟩

private theorem volume_near_integer_le {ψ : Adele → ℝ} (c : Continuous ψ) {e : ℝ}
    (h : ∀ z (t : ℝ), ψ (z + withArch (t * e) 0) = ψ z + t) {s : ℝ} (p : 0 < s) (q : s ≤ 1) :
    volume.real {z ∈ cube 1 | ∃ m : ℤ, |ψ z - m| ≤ s / 3} ≤ 2 * volume.real (cube (1 + |e|)) * s := by
  set S := {z ∈ cube 1 | ∃ m : ℤ, |ψ z - m| ≤ s / 3}
  have m : MeasurableSet S := measurableSet_cube.inter <| measurableSet_setOfPred.2 <| .exists fun m =>
    measurableSet_setOfPred.1 (isClosed_le (by fun_prop) continuous_const).measurableSet
  let T (k : ℕ) := (· + withArch (k * s * e) 0) ⁻¹' S
  have lt {k} (h : k ∈ Finset.range ⌊1 / s⌋₊) : (k + 1) * s ≤ 1 :=
    (le_div_iff₀ p).1 (mod_cast (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 h))
  have sub : ⋃ k ∈ Finset.range ⌊1 / s⌋₊, T k ⊆ cube (1 + |e|) := iUnion₂_subset fun k l z m => by
    have : |k * s * e| ≤ |e| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [lt l])
    simpa [Real.norm_eq_abs] using sub_mem_cube (z' := withArch (k * s * e) 0) (s := |e|) m.1
      ⟨by rwa [arch_withArch, Real.norm_eq_abs], by simp [mem_integral]⟩
  have dis (j k : ℕ) (l : j < k) (b : k ∈ Finset.range ⌊1 / s⌋₊) : Disjoint (T j) (T k) := by
    refine disjoint_left.2 fun z ⟨_, m, x⟩ ⟨_, n, y⟩ => ?_
    simp only [h, abs_le] at x y
    have l : (j + 1 : ℝ) ≤ k := mod_cast l
    have b := lt b
    have : (0 : ℝ) ≤ j * s := by positivity
    have a : m < n := by rify; nlinarith
    have b : n < m + 1 := by rify; linarith
    omega
  have le := measureReal_mono (μ := volume) sub volume_cube_ne_top
  have each (k) : volume (T k) = volume S := measure_preimage_add_of_integral (by simp [mem_integral]) S
  rw [measureReal_biUnion_finset (fun j a k b n => n.lt_or_gt.elim (dis j k · b) fun l => (dis k j l a).symm)
    (fun _ _ => measurable_add_const _ m) fun k _ => each k ▸ volume_sep_ne_top _] at le
  simp only [show ∀ k, volume.real (T k) = volume.real S from fun k => congrArg ENNReal.toReal (each k),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at le
  have a := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (1 / s))
  have b : (1 : ℝ) ≤ ⌊1 / s⌋₊ := mod_cast Nat.floor_pos.2 ((one_le_div p).2 q)
  have : 1 ≤ 2 * ⌊1 / s⌋₊ * s := by nlinarith
  grw [← le]; nlinarith [measureReal_nonneg (μ := volume) (s := S)]

theorem floor (n : N ≠ 0) (l : ℝ →L[ℝ] ℝ) {g : Adele → ℝ}
    (h : ∀ z ∈ integral, ∀ z' ∈ integral, z' - z ∈ multiples N → g z' = g z) : IsTest N fun z => ⌊l (arch z) + g z⌋ := by
  rcases eq_or_ne l 0 with rfl | ne
  · exact of_finite n fun z a z' b m => by simp [h z a.2 z' b.2 m]
  have hl1 : l 1 ≠ 0 := fun h0 => ne (ContinuousLinearMap.ext fun t => by simpa [h0] using l.map_smul t 1)
  let e : ℝ := (l 1)⁻¹
  have one : l e = 1 := by simpa [e, smul_eq_mul, hl1] using l.map_smul e 1
  let g' (z) := if z ∈ integral then g z else 0
  have inv (z z') (m : z' - z ∈ multiples N) : g' z' = g' z := by
    have : z' ∈ integral ↔ z ∈ integral := by simpa using add_mem_cancel_left (y := z) (integral_of_multiple m)
    simp only [g', this]; split_ifs with k
    exacts [h z k z' (this.2 k) m, rfl]
  let ψ (z) := l (arch z) + g' z
  have c : Continuous ψ := (l.continuous.comp continuous_arch).add ((IsLocallyConstant.iff_exists_open g').2 fun z =>
    ⟨(· - z) ⁻¹' multiples N, (isOpen_multiples n).preimage (by fun_prop), by simp, inv z⟩).continuous
  have lip {z z' δ} (m : z' - z ∈ small N δ) : |ψ z' - ψ z| ≤ ‖l‖ * δ := by
    simpa [ψ, inv z z' m.2] using l.le_opNorm_of_le m.1
  refine congr (y := fun z => ⌊ψ z⌋) ⟨n, fun z _ z' _ m => congrArg _ (by simpa [sub_eq_zero] using lip m), ?_,
    fun t => measurableSet_cube.inter (c.measurable.floor (measurableSet_singleton t)), ?_⟩ fun z m => by simp [ψ, g', m.2]
  · rw [← image_image Int.floor]
    exact (Int.floor_mono.map_bddBelow (isCompact_cube.image c).bddBelow).finite_of_bddAbove
      (Int.floor_mono.map_bddAbove (isCompact_cube.image c).bddAbove)
  have p : 0 < 3 * ‖l‖ := mul_pos three_pos (norm_pos_iff.2 ne)
  refine isBigO_volume_of_eventually_le (((isBigO_refl id _).const_mul_left (3 * ‖l‖)).const_mul_left (2 * volume.real (cube (1 + |e|)))) ?_
  filter_upwards [Ioc_mem_nhdsGT (one_div_pos.2 p)] with δ ⟨a, b⟩
  refine (measureReal_mono ?_ (volume_sep_ne_top _)).trans (volume_near_integer_le c (e := e) (fun z t => ?_)
    (mul_pos p a) ((le_div_iff₀' p).1 b))
  · rintro z ⟨a, z', -, m, n⟩
    have := abs_le.1 (lip m)
    rw [id]
    rcases n.lt_or_gt with k | k
    · exact ⟨a, ⌊ψ z⌋, abs_le.2 (by constructor <;> linarith [Int.floor_lt.1 k, Int.floor_le (ψ z)])⟩
    · exact ⟨a, ⌊ψ z'⌋, abs_le.2 (by constructor <;> linarith [Int.floor_lt.1 k, Int.floor_le (ψ z')])⟩
  · have hsmul : l (t * e) = t := by simpa [one] using l.map_smul t e
    simp [ψ, inv z (z + withArch (t * e) 0) (by simp [mem_multiples]), hsmul, add_right_comm]

theorem volume_edge (h : IsTest N y) : ∃ C > 0, ∀ δ > 0, volume.real (edge N y δ) ≤ C * δ := by
  have s := shell 0 one_pos (s := edge N fun _ => ()) fun δ z ⟨a, z', m, n⟩ => ⟨a.2, z', m.1, fun k =>
    n ⟨⟨by simpa using k.2 (by simpa using a.1), by simpa using add_mem (integral_of_multiple m.2) a.2⟩, rfl⟩⟩
  obtain ⟨C, p, k⟩ := (isBigO_volume_of_eventually_le (s := edge N y) (h.isBigO.add s) (.of_forall fun δ => le_trans (measureReal_mono
    (fun z ⟨a, z', m, n⟩ => (em (z' ∈ cube 1)).imp (fun b => ⟨a, z', b, m, by tauto⟩) fun b => ⟨a, z', m, by tauto⟩)
    (measure_union_ne_top (volume_sep_ne_top _) (volume_sep_ne_top _))) (measureReal_union_le (jumps N y δ) (edge N (fun _ => ()) δ)))).exists_pos
  obtain ⟨ε, q : 0 < ε, k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 k.bound
  refine ⟨max C (volume.real (cube 1) / ε), by positivity, fun δ a => ?_⟩
  rcases le_total δ ε with l | l
  · grw [← le_max_left]; simpa [abs_of_nonneg, a.le] using k ⟨a, l⟩
  · grw [← le_max_right, ← l, div_mul_cancel₀ _ q.ne']; exact measureReal_mono (sep_subset ..) volume_cube_ne_top

theorem null_frontier (h : IsTest N y) (P : α → Prop) : volume (frontier {z ∈ cube 1 | P (y z)}) = 0 := by
  have sub (δ) (p : 0 < δ) : frontier {z ∈ cube 1 | P (y z)} ⊆ edge N y δ := fun z m => by
    have n := (continuous_sub_right z).tendsto' z 0 (sub_self z) (small_mem_nhds h.ne_zero p)
    rw [frontier_eq_closure_inter_closure] at m
    obtain ⟨a, a₁, a₂⟩ := mem_closure_iff_nhds.1 m.1 _ n
    obtain ⟨b, b₁, b₂⟩ := mem_closure_iff_nhds.1 m.2 _ n
    refine ⟨closure_minimal (sep_subset ..) isCompact_cube.isClosed m.1, ?_⟩
    by_cases k : P (y z)
    exacts [⟨b, b₁, fun e => b₂ ⟨e.1, e.2 ▸ k⟩⟩, ⟨a, a₁, fun e => k (e.2 ▸ a₂.2)⟩]
  obtain ⟨C, p, k⟩ := h.volume_edge
  rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset (sub 1 one_pos) (volume_sep_ne_top _))]
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε q => (measureReal_mono (sub _ (div_pos q p)) (volume_sep_ne_top _)).trans
    ((k _ (div_pos q p)).trans_eq (mul_div_cancel₀ _ p.ne'))) measureReal_nonneg

end IsTest

theorem closure_edge {α : Type*} {N : ℕ} {y : Adele → α} {δ : ℝ} (n : N ≠ 0) (p : 0 < δ) :
    closure (edge N y δ) ⊆ edge N y (δ + δ) := fun z m => by
  have near := (continuous_sub_right z).tendsto' z 0 (sub_self z) (small_mem_nhds n p)
  obtain ⟨a, l : a - z ∈ small N δ, -, b, k, ne⟩ := mem_closure_iff_nhds.1 m _ near
  refine ⟨closure_minimal (fun _ h => h.1) (isCompact_cube (r := 1)).isClosed m, ?_⟩
  by_cases e : y a = y z
  exacts [⟨b, by simpa using add_mem_small k l, e ▸ ne⟩, ⟨a, small_mono dvd_rfl (by linarith) l, fun h => e h.2⟩]

structure IsStep {β : Type*} (F : Adele → β) : Prop where
  finite : (F '' cube 1).Finite
  measurableSet : ∀ z ∈ cube 1, MeasurableSet {z' ∈ cube 1 | F z' = F z}

namespace IsStep
variable {α β : Type*} {y : Adele → α}

theorem of_dependsOn {F : Adele → β} (h : IsStep y) (k : ∀ z ∈ cube 1, ∀ z' ∈ cube 1, y z' = y z → F z' = F z) : IsStep F := by
  obtain ⟨S, sub, f, e⟩ := (exists_subset_image_finite_and (p := (· = y '' cube 1))).1 ⟨_, Subset.rfl, h.finite, rfl⟩
  refine ⟨(f.image F).subset (image_subset_iff.2 fun z m => ?_), fun z _ => ?_⟩
  · obtain ⟨s, p, q⟩ := e.ge ⟨z, m, rfl⟩
    exact ⟨s, p, k z m s (sub p) q⟩
  convert (f.sep (F · = F z)).measurableSet_biUnion fun s m => h.measurableSet s (sub m.1)
  refine Subset.antisymm (fun z' m => ?_) (iUnion₂_subset fun s p z' m => ⟨m.1, (k s (sub p.1) z' m.1 m.2).trans p.2⟩)
  obtain ⟨s, p, q⟩ := e.ge ⟨z', m.1, rfl⟩
  exact mem_iUnion₂.2 ⟨s, ⟨p, (k z' m.1 s (sub p) q).trans m.2⟩, m.1, q.symm⟩

theorem comp (h : IsStep y) (f : α → β) : IsStep fun z => f (y z) := h.of_dependsOn fun _ _ _ _ => congrArg f

theorem pi {ι : Type*} [Finite ι] {α : ι → Type*} {y : ∀ i, Adele → α i} (h : ∀ i, IsStep (y i)) : IsStep fun z i => y i z := by
  refine ⟨(Finite.pi' fun i => (h i).finite).subset (image_subset_iff.2 fun z m i => ⟨z, m, rfl⟩), fun z m => ?_⟩
  convert (measurableSet_cube (r := 1)).inter (.iInter fun i => (h i).measurableSet z m)
  ext z; simp +contextual [funext_iff]

theorem prod {y' : Adele → β} (h : IsStep y) (k : IsStep y') : IsStep fun z => (y z, y' z) :=
  (IsStep.pi (y := fun (b : Bool) z => cond b (Sum.inl (y z)) (.inr (y' z))) (Bool.rec (k.comp _) (h.comp _))).of_dependsOn
    fun _ _ _ _ e => Prod.ext (Sum.inl.inj (congrFun e true)) (Sum.inr.inj (congrFun e false))

theorem integrableOn_mul {F f : Adele → ℝ} (h : IsStep F) (i : IntegrableOn f (cube 1)) :
    IntegrableOn (fun z => F z * f z) (cube 1) := by
  refine ((integrableOn_finite_biUnion (t := fun r => {z ∈ cube 1 | F z = r}) h.finite).2
    (forall_mem_image.2 fun z m => ?_)).mono_set fun z m => mem_iUnion₂.2 ⟨F z, ⟨z, m, rfl⟩, m, rfl⟩
  exact IntegrableOn.congr_fun ((i.mono_set (sep_subset ..)).const_mul (F z)) (fun z' k => by simp [k.2]) (h.measurableSet z m)

theorem integrable {F : Adele → ℝ} (h : IsStep F) : Integrable F law :=
  integrable_law_iff.2 (by simpa using h.integrableOn_mul (integrable_law_iff.1 (integrable_const 1)))

end IsStep

theorem IsTest.isStep {α : Type*} {N : ℕ} {y : Adele → α} (t : IsTest N y) : IsStep y :=
  ⟨t.finite, fun _ _ => t.measurableSet_eq _⟩

end GaussianFoundations.Ideles
