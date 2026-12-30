import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import GaussianModel.Foundations.Ideles.Adeles
import GaussianModel.Foundations.Hecke.LaplaceTransforms

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Ideles Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap

private theorem exists_bounded_trigPolynomial_approx {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (sep : ∀ a ≠ (1 : G), ∃ χ : G →ₜ* Circle, χ a ≠ 1) {g : G → ℂ}
    (c : Continuous g) {B ε : ℝ} (pos : 0 < B) (le : ∀ u, ‖g u‖ ≤ B) {K : Set G} (k : IsCompact K)
    (ε₀ : 0 < ε) :
    ∃ P ∈ Submodule.span ℂ (range fun (χ : G →ₜ* Circle) u => (χ u : ℂ)),
      (∀ u, ‖P u‖ ≤ B + ε) ∧ ∀ u ∈ K, ‖g u - P u‖ ≤ ε := by
  let ι (u : G) (χ : G →ₜ* Circle) : Circle := χ u
  have inj : ι.Injective := fun u v e => by_contra fun n =>
    (sep _ (div_ne_one.2 n)).elim fun χ h => h (by simpa [div_eq_one] using congrFun e χ)
  have := isCompact_iff_compactSpace.1 k
  have := Metric.instTietzeExtensionClosedBall.{0} ℂ (0 : ℂ) pos
  obtain ⟨F, b, e⟩ := ContinuousMap.exists_extension_forall_mem (t := Metric.closedBall 0 B)
    (Continuous.isClosedEmbedding (f := fun u : K => ι u) (by fun_prop)
      (inj.comp Subtype.val_injective)) ⟨(g ·), by fun_prop⟩ (by simp [le])
  let S : Set C((G →ₜ* Circle) → Circle, ℂ) := range fun χ => ⟨(· χ), by fun_prop⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (StarAlgebra.adjoin ℂ S) fun x y n =>
      have ⟨χ, h⟩ := Function.ne_iff.1 n
      ⟨_, ⟨_, StarAlgebra.subset_adjoin _ _ ⟨χ, rfl⟩, rfl⟩, fun e => h (Circle.ext e)⟩
  obtain ⟨P, m, d⟩ := Metric.mem_closure_iff.1 (top.ge (x := F) trivial) ε ε₀
  have d (u) := (ContinuousMap.dist_apply_le_dist (ι u)).trans d.le
  refine ⟨P ∘ ι, ?_,
    fun u => (norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 (d u))).trans (by simpa using b _),
    fun u h => ?_⟩
  swap
  · rw [← dist_eq_norm, ← show F (ι u) = g u from congr($e ⟨u, h⟩)]
    exact d u
  refine Submodule.span_induction
    (p := fun (P : C((G →ₜ* Circle) → Circle, ℂ)) _ => ⇑P ∘ ι ∈ Submodule.span ℂ _)
    (fun P m => Submodule.subset_span ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c)
    ((StarAlgebra.adjoin_eq_span (R := ℂ) S).le m)
  induction m using Submonoid.closure_induction with
  | mem P m =>
    obtain ⟨χ, rfl⟩ | ⟨χ, e⟩ := m
    · exact ⟨χ, rfl⟩
    rw [eq_star_of_eq_star e]
    exact ⟨χ⁻¹, funext fun u => Circle.coe_inv_eq_conj (χ u)⟩
  | one => exact ⟨1, rfl⟩
  | mul P Q _ _ a b => exact a.elim fun χ a => b.elim fun η b => ⟨χ * η, congr($a * $b)⟩

private theorem schwartz_le (φ : 𝓢(ℝ, ℂ)) :
    ∃ A > 0, ∀ x, (1 + x ^ 2) * ‖φ x‖ ≤ A * (1 + x ^ 2)⁻¹ := by
  choose A p h using (φ.decay · 0)
  refine ⟨A 0 + 2 * A 2 + A 4, by linarith [p 0, p 2, p 4],
    fun x => (le_mul_inv_iff₀ (by positivity)).2 ?_⟩
  have h (k) : x ^ k * ‖φ x‖ ≤ A k := by grw [le_abs_self (x ^ k)]; simpa using h k x
  linarith [h 0, h 2, h 4]

private theorem exists_approx {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
    {X : Ω → ℝ} {f : Ω → ℂ} (sep : ∀ a ≠ (1 : Ω), ∃ χ : Ω →ₜ* Circle, χ a ≠ 1) (cX : Continuous X)
    (c : Continuous f) (k : HasCompactSupport f) (proper : ∀ a b, IsCompact (X ⁻¹' Icc a b))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧
      ∃ P ∈ Submodule.span ℂ (range fun (χ : Ω →ₜ* Circle) u => (χ u : ℂ)),
        ∀ u, ‖f u - P u * 𝓕 ψ (X u)‖ ≤ ε * (1 + X u ^ 2)⁻¹ := by
  obtain ⟨R, R₀, le⟩ := (k.image cX).isBounded.exists_pos_norm_le
  obtain ⟨ψ, supp, -, -, ne⟩ := exists_kernel R₀
  refine ⟨ψ, supp, ?_⟩
  generalize 𝓕 ψ = φ at ne ⊢
  have ne {u} (m : u ∈ tsupport f) := ne _ (le _ ⟨u, m, rfl⟩)
  have cg : Continuous fun u => f u * (φ (X u))⁻¹ := continuous_of_tsupport fun u m =>
    c.continuousAt.mul ((φ.continuous.comp cX).continuousAt.inv₀ (ne (tsupport_mul_subset_left m)))
  obtain ⟨B, B₀, b⟩ := (k.mul_right.isCompact_range cg).isBounded.exists_pos_norm_le
  have b (u) : ‖f u * (φ (X u))⁻¹‖ ≤ B := b _ ⟨u, rfl⟩
  obtain ⟨A, A₀, a⟩ := schwartz_le φ
  let T := (B + (B + ε / A)) / (ε / A)
  obtain ⟨P, m, far, near⟩ :=
    exists_bounded_trigPolynomial_approx sep cg B₀ b (proper (-T) T) (div_pos pos A₀)
  refine ⟨P, m, fun u => ?_⟩
  have : ‖f u * (φ (X u))⁻¹ - P u‖ ≤ ε / A * (1 + X u ^ 2) := by
    obtain l | l := le_total |X u| T
    · exact (near u (abs_le.1 l)).trans (le_mul_of_one_le_right (by positivity) (by simp [sq_nonneg]))
    exact (norm_sub_le_of_le (b u) (far u)).trans
      ((div_le_iff₀' (by positivity)).1 (l.trans (by nlinarith [sq_abs (X u)])))
  calc _ = ‖f u * (φ (X u))⁻¹ - P u‖ * ‖φ (X u)‖ := by
        rw [← norm_mul, sub_mul, ← div_eq_mul_inv,
          div_mul_cancel_of_imp fun z => image_eq_zero_of_notMem_tsupport (ne · z)]
    _ ≤ ε / A * (A * (1 + X u ^ 2)⁻¹) := by grw [this, mul_assoc, a]
    _ = _ := by field_simp

private theorem weyl {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ ν : Measure Ω} {X : Ω → ℝ} {f : Ω → ℂ}
    (sep : ∀ a ≠ (1 : Ω), ∃ χ : Ω →ₜ* Circle, χ a ≠ 1) (cX : Continuous X)
    (proper : ∀ a b, IsCompact (X ⁻¹' Icc a b)) (hom : ∀ u z, X (u * z⁻¹) = X u - X z)
    (a : Tame μ X) (b : Tame ν X)
    (h : ∀ χ : Ω →ₜ* Circle, ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 ≤ s.re} ∧
      ∀ s, 0 < s.re → G s = laplace μ X (χ ·) s - laplace ν X (χ ·) s)
    (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun z => ∫ u, f (u * z⁻¹) ∂μ - ∫ u, f (u * z⁻¹) ∂ν) (comap X atTop) (𝓝 0) := by
  obtain ⟨A, A₀, ha⟩ := a.bound
  obtain ⟨B, B₀, hb⟩ := b.bound
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, δ₀, lt⟩ := exists_pos_mul_lt (half_pos pos) (A + B)
  obtain ⟨ψ, supp, P, m, le⟩ := exists_approx sep cX c k proper δ₀
  let g (P : Ω → ℂ) (z u) := P (u * z⁻¹) * 𝓕 ψ (X u - X z)
  obtain ⟨cP, i, t⟩ : Continuous P ∧ (∀ {μ}, Tame μ X → ∀ z, Integrable (g P z) μ) ∧
      Tendsto (fun z => ∫ u, g P z u ∂μ - ∫ u, g P z u ∂ν) (comap X atTop) (𝓝 0) := by
    clear le
    induction m using Submodule.span_induction with
    | mem P m =>
      obtain ⟨χ, rfl⟩ := m
      obtain ⟨G, c, e⟩ := h χ
      have d : Continuous fun u => (χ u : ℂ) := by fun_prop
      simp only [g, mul_comm _ (_ : Ω)⁻¹, map_mul, Circle.coe_mul, mul_assoc,
        integral_const_mul, ← mul_sub]
      refine ⟨d, fun a z => (a.integrable d.measurable (by simp) _ _).const_mul _,
        tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
      simpa using
        ((a.wiener_ikehara_of_bounded_spectrum d.measurable (by simp) b c e supp).comp
          (tendsto_comap (f := X))).norm
    | zero => simp [g, continuous_zero, tendsto_const_nhds]
    | add P Q _ _ p q =>
      have e (z) : g (P + Q) z = g P z + g Q z := funext fun _ => add_mul ..
      refine ⟨p.1.add q.1, fun a z => e z ▸ (p.2.1 a z).add (q.2.1 a z), ?_⟩
      simpa only [e, integral_add' (p.2.1 a _) (q.2.1 a _), integral_add' (p.2.1 b _) (q.2.1 b _),
        add_sub_add_comm, add_zero] using p.2.2.add q.2.2
    | smul r P _ p =>
      have e (z) : g (r • P) z = (r * g P z ·) := funext fun _ => mul_assoc ..
      exact ⟨p.1.const_smul r, fun a z => e z ▸ (p.2.1 a z).const_mul r,
        by simpa [e, integral_const_mul, mul_sub] using p.2.2.const_mul r⟩
  filter_upwards [Metric.tendsto_nhds.1 t _ (half_pos pos)] with z l
  have m : Measurable fun u => f (u * z⁻¹) - g P z u := Continuous.measurable (by fun_prop)
  have x := ha (X z) m δ₀.le fun u => by simpa only [hom] using le (u * z⁻¹)
  have y := hb (X z) m δ₀.le fun u => by simpa only [hom] using le (u * z⁻¹)
  have p := integral_add x.1 (i a z)
  have q := integral_add y.1 (i b z)
  simp only [sub_add_cancel, dist_zero_right] at p q l ⊢
  grw [p, q, add_sub_add_comm, norm_add_le, norm_sub_le_of_le x.2 y.2]
  linarith

private theorem exists_circle_hom_ne_one {Q : Type*} [CommGroup Q] [Finite Q]
    {q : Q} (hq : q ≠ 1) : ∃ φ : Q →* Circle, φ q ≠ 1 := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hgm_mem (K : Subgroup Q) (g : Q) : g ^ orderOf (g : Q ⧸ K) ∈ K :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact pow_orderOf_eq_one _)
  have extend_one (K : Subgroup Q) (ψ : K →* Circle) (g : Q) {w : Circle}
      (hw : w ^ orderOf (g : Q ⧸ K) = ψ ⟨g ^ orderOf (g : Q ⧸ K), hgm_mem K g⟩) :
      ∃ (K' : Subgroup Q) (hK : K ≤ K') (hg : g ∈ K') (ψ' : K' →* Circle),
        (∀ x : K, ψ' ⟨x.1, hK x.2⟩ = ψ x) ∧ ψ' ⟨g, hg⟩ = w := by
    let μ : K × Multiplicative ℤ →* Q :=
      ⟨⟨fun p => p.1.1 * g ^ p.2.toAdd, by simp⟩, fun _ _ => by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, toAdd_mul, zpow_add]; ac_rfl⟩
    let Φ : K × Multiplicative ℤ →* Circle :=
      ⟨⟨fun p => ψ p.1 * w ^ p.2.toAdd, by simp⟩, fun _ _ => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, zpow_add]; ac_rfl⟩
    have hker (p : K × Multiplicative ℤ) (hp : μ.rangeRestrict p = 1) : Φ p = 1 := by
      have hμ : p.1.1 * g ^ p.2.toAdd = 1 := congrArg Subtype.val hp
      have hgn : g ^ p.2.toAdd ∈ K := (eq_inv_of_mul_eq_one_right hμ).symm ▸ K.inv_mem p.1.2
      obtain ⟨d, hd⟩ := orderOf_dvd_iff_zpow_eq_one.2
        (show (g : Q ⧸ K) ^ p.2.toAdd = 1 by
          rw [← QuotientGroup.mk_zpow]; exact (QuotientGroup.eq_one_iff _).2 hgn)
      have hk : p.1 = ⟨g ^ orderOf (g : Q ⧸ K), hgm_mem K g⟩ ^ (-d) := Subtype.ext <| by
        rw [eq_inv_of_mul_eq_one_left hμ, hd, zpow_mul, zpow_natCast, ← zpow_neg]
        simp
      show ψ p.1 * w ^ p.2.toAdd = 1
      rw [hk, map_zpow, zpow_neg, hd, zpow_mul, zpow_natCast, hw, inv_mul_cancel]
    let ψ' := μ.rangeRestrict.liftOfSurjective μ.rangeRestrict_surjective ⟨Φ, hker⟩
    have hψ' (p) : ψ' (μ.rangeRestrict p) = Φ p :=
      μ.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ p
    have hK : K ≤ μ.range := fun x hx => ⟨(⟨x, hx⟩, 1), by simp [μ]⟩
    have hg : g ∈ μ.range := ⟨(1, Multiplicative.ofAdd 1), by simp [μ]⟩
    refine ⟨μ.range, hK, hg, ψ', fun x => ?_, ?_⟩
    · exact (congrArg ψ' (Subtype.ext (by simp [μ] : x.1 = μ (x, 1)))).trans
        ((hψ' (x, 1)).trans (by simp [Φ]))
    · exact (congrArg ψ' (Subtype.ext (by simp [μ] : g = μ (1, Multiplicative.ofAdd 1)))).trans
        ((hψ' (1, Multiplicative.ofAdd 1)).trans (by simp [Φ]))
  let m₀ := orderOf (q : Q ⧸ (⊥ : Subgroup Q))
  have hm₀ : 0 < m₀ := orderOf_pos _
  have hm2 : 1 < m₀ := by_contra fun hle => hq <| by
    have hm1 : m₀ = 1 := by omega
    have hq1 : q ^ m₀ = 1 := hgm_mem ⊥ q
    rwa [hm1, pow_one] at hq1
  let w₀ : Circle := Circle.exp (2 * Real.pi / m₀)
  have hw₀ : w₀ ^ m₀ = (1 : (⊥ : Subgroup Q) →* Circle) ⟨q ^ m₀, hgm_mem ⊥ q⟩ := by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm₀.ne'),
      Circle.exp_two_pi, MonoidHom.one_apply]
  have hw₀_ne : w₀ ≠ 1 := fun h => by
    have hpi : 0 < 2 * Real.pi := by positivity
    exact (div_pos hpi (Nat.cast_pos.2 hm₀)).ne' <|
      Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
        ⟨by positivity, div_lt_self hpi (Nat.one_lt_cast.2 hm2)⟩ ⟨le_rfl, hpi⟩
        (h.trans Circle.exp_zero.symm)
  obtain ⟨K₀, -, hqK₀, ψ₀, -, hψ₀q⟩ := extend_one ⊥ 1 q hw₀
  obtain ⟨K, ⟨hqK, ψ, hψq⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (P := fun K : Subgroup Q => ∃ (hqK : q ∈ K) (ψ : K →* Circle), ψ ⟨q, hqK⟩ ≠ 1)
    ⟨K₀, hqK₀, ψ₀, by rwa [hψ₀q]⟩
  have hall (g : Q) : g ∈ K := by_contra fun hg => by
    let m := orderOf (g : Q ⧸ K)
    let w : Circle := Circle.exp (Complex.arg (ψ ⟨g ^ m, hgm_mem K g⟩ : ℂ) / m)
    have hw : w ^ m = ψ ⟨g ^ m, hgm_mem K g⟩ := by
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (orderOf_pos _).ne')]
      exact Circle.ext (by simp)
    obtain ⟨K', hK, hg', ψ', hψ', -⟩ := extend_one K ψ g hw
    exact hg (hmax ⟨hK hqK, ψ', (hψ' ⟨q, hqK⟩).trans_ne hψq⟩ hK hg')
  exact ⟨⟨⟨fun g => ψ ⟨g, hall g⟩, map_one ψ⟩, fun a b => map_mul ψ ⟨a, hall a⟩ ⟨b, hall b⟩⟩, hψq⟩

variable [Facts ℚ]

theorem exists_char_class (a : Class ℚ) (n : a ≠ 1) : ∃ χ : Class ℚ →ₜ* Circle, χ a ≠ 1 := by
  by_cases z : pos a = 0
  swap
  · exact ⟨normChar (Real.pi / pos a),
      fun e => Circle.exp_pi_ne_one (div_mul_cancel₀ Real.pi z ▸ e)⟩
  obtain ⟨N, hN, hU⟩ := Facts.exists_U_subset (K := ℚ) (compl_singleton_mem_nhds n.symm)
  let G : Subgroup (Class ℚ) := ⟨⟨⟨pos ⁻¹' {0}, by simp +contextual⟩, by simp⟩, by simp⟩
  have : CompactSpace G :=
    isCompact_iff_compactSpace.1 (Facts.isCompact_preimage_pos isCompact_singleton)
  let H : Subgroup G := (U ℚ N).comap G.subtype
  have hH_open : IsOpen (H : Set G) := by
    let O : Set (Idele ℚ) :=
      {x | ‖(inf Rat.infinitePlace x).1 - 1‖ < 1 ∧ (∀ v : Place ℚ, ‖(fin v x).1‖ = 1) ∧
        x.1 - 1 ∈ multiples ℚ N}
    have hO_mem : O ∈ 𝓝 (1 : Idele ℚ) :=
      Filter.inter_mem
        (((Units.continuous_val.comp (continuous_inf Rat.infinitePlace)).sub
          continuous_const).norm.tendsto' 1 0 (by simp) (Iio_mem_nhds one_pos))
        (Filter.inter_mem units_nhds
          ((Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self _)
            ((isOpen_multiples hN).mem_nhds (zero_mem _))))
    have hV_mem : (QuotientGroup.mk '' O : Set (Class ℚ)) ∈ 𝓝 (1 : Class ℚ) :=
      QuotientGroup.isOpenMap_coe.image_mem_nhds hO_mem
    refine H.isOpen_of_mem_nhds (g := 1)
      (Filter.mem_of_superset (continuous_subtype_val.tendsto 1 hV_mem) ?_)
    rintro ⟨c, hc⟩ ⟨x, ⟨harch, hfin1, hmult⟩, rfl⟩
    have hinorm : inorm x = 1 := by
      rw [inorm_eq_exp, show pos (x : Class ℚ) = 0 from hc, neg_zero, Real.exp_zero]
    have harch1 : arch x.1 = 1 := arch_eq_one_iff.2 fun w => by
      obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
      rw [inorm_apply, finprod_eq_one_of_forall_eq_one hfin1, mul_one,
        Fintype.prod_unique] at hinorm
      change ‖(inf Rat.infinitePlace x).1‖ ^ Rat.infinitePlace.mult = 1 at hinorm
      rw [Rat.isReal_infinitePlace.mult_eq_one, pow_one] at hinorm
      let e := InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
      have hiso := InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        Rat.isReal_infinitePlace
      have hr_abs : |e (inf Rat.infinitePlace x).1| = 1 := by
        rw [← Real.norm_eq_abs, hiso.norm_map_of_map_zero (map_zero e), hinorm]
      have hr_sub : |e (inf Rat.infinitePlace x).1 - 1| < 1 := by
        rw [← Real.norm_eq_abs,
          show e (inf Rat.infinitePlace x).1 - 1 = e ((inf Rat.infinitePlace x).1 - 1) by simp,
          hiso.norm_map_of_map_zero (map_zero e)]
        exact harch
      have hr1 : e (inf Rat.infinitePlace x).1 = 1 :=
        ((abs_eq zero_le_one).1 hr_abs).resolve_right fun h => by
          rw [h] at hr_sub
          norm_num at hr_sub
      exact Units.ext (hiso.injective (hr1.trans (map_one e).symm))
    exact ⟨x, mem_level.2 ⟨harch1, fun v => ⟨hfin1 v, by simpa using hmult v⟩⟩, rfl⟩
  let _ : CommGroup (G ⧸ H) := QuotientGroup.Quotient.commGroup H
  have : DiscreteTopology (G ⧸ H) :=
    discreteTopology_of_isOpen_singleton_one <|
      (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.1
        (by convert hH_open; ext g; simp [QuotientGroup.eq_one_iff])
  have : Finite (G ⧸ H) := finite_of_compact_of_discrete
  let aG : G := ⟨a, z⟩
  obtain ⟨φ, hφ⟩ := exists_circle_hom_ne_one (q := (aG : G ⧸ H))
    fun e => hU ((QuotientGroup.eq_one_iff aG).1 e) rfl
  let f : Class ℚ →ₜ* G :=
    ⟨.mk' (fun c => ⟨c / real ℚ (pos c), by simp [G]⟩)
        fun x y => by simp [real_add, mul_div_mul_comm],
      continuous_induced_rng.2 (by fun_prop : Continuous fun c => c / real ℚ (pos c))⟩
  let q : G →ₜ* G ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  let φc : (G ⧸ H) →ₜ* Circle := ⟨φ, continuous_of_discreteTopology⟩
  refine ⟨φc.comp (q.comp f), ?_⟩
  have hfa : f a = aG := Subtype.ext (by change a / real ℚ (pos a) = a; simp [z])
  change φ (QuotientGroup.mk' H (f a)) ≠ 1
  rw [hfa]
  exact hφ

theorem equidistribution : HeckeEquidistribution ℚ := fun f c k => by
  have t := weyl (f := (f ·)) exists_char_class continuous_pos
    (fun _ _ => Facts.isCompact_preimage_pos isCompact_Icc)
    (by simp [sub_eq_add_neg]) tame_primes (tame_half ℚ)
    exists_continuousOn_laplace_sub (by fun_prop) (k.comp_left Complex.ofReal_zero)
  simp only [integral_complex_ofReal, ← Complex.ofReal_sub] at t
  obtain ⟨y, b⟩ := k.bddBelow_image continuous_pos.continuousOn
  refine tendsto_sub_nhds_zero_iff.1 ((tendsto_ofReal_iff.1 t).congr'
    (((eventually_gt_atTop (-y)).comap pos).mono fun z l => ?_))
  dsimp only
  rw [integral_primes, half, setIntegral_eq_integral_of_forall_compl_eq_zero fun u n => ?_,
    integral_mul_right_eq_self]
  rfl
  exact image_eq_zero_of_notMem_tsupport fun m => by
    have := b ⟨_, m, rfl⟩
    simp at this n
    linarith

theorem hasCompactSupport_comp {Y : Type} [TopologicalSpace Y] {q : Class ℚ → Y} {X : Y → ℝ}
    (c : Continuous X) (e : ∀ z, X (q z) = pos z) {f : Y → ℝ} (k : HasCompactSupport f) :
    HasCompactSupport fun z => f (q z) :=
  .intro (Facts.isCompact_preimage_pos (k.image c)) fun z n =>
    image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, e z⟩

theorem tendsto_flow {Z : Flow} (q : Onto ℚ Z) (f : Z → ℝ) (c : Continuous f)
    (k : HasCompactSupport f) :
    Tendsto (fun z => ∑' v : DegOne ℚ,
        Real.log (pnorm v.1) / pnorm v.1 * f (q.map (primeClass v.1) * z⁻¹))
      (comap Z.pos atTop) (𝓝 (∫ u, f u)) := by
  have p := Facts.measurePreserving q
  rw [← map_comap_of_surjective q.surjective (comap _ _), tendsto_map'_iff, comap_comap,
    ← p.map_eq, integral_map p.aemeasurable c.aestronglyMeasurable]
  simpa [Function.comp_def] using
    equidistribution _ (c.comp q.map.continuous) (hasCompactSupport_comp Z.continuous_pos q.pos_map k)

theorem tendsto_window {h : ℝ} (p : 0 ≤ h) :
    Tendsto (fun a => primeMass {v : DegOne ℚ | Real.log (pnorm v.1) ∈ Ioc a (a + h)})
      atTop (𝓝 h) := by
  have hpush (f : ℝ → ℝ) (c : Continuous f) (k : HasCompactSupport f) :
      Tendsto (fun a => ∑' v : DegOne ℚ,
          Real.log (pnorm v.1) / pnorm v.1 * f (Real.log (pnorm v.1) - a))
        atTop (𝓝 (∫ u, f u)) := by
    have mp := Facts.measurePreserving_pos (K := ℚ)
    rw [← mp.map_eq, integral_map mp.aemeasurable c.aestronglyMeasurable]
    simpa [Function.comp_def, sub_eq_add_neg] using
      (equidistribution _ (c.comp continuous_pos)
        (hasCompactSupport_comp continuous_id (fun _ => rfl) k)).comp
        (f := real ℚ) (x := atTop) (by simp [Function.comp_def, Tendsto, ← map_le_iff_le_comap])
  have hsum (a : ℝ) {f : ℝ → ℝ} (k : HasCompactSupport f) :
      Summable fun v : DegOne ℚ =>
        Real.log (pnorm v.1) / pnorm v.1 * f (Real.log (pnorm v.1) - a) :=
    k.bddAbove.elim fun y by_ => summable_of_hasFiniteSupport <|
      (finite_log_le ℚ (y + a)).subset fun _ hv =>
        sub_le_iff_le_add.1 (by_ (subset_tsupport f (right_ne_zero_of_mul hv)))
  have heq (a : ℝ) :
      primeMass {v : DegOne ℚ | Real.log (pnorm v.1) ∈ Ioc a (a + h)} =
        ∑' v : DegOne ℚ,
          Real.log (pnorm v.1) / pnorm v.1 * (Ioc 0 h).indicator 1 (Real.log (pnorm v.1) - a) := by
    rw [primeMass, finsum_mem_def, ← tsum_eq_finsum (L := .unconditional _)
      (((finite_log_le ℚ (a + h)).subset fun _ m => m.2).subset support_indicator_subset)]
    refine tsum_congr fun v => ?_
    by_cases m : Real.log (pnorm v.1) ∈ Ioc a (a + h)
    · rw [indicator_of_mem (show v ∈ _ from m),
        indicator_of_mem (show Real.log (pnorm v.1) - a ∈ Ioc 0 h from
          ⟨sub_pos.2 m.1, sub_le_iff_le_add'.2 m.2⟩), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (show v ∉ _ from m),
        indicator_of_notMem fun k => m ⟨sub_pos.1 k.1, sub_le_iff_le_add'.1 k.2⟩, mul_zero]
  have hsuppIoc : HasCompactSupport ((Ioc 0 h).indicator (1 : ℝ → ℝ)) :=
    .intro isCompact_Icc fun _ hx => indicator_of_notMem (fun m => hx ⟨m.1.le, m.2⟩) _
  have htrap {l r δ : ℝ} (hlr : l ≤ r) (hδ : 0 < δ) :
      ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧
        (Icc l r).indicator 1 ≤ f ∧ f ≤ (Icc (l - δ) (r + δ)).indicator 1 ∧
        r - l ≤ ∫ x, f x ∧ ∫ x, f x ≤ r - l + 2 * δ := by
    let f (x : ℝ) : ℝ := max 0 (min 1 (min ((x - (l - δ)) / δ) ((r + δ - x) / δ)))
    have hf_cont : Continuous f := by unfold f; fun_prop
    have hf_zero {x : ℝ} (hx : x ∉ Icc (l - δ) (r + δ)) : f x = 0 :=
      max_eq_left <| (min_le_right _ _).trans <| (not_and_or.1 hx).elim
        (fun h => (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
        (fun h => (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    have hf_supp : HasCompactSupport f := .intro isCompact_Icc fun _ => hf_zero
    have hlo : (Icc l r).indicator 1 ≤ f := indicator_le' (fun x hx =>
      le_max_of_le_right (le_min le_rfl (le_min ((one_le_div hδ).2 (by linarith [hx.1]))
        ((one_le_div hδ).2 (by linarith [hx.2]))))) fun _ _ => le_max_left _ _
    have hhi : f ≤ (Icc (l - δ) (r + δ)).indicator 1 :=
      le_indicator (fun _ _ => max_le zero_le_one (min_le_left _ _)) fun _ hx => (hf_zero hx).le
    have hfi : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hIcc (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) volume :=
      (integrableOn_const (by simp : volume (Icc a b) ≠ ⊤)).integrable_indicator measurableSet_Icc
    refine ⟨f, hf_cont, hf_supp, hlo, hhi, ?_, ?_⟩
    · have := integral_mono (hIcc l r) hfi hlo
      rwa [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le hlr] at this
    · have := integral_mono hfi (hIcc (l - δ) (r + δ)) hhi
      rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)] at this
      linarith
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hneg | hnonneg
    · exact .of_forall fun _ => hneg.trans_le (primeMass_nonneg _)
    · let δ := (h - b) / 5
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨f, fc, fs, -, hhi, hint_lo, -⟩ :=
        htrap (l := 2 * δ) (r := h - 2 * δ) (by dsimp only [δ]; linarith) hδ
      have hlt : b < ∫ x, f x := by dsimp only [δ] at hint_lo; linarith
      filter_upwards [(hpush f fc fs).eventually_const_lt hlt] with a ha
      refine ha.trans_le (heq a ▸ (hsum a fs).tsum_le_tsum (fun v => ?_) (hsum a hsuppIoc))
      gcongr
      exact (hhi _).trans (indicator_le_indicator_of_subset (t := Ioc 0 h)
        (fun x (hx : x ∈ Icc (2 * δ - δ) (h - 2 * δ + δ)) =>
          ⟨by linarith [hx.1], by linarith [hx.2]⟩) zero_le_one _)
  · let δ := (b - h) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨f, fc, fs, hlo, -, -, hint_hi⟩ := htrap p hδ
    have hlt : ∫ x, f x < b := by dsimp only [δ] at hint_hi; linarith
    filter_upwards [(hpush f fc fs).eventually_lt_const hlt] with a ha
    refine ha.trans_le' (heq a ▸ (hsum a hsuppIoc).tsum_le_tsum (fun v => ?_) (hsum a fs))
    gcongr
    exact (indicator_le_indicator_of_subset Ioc_subset_Icc_self zero_le_one _).trans (hlo _)

theorem mertens (ε : ℝ) (p : 0 < ε) : ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b →
    |primeMass {v : DegOne ℚ | Real.log (pnorm v.1) ∈ Ioc a b} - (b - a)| ≤ ε * (b - a + 1) := by
  let M (a b : ℝ) := primeMass {v : DegOne ℚ | Real.log (pnorm v.1) ∈ Ioc a b}
  have add {a b c} (x : a ≤ b) (y : b ≤ c) : M a c = M a b + M b c := by
    simp only [M, ← Ioc_union_Ioc_eq_Ioc x y]
    exact finsum_mem_union ((Ioc_disjoint_Ioc_of_le le_rfl).preimage _)
      ((finite_log_le ℚ b).subset fun _ m => m.2)
      ((finite_log_le ℚ c).subset fun _ m => m.2)
  have M₀ (a b) : 0 ≤ M a b := primeMass_nonneg _
  obtain ⟨h, h₀, lt⟩ := exists_pos_mul_lt p (1 + ε)
  obtain ⟨y, near⟩ : ∃ y, ∀ a ≥ y, |M a (a + h) - h| < ε * h :=
    Metric.tendsto_atTop.1 (tendsto_window h₀.le) _ (mul_pos p h₀)
  refine eventually_atTop.2 ⟨y, fun a ge b le => show |M a b - _| ≤ _ from ?_⟩
  obtain ⟨n, u⟩ := exists_lt_nsmul h₀ (b - a)
  induction n generalizing a with
  | zero => rw [zero_smul] at u; linarith
  | succ n ih =>
    obtain ⟨_, _⟩ := abs_lt.1 (near a ge)
    obtain c | c := le_total b (a + h)
    · refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [add le c, M₀ a b, M₀ b (a + h)]
    obtain ⟨_, _⟩ := abs_le.1 (ih (a + h) (by linarith) c (by rw [succ_nsmul] at u; linarith))
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [add (by linarith : a ≤ a + h) c]

instance instPrimeFactsRat : PrimeFacts ℚ where
  equidistribution := equidistribution
  tendsto_flow := tendsto_flow
  mertens := mertens
  exists_prime c l := by
    have p := Real.log_pos l
    filter_upwards [Real.tendsto_log_atTop.eventually ((tendsto_window p.le).eventually_ne p.ne'),
      eventually_gt_atTop 0] with x n x₀
    obtain ⟨v, ⟨a, b⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero n
    have : (0 : ℝ) < pnorm v.1 := mod_cast v.2.pos
    rw [add_comm, ← Real.log_mul (by positivity) x₀.ne'] at b
    exact ⟨v, (Real.log_lt_log_iff x₀ this).1 a, (Real.log_le_log_iff this (by positivity)).1 b⟩

end GaussianFoundations.HeckeCharacters₂
