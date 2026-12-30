import GaussianModel.Foundations.Theta.FaithfulCodes

noncomputable section
namespace BlindWaist7
open GaussianFoundations GaussianFoundations.Theta Filter Topology MeasureTheory
open Ideles hiding Class

variable {K : Type} [Field K] [NumberField K] [PrimeFacts K]

theorem weilBound_of_flows
    (H : ∀ N ≠ 0, ∃ (Z : Flow) (q : Onto K Z),
      (primes q (.refl _)).WeilInequality ∧ ∀ u, q.map u = 1 → u ∈ U K N) :
    WeilBound K := by
  intro χ ε hε
  obtain ⟨N, hN, hU⟩ := exists_U_le_ker χ
  obtain ⟨Z, q, hW, hker⟩ := H N hN
  obtain ⟨χ', hχ'⟩ := q.exists_factor χ fun u hu => hU u (hker u hu)
  let W : Set Z := {w | ‖(χ' w : ℂ) - 1‖ < ε ∧ |Z.pos w| < ε}
  have hW_open : IsOpen W :=
    (isOpen_lt ((continuous_subtype_val.comp (map_continuous χ')).sub continuous_const).norm
      continuous_const).inter (isOpen_lt Z.continuous_pos.abs continuous_const)
  have hpre : (fun p : Z × Z => p.1⁻¹ * p.2) ⁻¹' W ∈ 𝓝 ((1 : Z), (1 : Z)) :=
    (continuous_fst.inv.mul continuous_snd).tendsto' (1, 1) 1 (by simp)
      (hW_open.mem_nhds ⟨by simpa using hε, by simpa using hε⟩)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := hpre
  let V : Set Z := V₁ ∩ V₂
  have hV : V ∈ 𝓝 (1 : Z) := Filter.inter_mem hV₁ hV₂
  obtain ⟨ψ, hψ_cont, hψ_supp, hψ_nonneg, hψ_tsupp, hψ_int_pos, hψ_exp_eq, C, hWeil⟩ := hW V hV
  let G : Z → Z → ℝ := fun u σ => Z.exp σ * ψ σ * ψ (σ * u)
  let g : Z → ℝ := fun u => ∫ σ, G u σ
  let f : Ideles.Class K → ℝ := fun u => g (q.map u)
  have hcs {φ : Z → ℝ} (h : ∀ σ, φ σ ≠ 0 → ψ σ ≠ 0) : HasCompactSupport φ :=
    hψ_supp.of_isClosed_subset isClosed_closure
      (closure_minimal (fun σ hσ => subset_tsupport ψ (h σ hσ)) isClosed_closure)
  obtain ⟨M, hM⟩ := hψ_supp.bddAbove_image hψ_cont.continuousOn
  let M' : ℝ := max M 0
  have hψ_le (x : Z) : ψ x ≤ M' := by
    by_cases hx : ψ x = 0
    · simp [hx, M']
    · exact (hM ⟨x, subset_tsupport ψ hx, rfl⟩).trans (le_max_left _ _)
  have hbound_int : Integrable (fun σ => Z.exp σ * ψ σ * M') :=
    ((Z.continuous_exp.mul hψ_cont).mul continuous_const).integrable_of_hasCompactSupport
      (hcs fun σ hσ h0 => hσ (by simp [h0]))
  have hg_cont : Continuous g :=
    continuous_of_dominated
      (fun u => ((Z.continuous_exp.mul hψ_cont).mul
        (hψ_cont.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (fun u => Filter.Eventually.of_forall fun σ => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Z.exp_pos σ).le (hψ_nonneg σ)) (hψ_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hψ_le _) (mul_nonneg (Z.exp_pos σ).le (hψ_nonneg σ)))
      hbound_int
      (Filter.Eventually.of_forall fun σ =>
        continuous_const.mul (hψ_cont.comp (continuous_const.mul continuous_id)))
  have hf_cont : Continuous f := hg_cont.comp (map_continuous q.map)
  have hf_nonneg : 0 ≤ f := fun u =>
    integral_nonneg fun σ =>
      mul_nonneg (mul_nonneg (Z.exp_pos σ).le (hψ_nonneg σ)) (hψ_nonneg _)
  have hf_supp_prop : ∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε := by
    intro u hu
    have hne : ∃ σ, G (q.map u) σ ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by simp [f, g, h])
    obtain ⟨σ, hσ⟩ := hne
    have h1 : σ ∈ V := hψ_tsupp (subset_tsupport ψ fun h => hσ (by simp [G, h]))
    have h2 : σ * q.map u ∈ V := hψ_tsupp (subset_tsupport ψ fun h => hσ (by simp [G, h]))
    have hv := hsub (show (σ, σ * q.map u) ∈ V₁ ×ˢ V₂ from ⟨h1.1, h2.2⟩)
    simpa only [W, Set.mem_preimage, Set.mem_setOf_eq, inv_mul_cancel_left, hχ', q.pos_map] using hv
  have hf_supp : HasCompactSupport f := by
    have hK : IsCompact (pos ⁻¹' Set.Icc (-ε) ε : Set (Ideles.Class K)) :=
      Facts.isCompact_preimage_pos isCompact_Icc
    exact hK.of_isClosed_subset isClosed_closure <|
      closure_minimal (fun u hu => abs_le.1 (hf_supp_prop u hu).2.le) hK.isClosed
  let F : Z → Z → ℝ := fun σ u => ψ σ * (Z.exp (σ * u) * ψ (σ * u))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    ((hψ_cont.comp continuous_fst).mul
      ((Z.continuous_exp.mul hψ_cont).comp (continuous_fst.mul continuous_snd))).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Filter.Eventually.of_forall fun σ => ?_, ?_⟩
    · have hKσ : IsCompact ((fun t => σ⁻¹ * t) '' tsupport ψ) :=
        hψ_supp.image (continuous_const.mul continuous_id)
      have hcsσ : HasCompactSupport (F σ) :=
        hKσ.of_isClosed_subset isClosed_closure <|
          closure_minimal
            (fun u hu => ⟨σ * u, subset_tsupport ψ (fun h => hu (by simp [F, h])), by simp⟩)
            hKσ.isClosed
      exact (continuous_const.mul ((Z.continuous_exp.mul hψ_cont).comp
        (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hcsσ
    · have heq : (fun σ => ∫ u, ‖F σ u‖) = fun σ => ψ σ * ∫ t, Z.exp t * ψ t := by
        ext σ
        have hnn : ∀ u, ‖F σ u‖ = ψ σ * (Z.exp (σ * u) * ψ (σ * u)) := fun u =>
          Real.norm_of_nonneg (mul_nonneg (hψ_nonneg σ) (mul_nonneg (Z.exp_pos _).le (hψ_nonneg _)))
        simp_rw [hnn, integral_const_mul]
        congr 1
        exact integral_mul_left_eq_self (fun t => Z.exp t * ψ t) σ
      dsimp only [Function.uncurry]
      rw [heq]
      exact (hψ_cont.integrable_of_hasCompactSupport hψ_supp).mul_const _
  have hmp : MeasurePreserving q.map := Facts.measurePreserving q
  have hint : ∫ u : Ideles.Class K, Real.exp (pos u) * f u = (∫ σ, ψ σ) ^ 2 := by
    have hmeas : AEStronglyMeasurable (fun u : Z => Z.exp u * g u) (volume.map q.map) := by
      rw [hmp.map_eq]
      exact (Z.continuous_exp.mul hg_cont).aestronglyMeasurable
    calc ∫ u : Ideles.Class K, Real.exp (pos u) * f u
        = ∫ u : Ideles.Class K, (fun z : Z => Z.exp z * g z) (q.map u) := by
          simp only [f, Flow.exp, q.pos_map]
      _ = ∫ u : Z, Z.exp u * g u ∂(volume.map q.map) :=
          (integral_map hmp.measurable.aemeasurable hmeas).symm
      _ = ∫ u : Z, Z.exp u * g u := by rw [hmp.map_eq]
      _ = ∫ u : Z, ∫ σ : Z, F σ u := by
          congr 1; ext u
          dsimp only [g]
          rw [← integral_const_mul]
          congr 1; ext σ
          simp only [F, G, Flow.exp_mul]
          ring
      _ = ∫ σ : Z, ∫ u : Z, F σ u := (integral_integral_swap hF_int).symm
      _ = ∫ σ : Z, ψ σ * ∫ t : Z, Z.exp t * ψ t := by
          congr 1; ext σ
          dsimp only [F]
          rw [integral_const_mul]
          congr 1
          exact integral_mul_left_eq_self (fun t => Z.exp t * ψ t) σ
      _ = (∫ σ : Z, ψ σ) * ∫ t : Z, Z.exp t * ψ t := integral_mul_const _ _
      _ = (∫ σ : Z, ψ σ) ^ 2 := by rw [hψ_exp_eq, sq]
  have hf_ne : f ≠ 0 := fun hf0 =>
    (pow_pos hψ_int_pos 2).ne' (by rw [← hint, hf0]; simp)
  obtain ⟨y, hy⟩ := Filter.eventually_atTop.1 (Filter.eventually_comap.1 hWeil)
  refine ⟨f, hf_cont, hf_supp, hf_nonneg, hf_ne, hf_supp_prop, C, y, fun z hz => ?_⟩
  have hz' := hy (pos z) hz (q.map z) (q.pos_map z)
  have hsqrt : √(Real.exp (pos z)) = Real.exp (pos z / 2) := by
    rw [show Real.exp (pos z) = Real.exp (pos z / 2) ^ 2 by rw [sq, ← Real.exp_add, add_halves],
      Real.sqrt_sq (Real.exp_pos _).le]
  have hlhs : (∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)) =
      ∑' p : DegOne K, Z.pos ((primes q (.refl _)).cls p) *
        ∫ σ, Z.exp σ * ψ σ * ψ (σ * ((primes q (.refl _)).cls p * (q.map z)⁻¹)) := by
    refine tsum_congr fun v => ?_
    simp only [Equiv.refl_apply, q.pos_map, pos_primeClass, f, g, G, map_mul, map_inv]
  rw [hlhs, hint]
  calc _ ≤ (∫ σ, ψ σ) ^ 2 * Z.exp (q.map z) + C * √(Z.exp (q.map z)) := hz'
    _ = Real.exp (pos z) * (∫ σ, ψ σ) ^ 2 + C * Real.exp (pos z / 2) := by
      rw [Flow.exp, q.pos_map, hsqrt, mul_comm ((∫ σ, ψ σ) ^ 2)]

#print axioms weilBound_of_flows
end BlindWaist7
