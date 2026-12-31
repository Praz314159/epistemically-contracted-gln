import GaussianModel.Foundations.Theta.MatrixAction
import GaussianModel.Foundations.Theta.Defs
import GaussianModel.Foundations.Slopes.Degree
import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Sheaves.Reduction.Primes

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Reduction Filter
open Ideles (Place pnorm)
open scoped Nat
variable {L : Lin} [World L] (𝓜 : LargeMatrices L) {ι κ : Type} {a : Big κ ι} {p : Place}

theorem log_pnorm_pos (p : Place) : 0 < Real.log (pnorm p) := Real.log_pos (mod_cast Ideles.one_lt_pnorm p)

theorem abs_le_of_valuation {x : ℚ} {k : ℤ} (h : Rat.padicValuation p.1 x ≤ .exp k) :
    Spot.abs (some p) x ≤ Real.exp (k * Real.log (pnorm p)) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log (Ideles.pnorm_pos p), Real.rpow_intCast]
  change (padicNorm p.1 x : ℝ) ≤ (p.1 : ℝ) ^ k
  rw [← Padic.eq_padicNorm, Padic.norm_le_pow_iff_norm_lt_pow_add_one, Padic.norm_lt_zpow_iff_mulValuation_lt_exp]
  have hval : Padic.mulValuation (x : ℚ_[p.1]) = Rat.padicValuation p.1 x := by
    rw [← Padic.comap_mulValuation_eq_padicValuation]; rfl
  rw [hval]
  rcases eq_or_ne (Rat.padicValuation p.1 x) 0 with h0 | hne
  · rw [h0]; simp
  · obtain ⟨v, hv⟩ := WithZero.ne_zero_iff_exists.1 hne
    rw [← hv] at h ⊢
    simp only [WithZero.exp, WithZero.coe_lt_coe, WithZero.coe_le_coe] at h ⊢
    exact Int.lt_add_one_iff.2 h

theorem abs_term (j r t e : ℕ) (c : ℚ) : |(((-1) ^ j * r.choose t * c ^ e : ℚ) : ℝ)| ≤ 2 ^ r * |(c : ℝ)| ^ e := by
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_pow]
  exact mul_le_mul_of_nonneg_right (mod_cast r.choose_le_two_pow t) (pow_nonneg (abs_nonneg _) e)

theorem valuation_natCast (p : Place) (n : ℕ) : Rat.padicValuation p.1 (n : ℚ) ≤ 1 := by
  rw [← Int.cast_natCast, Rat.padicValuation_cast]; exact Int.padicValuation_le_one _ _

theorem valuation_term (p : Place) (j r t e : ℕ) (c : ℚ) :
    Rat.padicValuation p.1 ((-1) ^ j * r.choose t * c ^ e) ≤ Rat.padicValuation p.1 c ^ e := by
  simpa using mul_le_of_le_one_left' (valuation_natCast p _)

theorem eventually_abs_le (c : ℚ) : ∀ᶠ D : Spot →₀ ℝ in atTop, ∀ v : Spot, v.abs c ≤ Real.exp (D v) := by
  have f : (Function.support fun v : Spot => Real.log (max 1 (v.abs c))).Finite := by
    refine (((c.den.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).image some).insert none).subset ?_
    rintro (_ | p) h
    · simp
    · refine .inr ⟨p, Nat.mem_primeFactors.2 ⟨p.2, by_contra fun hnd => h ?_, c.den_nz⟩, rfl⟩
      have h1 : Spot.abs (some p) c ≤ 1 := by
        change (padicNorm p.1 c : ℝ) ≤ 1
        rw [← Padic.eq_padicNorm]
        exact Padic.norm_rat_le_one hnd
      simp [max_eq_left h1]
  filter_upwards [eventually_ge_atTop (.ofSupportFinite _ f)] with D h v
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by simp)).1 (h v))

theorem admissible_of_terms {σ : Type} [Finite σ] (c : σ → ℚ) (M : ℕ)
    (h : ∀ n k i, ∃ s, ∃ j r t e : ℕ, a n k i = (-1) ^ j * r.choose t * c s ^ e ∧ r ≤ M * n ! ∧ e ≤ M * n !) : Admissible a := by
  obtain ⟨D, p, h2, hc⟩ := ((eventually_ge_atTop 0).and ((eventually_abs_le (2 : ℚ)).and
    (eventually_all.2 fun s => eventually_abs_le (c s)))).exists
  refine ⟨(2 * M : ℝ) • D, fun v n k i => ?_⟩
  obtain ⟨s, j, r, t, e, q, hr, he⟩ := h n k i
  have o : 1 ≤ Real.exp (D v) := Real.one_le_exp (p v)
  calc v.abs (a n k i) ≤ Real.exp (D v) ^ r * v.abs (c s) ^ e := by
        rw [q]; cases v with
        | none =>
          refine (abs_term ..).trans ?_
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (abs_nonneg _) _)
          simpa [Spot.abs] using h2 none
        | some p =>
          change (padicNorm p.1 _ : ℝ) ≤ _
          rw [← Padic.eq_padicNorm]
          push_cast
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Padic.eq_padicNorm]
          exact mul_le_mul_of_nonneg_right ((Ideles.norm_nat_le p _).trans (one_le_pow₀ o))
            (pow_nonneg (Rat.cast_nonneg.2 (padicNorm.nonneg _)) _)
    _ ≤ Real.exp (D v) ^ (M * n !) * Real.exp (D v) ^ (M * n !) :=
      mul_le_mul (pow_le_pow_right₀ o hr) ((pow_le_pow_left₀ (v.abs_nonneg _) (hc s v) _).trans (pow_le_pow_right₀ o he))
        (pow_nonneg (v.abs_nonneg _) _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.exp_nat_mul]; simp; ring

variable [Fintype ι] [Fintype κ] {D : Spot →₀ ℝ}

theorem rel_plot (x y) : (plot 𝓜 a).Rel x y ↔ op 𝓜 a x = y := mem_plot
theorem bundle_plot : Bdl (plot 𝓜 a) := class_plot 𝓜.bdl_graph

theorem deg_plot (h : ∀ (v : Spot) n k i, v.abs (a n k i) ≤ Real.exp (D v * n !)) :
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓜.div D) (plot 𝓜 a) = 0 := by
  let E : L.Div := Finsupp.linearCombination ℝ 𝓜.div D
  let R : L.Sub (ι ⊕ ((κ × ι) × (Unit ⊕ Unit))) :=
    (⊤ : L.Sub ι).prod (pi fun p : κ × ι => 𝓜.graph (block a p.1 p.2))
  let D_R : ι ⊕ ((κ × ι) × (Unit ⊕ Unit)) → L.Div :=
    Sum.elim (fun _ => 0) fun p => Sum.elim (fun _ => 0) (fun _ => E) p.2
  have hR : Bdl R := Bdl.prod Bdl.top (Bdl.pi fun _ => 𝓜.bdl_graph _)
  have hdegR : deg D_R R = 0 := by
    rw [deg_prod _ _ Bdl.top (Bdl.pi fun _ => 𝓜.bdl_graph _), deg_pi _ fun _ => 𝓜.bdl_graph _, deg_top]
    simp only [map_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun p _ => 𝓜.deg_graph fun v c l =>
      .of_forall fun n _ _ => by rw [block_val ⟨D, h⟩]; exact (h ..).trans (by gcongr)
  let δ : Mat (ι ⊕ ((κ × ι) × (Unit ⊕ Unit))) (κ × ι) :=
    .pull (fun p => .inl p.2) - .pull (fun p => .inr (p, .inl ()))
  have hδ : δ.Integral D_R 0 := .sub (.pull fun _ => le_rfl) (.pull fun _ => le_rfl)
  have hδ_top : R.map δ = ⊤ := top_unique fun z _ =>
    ⟨Sum.elim 0 fun q => Sum.elim (fun _ => -z q.1) (fun _ => 𝓜.act (block a q.1.1 q.1.2) (-z q.1)) q.2,
      by simp [R, 𝓜.mem_graph], by ext p; simp [δ]⟩
  have hlow1 : 0 ≤ deg D_R (R ⊓ ker δ) := by
    have h1 := deg_exact hδ hR
    rw [hdegR, hδ_top, deg_top] at h1
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at h1
    exact h1
  let π : Mat (ι ⊕ ((κ × ι) × (Unit ⊕ Unit))) (ι ⊕ κ) :=
    .pair .fst (.of (fun v k => ∑ i, v (.inr ((k, i), .inr ()))) fun g x k => by simp [map_sum])
  have hπ : π.Integral D_R (Sum.elim (fun _ => 0) fun _ => E) :=
    Mat.Integral.fst.pair fun k x hx => by
      simp only [Mat.of_app]
      exact Finset.sum_eq_zero fun i _ => hx (.inr ((k, i), .inr ())) le_rfl
  have hπ_map : (R ⊓ ker δ).map π = plot 𝓜 a := by
    ext w
    constructor
    · rintro ⟨v, ⟨hvR, hvδ⟩, rfl⟩
      rw [mem_plot]
      ext k
      simp only [π, Mat.pair_app, Mat.pull_app, Mat.of_app, Sum.elim_inl, Sum.elim_inr, op_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : v (.inr ((k, i), .inl ())) = v (.inl i) :=
        (sub_eq_zero.1 (by simpa [δ] using congrFun hvδ (k, i))).symm
      have h2 := (𝓜.mem_graph (block a k i) _).1 ((mem_pi.1 (mem_prod.1 hvR).2) (k, i))
      simpa [h1] using h2
    · intro hw
      rw [mem_plot] at hw
      refine ⟨Sum.elim (fun i => w (.inl i)) fun q =>
        Sum.elim (fun _ => w (.inl q.1.2)) (fun _ => 𝓜.act (block a q.1.1 q.1.2) (w (.inl q.1.2))) q.2,
        ⟨by simp [R, 𝓜.mem_graph], by ext p; simp [δ]⟩, ?_⟩
      ext (i | k)
      · simp [π]
      · simpa [π, op_apply] using congrFun hw k
  have hπ_inj : ∀ v ∈ R ⊓ ker δ, π.app v = 0 → v = 0 := by
    intro v ⟨hvR, hvδ⟩ hz
    have hx : ∀ i, v (.inl i) = 0 := fun i => by simpa [π] using congrFun hz (.inl i)
    ext (i | ⟨p, ⟨⟩ | ⟨⟩⟩)
    · exact hx i
    · have := congrFun hvδ p
      simpa [δ, hx, sub_eq_zero] using this
    · have h1 : v (.inr (p, .inl ())) = 0 := by
        have := congrFun hvδ p
        simpa [δ, hx, sub_eq_zero] using this
      have h2 := (𝓜.mem_graph (block a p.1 p.2) _).1 ((mem_pi.1 (mem_prod.1 hvR).2) p)
      simpa [h1] using h2.symm
  have hlow2 : deg D_R (R ⊓ ker δ) ≤ deg (Sum.elim (fun _ => 0) fun _ => E) (plot 𝓜 a) := by
    rw [← hπ_map]
    exact deg_le_map hπ (by in_class) hπ_inj
  have hup : deg (Sum.elim (fun _ => 0) fun _ => E) (plot 𝓜 a) ≤ 0 := by
    have h1 := deg_le_map (.fst (D := fun _ => 0) (E := fun _ => E)) (bundle_plot 𝓜 (a := a)) fun x hx z => by
      have hx0 : (fun i => x (.inl i)) = 0 := by simpa using z
      have hy0 : (fun k => x (.inr k)) = 0 := by
        have := mem_plot.1 hx
        rw [hx0, map_zero] at this
        exact this.symm
      ext (i | k)
      · exact congrFun hx0 i
      · exact congrFun hy0 k
    rw [graph_map_fst (rel_plot 𝓜), deg_top] at h1
    simpa using h1
  linarith

theorem ht_image_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ n k i, |(a n k i : ℝ)| ≤ Real.exp (b * n !))
    (h' : ∀ (p : Place) n k i, Rat.padicValuation p.1 (a n k i) ≤ 1) : ht (image 𝓜 a ⊤) ≤ Nat.card ι * b := by
  have d := deg_plot 𝓜 (a := a) (D := .single none b) fun v n k i => by
    cases v
    · simpa [Spot.abs] using h n k i
    · simpa using abs_le_of_valuation (k := 0) (h' _ n k i)
  rw [deg, sub_eq_zero, Finsupp.linearCombination_single] at d
  rw [image, Lin.Sub.comap_top, inf_top_eq]
  refine (ht_map_le _ (bundle_plot 𝓜)).trans (d.ge.trans ((vol_mono (D' := fun _ => b • 𝓜.div none) ?_ _).trans ?_))
  · rintro (_ | _); exacts [prime_nonneg _ _ hb, le_rfl]
  · simp [rk_graph (rel_plot 𝓜), 𝓜.divisorDegree_div]

private theorem exists_poles (ha : Admissible a) (e : ℕ) (h : ∀ n k i, Rat.padicValuation p.1 (a n k i) ≤ .exp (-(e * n !))) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ U, U ⊓ Δ • 𝓜.div p = 0 ∧ deg (Sum.elim (fun _ => 0) fun _ => U - (e * Real.log (pnorm p)) • 𝓜.div p) (plot 𝓜 a) = 0 := by
  classical
  obtain ⟨D, hD⟩ := ha
  refine ⟨Finsupp.linearCombination ℝ 𝓜.div ((D ⊔ 0).erase p), ?_, ?_⟩
  · rw [inf_comm]
    refine inf_sum_eq_zero (prime_nonneg _ _ hΔ) fun v m => ?_
    have n : v ≠ p := by rintro rfl; simp at m
    exact prime_inf _ hΔ (by simp [n]) n.symm
  · have := deg_plot 𝓜 (a := a) (D := (D ⊔ 0).erase (some p) - .single (some p) (e * Real.log (pnorm p))) fun v n k i => by
      obtain rfl | n := eq_or_ne v p
      · exact (abs_le_of_valuation (h ..)).trans (by simp; linarith)
      · exact (hD ..).trans (by gcongr; simp [n])
    rwa [map_sub, Finsupp.linearCombination_single] at this

variable [Reductions L] {Δ : ℝ}

theorem reduces (ha : Admissible a) (h : ∀ n k i, Rat.padicValuation p.1 (a n k i) ≤ 1) (hΔ : 0 < Δ) :
    ∃ u, Reduces (red (Δ • 𝓜.div p)) (op 𝓜 a) u := by
  obtain ⟨U, i, d⟩ := exists_poles 𝓜 ha 0 (p := p) (by simpa using h) hΔ.le
  exact ⟨_, reduces_of_deg (rel_plot 𝓜) (bundle_plot 𝓜) (d.trans (by simp)) i (fun _ => neg_nonpos.2 (i ▸ inf_le_left)) (by simp)⟩

theorem reduces_zero (ha : Admissible a) {e : ℕ} (h : ∀ n k i, Rat.padicValuation p.1 (a n k i) ≤ .exp (-(e * n !))) (hΔ : 0 < Δ)
    (l : Δ ≤ e * Real.log (pnorm p)) : Reduces (red (Δ • 𝓜.div p)) (op 𝓜 a) fun _ => 0 := by
  obtain ⟨U, i, d⟩ := exists_poles 𝓜 ha e h hΔ.le
  refine reduces_zero_of_deg (rel_plot 𝓜) (bundle_plot 𝓜) (d.trans (by simp)) i (fun _ => neg_nonpos.2 (i ▸ inf_le_left))
    (fun _ => sub_le_sub_left (sub_nonneg.1 ?_) _) (posDiv_prime _ _ hΔ)
  exact (prime_nonneg 𝓜.toPrimeDivisors p (sub_nonneg.2 l)).trans_eq (sub_smul _ _ (𝓜.div p))

end GaussianFoundations.Theta.Bubble