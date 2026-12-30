import GaussianModel.Foundations.Theta.ThetaCode
import GaussianModel.Foundations.Sheaves.Reduction.Primes
import GaussianModel.Foundations.Ideles.Flow

noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology
open Ideles hiding Class
open scoped BigOperators
variable {L : Lin} [World L] {Z : Flow} {P : Type} {N : ℕ}

@[reducible] def primes [PrimeFacts] (q : Onto Z) (e : P ≃ Place) : Primes Z where
  P := P
  cls p := q.map (primeClass (e p))
  pos_pos p := by simpa using log_pnorm_pos _
  tendsto_pos := by simpa using! tendsto_log_pnorm.comp e.injective.tendsto_cofinite
  equidistributed f c s := (PrimeFacts.tendsto_flow q f c s).congr fun z => (e.tsum_eq _).symm.trans <| tsum_congr fun p => by
    simp [Flow.exp, Real.exp_log (pnorm_pos (e p))]

theorem independent_primes [PrimeFacts] (q : Onto Z) (e : P ≃ Place) (h : ∀ c, q.map c = 1 → c ∈ U N) : (primes q e).Independent :=
  fun p p' m n pos k => e.injective <| by_contra fun ne =>
    pos.ne' (mod_cast (q.independent h ne (m := m) (n := n) (mod_cast k)).1)

theorem exists_primeDivisors {L' : Lin} [World L'] {𝒰 c} (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L P) :
    ∃ D' : PrimeDivisors L' P, ∀ n p, Λ.term n (D'.div p) = c n • D.div p := by
  choose V t p d using fun p => Λ.exists_div_of_tendsto (C := 1) (fun n => Reduction.prime_nonneg D p (Λ.pos n).le)
    (by simp [D.divisorDegree_div, (Λ.pos _).ne'])
  exact ⟨⟨V, p, d, fun ne => Λ.div_ext fun n => by simp [t, Reduction.prime_inf D (Λ.pos n).le (Λ.pos n).le ne]⟩, fun n p => t p n⟩

namespace IsTheta
variable {D : PrimeDivisors L Spot}

protected theorem avg [Reductions L] {ι : Type} [Fintype ι] [Nonempty ι] {N : ι → ℕ} {A : ι → Ideles.Class → L.Sub Unit}
    (h : ∀ i, IsTheta D (N i) (A i)) : IsTheta D (∏ i, N i) fun z => avg (A · z) where
  ne_zero := prod_ne_zero_iff.2 fun i _ => (h i).ne_zero
  level u m z := congrArg _ (funext fun i => (h i).level u (U_le (dvd_prod_of_mem N (mem_univ i)) m) z)
  uniform ε e := (eventually_all.2 fun i => (h i).uniform ε e).mono fun _ l z => dist_avg.trans_le (expect_le univ_nonempty fun i _ => l i z)
  bdl z := bundle_avg fun i => (h i).bdl z
  ht_le := by
    choose C l using fun i => (h i).ht_le
    exact ⟨𝔼 i, C i, fun z => by grw [ht_avg fun i => (h i).bdl z, expect_mul]; exact expect_le_expect fun i _ => l i z⟩
  congruent := by
    choose C l using fun i => (h i).congruent
    refine ⟨𝔼 i, C i, fun h h0 => (eventually_all.2 (l · h h0)).mono fun p l z j => ?_⟩
    have e := distAt_eq (ι := Unit) (Reduction.posDiv_prime D (some p) (mul_pos (mul_pos h0 (pos z).exp_pos) (log_pnorm_pos p)))
    rw [e, dist_red_avg, expect_mul]; exact expect_le_expect fun i _ => e _ _ ▸ l i z j

variable {A : Ideles.Class → L.Sub Unit} (h : IsTheta D N A)
include h

theorem continuous : Continuous A := continuous_iff_continuousAt.2 fun z => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
  ((tendsto_div_nhds_one_iff.2 tendsto_id).eventually (h.uniform ε e)).mono fun u l => by simpa using l z

theorem exists_code [PrimeFacts] (e : P ≃ Place) (ne : ∃ z z', A z ≠ A z') : ∃ (Z : Flow) (q : Onto Z) (c : Code L (primes q e)),
    Z.Lie ∧ c.Lipschitz ∧ c.Faithful ∧ (∀ p, c.div p = D.div (some (e p))) ∧ ∀ z, c.A (q.map z) = A z := by
  let S : Subgroup Ideles.Class :=
    { carrier := {u | pos u = 0 ∧ ∀ z, A (z * u) = A z}
      one_mem' := by simp
      mul_mem' a b := ⟨by simp [a.1, b.1], fun z => by rw [← mul_assoc, b.2, a.2]⟩
      inv_mem' a := ⟨by simp [a.1], fun z => by rw [← a.2, inv_mul_cancel_right]⟩ }
  have := h.continuous
  have closed : IsClosed (S : Set Ideles.Class) := (isClosed_eq continuous_pos continuous_const).and <| by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const
  obtain ⟨Z, q, ker⟩ : ∃ (Z : Flow) (q : Onto Z), ∀ c, q.map c = 1 ↔ c ∈ S := ⟨_, toQuotient S closed fun _ => And.left, by simp⟩
  obtain ⟨A', eq⟩ : ∃ A' : Z → L.Sub Unit, ∀ z, A' (q.map z) = A z := ⟨_, Function.FactorsThrough.extend_apply (fun a b e => by
    simpa using ((ker (a / b)).1 (by simp [e])).2 b) ⊥⟩
  obtain ⟨C, H⟩ := h.congruent
  have lip (h) (p : 0 < h) : ∀ᶠ p in cofinite, ∀ z, ∀ j : ℕ,
      distAt ((h * Z.exp z * Z.pos ((primes q e).cls p)) • D.div (some (e p))) (A' (z * (primes q e).cls p ^ j)) (A' z) ≤ C * h :=
    (e.injective.tendsto_cofinite.eventually (H h p)).mono fun p H => q.surjective.forall.2 fun z j => by
      simpa only [← map_pow, ← map_mul, eq, Flow.exp, q.pos_map, pos_primeClass] using! H z j
  refine ⟨Z, q, ⟨⟨fun p => D.div (some (e p)), fun _ => D.div_nonneg _, fun _ => D.divisorDegree_div _, fun n => D.div_inf (by simpa)⟩,
    A', by simp [q.surjective.forall, eq, h.bdl], ?_, by simpa [q.surjective.forall, eq, Flow.exp] using h.ht_le, fun ε p => ?_,
    by simpa only [q.surjective.exists, eq]⟩, q.lie h.ne_zero fun u m => (ker u).2 ⟨pos_of_U m, h.level u m⟩,
    ⟨C, fun h p => (lip h p).mono fun _ H z j _ => H z j⟩,
    q.surjective.forall.2 fun u p f => (ker u).2 ⟨by simpa using p, fun z => by simpa only [← map_mul, eq] using f (q.map z)⟩, fun _ => rfl, eq⟩
  · refine Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε p => ?_
    have o := (q.map.toMonoidHom.isOpenMap_of_sigmaCompact q.surjective q.map.continuous).image_mem_nhds (h.uniform ε p)
    rw [map_one] at o; rw [uniformity_eq_comap_inv_mul_nhds_one]
    refine ⟨_, o, fun ⟨z, z'⟩ ⟨u, l, (e : q.map u = z⁻¹ * z')⟩ => ?_⟩
    obtain rfl := eq_inv_mul_iff_mul_eq.1 e
    obtain ⟨z, rfl⟩ := q.surjective z
    simpa only [Set.mem_ofPred, ← map_mul, eq, dist_comm] using l z
  · obtain ⟨h, h0, l⟩ := exists_pos_mul_lt p C
    exact ⟨h, h0, (lip h h0).mono fun _ H z => by simpa only [pow_one] using (H z 1).trans l.le⟩

end IsTheta

theorem exists_class : ∃ u : Ideles.Class, pos u = 0 ∧ u ≠ 1 := by
  refine ⟨(1, fun _ => -1), rfl, fun h => ?_⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ((-1 : (ℤ_[3])ˣ) : ℚ_[3]) = 1 :=
    congrArg (fun u : (ℤ_[3])ˣ => ((u : ℤ_[3]) : ℚ_[3])) (congrFun (congrArg Prod.snd h) ⟨3, by decide⟩)
  have h1 : (-1 : ℚ_[3]) = 1 := by simpa using h3
  norm_num at h1

variable [∀ (L : Lin) [World L], Reductions L] {𝓜 : LargeMatrices L} [Lines 𝓜] [PrimeFacts] [MarksSeparate 𝓜] {C : ℝ}

theorem exists_faithful (B : Bubbles 𝓜 C) (n : N ≠ 0) (e : P ≃ Place) : ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L'), ∃ (Z : Flow) (q : Onto Z) (A : Code L' (primes q e)),
      Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ (∀ n p, Λ.term n (A.div p) = c n • 𝓜.div (some (e p))) ∧ ∀ u, q.map u = 1 → u ∈ U N := by
  let q := toQuotient (U N) (isCompact_U N).isClosed fun _ => pos_of_U
  obtain ⟨V, v, lie⟩ := q.lie n (by simp [q])
  obtain ⟨u₀, zero⟩ := exists_class
  have v := mem_interior_iff_mem_nhds.2 ((map_continuous q.map).tendsto' 1 1 (map_one _) v)
  choose O o H using fun u (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) =>
    exists_theta B (u := u) (m.elim (· ▸ zero.1) And.left) (m.elim (· ▸ zero.2) fun h e => h.2 (e ▸ v))
  obtain ⟨T, cover⟩ := ((Ideles.isCompact_ker.diff isOpen_interior).insert u₀).elim_nhds_subcover' O o
  filter_upwards [eventually_all.2 fun u : T => H _ u.1.2] with c H 𝒰 L' _ Λ
  obtain ⟨D, term⟩ := exists_primeDivisors Λ 𝓜.toPrimeDivisors
  choose M A h ne using fun u => H u Λ D term
  have apart {u} (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) : Nonempty T ∧ avg (A · u) ≠ avg (A · 1) := by
    obtain ⟨i, t, m⟩ := Set.mem_iUnion₂.1 (cover m)
    refine ⟨⟨i, t⟩, fun e => ne ⟨i, t⟩ u m ?_⟩
    rw [← dist_eq_zero, dist_avg, expect_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg] at e
    exact dist_eq_zero.1 (e _ (mem_univ _))
  obtain ⟨_, ne⟩ := apart (.inl rfl)
  obtain ⟨Z, q', A, lie', lip, faith, div, eq⟩ := (IsTheta.avg h).exists_code e ⟨_, _, ne⟩
  refine ⟨Z, q', A, lie', lip, faith, fun n p => by rw [div, term], fun u k => toQuotient_eq_one.1 <|
    (lie (q'.map.toMonoidHom.ker.map q.map.toMonoidHom) ?_).le ⟨u, k, rfl⟩⟩
  rintro _ ⟨u, (k : q'.map u = 1), rfl⟩
  by_contra n
  exact (apart (u := u) (.inr ⟨(q'.pos_map u).symm.trans (k ▸ Z.pos_one), fun m => n (interior_subset m :)⟩)).2 (by rw [← eq, ← eq, k, map_one])

end GaussianFoundations.Theta
