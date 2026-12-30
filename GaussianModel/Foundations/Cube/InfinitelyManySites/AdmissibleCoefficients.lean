import GaussianModel.Foundations.ChargedBits.LargeMatrices
import GaussianModel.Foundations.CostComplexityMeasures.Defs

noncomputable section
namespace GaussianFoundations.Cube
open Filter GaussianFoundations.Cost Matrix
open scoped Nat

variable {s β : Type} [Fintype s] [DecidableEq s] [Fintype β] [DecidableEq β]

def onSite (x : s) (a : Matrix β β ℚ) : Matrix (s → β) (s → β) ℚ :=
  .of fun i j => if Function.update i x (j x) = j then a (i x) (j x) else 0

variable (β) in
def moveIndex (σ : s → s) : Matrix (s → β) (s → β) ℚ := .of fun i j => if i ∘ σ = j then 1 else 0

theorem onSite_mulVec (x : s) (a : Matrix β β ℚ) (f i) :
    (onSite x a *ᵥ f) i = ∑ b, a (i x) b * f (Function.update i x b) :=
  (Fintype.sum_of_injective _ (Function.update_injective i x) _ _
    (fun j h => by simp [onSite, show _ ≠ j from fun e => h ⟨j x, e⟩]) (by simp [onSite])).symm

theorem moveIndex_mulVec (σ : s → s) (f i) : (moveIndex β σ *ᵥ f) i = f (i ∘ σ) := by
  simp [moveIndex, mulVec, dotProduct]

private theorem ext' {a b : Matrix β β ℚ} (h : ∀ f i, (a *ᵥ f) i = (b *ᵥ f) i) : a = b :=
  ext_iff_mulVec.2 fun f => funext (h f)

theorem onSite_one (x : s) : onSite x (1 : Matrix β β ℚ) = 1 := ext' (by simp [onSite_mulVec, one_apply])
theorem onSite_add (x : s) (a b : Matrix β β ℚ) : onSite x (a + b) = onSite x a + onSite x b :=
  ext' (by simp [onSite_mulVec, add_mulVec, add_mul, Finset.sum_add_distrib])
theorem onSite_mul (x : s) (a b : Matrix β β ℚ) : onSite x (a * b) = onSite x a * onSite x b := ext' fun f i => by
  simp only [← mulVec_mulVec, onSite_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem onSite_comm {x y : s} (h : x ≠ y) (a b : Matrix β β ℚ) : onSite x a * onSite y b = onSite y b * onSite x a :=
  ext' fun f i => by
    simp only [← mulVec_mulVec, onSite_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h, Finset.mul_sum, mul_left_comm (a _ _)]
    exact Finset.sum_comm
theorem moveIndex_id : moveIndex β (id : s → s) = 1 := ext' (by simp [moveIndex_mulVec])
theorem moveIndex_comp (σ τ : s → s) : moveIndex β (σ ∘ τ) = moveIndex β σ * moveIndex β τ :=
  ext' fun f i => by simp only [← mulVec_mulVec, moveIndex_mulVec]; rfl
theorem moveIndex_onSite (σ : Equiv.Perm s) (x : s) (a : Matrix β β ℚ) :
    moveIndex β σ * onSite x a = onSite (σ x) a * moveIndex β σ := ext' fun f i => by
  simp only [← mulVec_mulVec, moveIndex_mulVec, onSite_mulVec, Function.update_comp_eq_of_injective _ σ.injective]; rfl

def realAbv : AbsoluteValue ℚ ℝ where
  toFun x := |(x : ℝ)|
  map_mul' x y := by simp [_root_.abs_mul]
  nonneg' x := _root_.abs_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using abs_add_le (x : ℝ) (y : ℝ)

def padicAbv (p : Place) : AbsoluteValue ℚ ℝ where
  toFun x := (padicNorm p.1 x : ℝ)
  map_mul' x y := by simp [padicNorm.mul]
  nonneg' x := Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := ⟨fun h => by_contra fun hx => by
    rw [padicNorm.eq_zpow_of_nonzero hx] at h
    exact zpow_ne_zero _ (Nat.cast_ne_zero.2 p.2.ne_zero) (Rat.cast_eq_zero.1 h), fun h => by simp [h]⟩
  add_le' x y := by
    have h := padicNorm.triangle_ineq (p := p.1) x y
    exact_mod_cast h

variable (S : Finset Place)

def outside : Subring ℚ where
  carrier := {x | ∀ p ∉ S, (padicNorm p.1 x : ℝ) ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h h' p m := (mod_cast padicNorm.nonarchimedean (p := p.1) :
    (padicNorm p.1 _ : ℝ) ≤ max (padicNorm p.1 _ : ℝ) (padicNorm p.1 _ : ℝ)).trans (max_le (h p m) (h' p m))
  mul_mem' h h' p m := by rw [padicNorm.mul, Rat.cast_mul]; exact (mul_le_of_le_one_left (Rat.cast_nonneg.2 (padicNorm.nonneg _)) (h p m)).trans (h' p m)

variable (s) in
def Adm : Subring (∀ n, Matrix (s → Fin n !) (s → Fin n !) ℚ) where
  carrier := {a | Admissible a ∧ ∀ n i j, a n i j ∈ outside S}
  zero_mem' := ⟨.of_zero_one (by simp), by simp⟩
  one_mem' := ⟨.of_zero_one fun n i j => by rw [Pi.one_apply, one_apply]; split <;> simp,
    fun n i j => by rw [Pi.one_apply, one_apply]; split <;> simp⟩
  neg_mem' h := ⟨h.1.neg, fun n i j => neg_mem (h.2 n i j)⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun n i j => add_mem (h.2 n i j) (h'.2 n i j)⟩
  mul_mem' h h' := ⟨h.1.mul h'.1 (Fintype.card s) fun n => by
      rw [Real.exp_nat_mul]; simp; gcongr; linarith [Real.add_one_le_exp n !],
    fun n i j => sum_mem fun k _ => mul_mem (h.2 n i k) (h'.2 n k j)⟩

variable (s) in
def coeffs : Coeffs ℚ (Adm s S) where
  U := hyperfilter ℕ
  N := Nat.factorial
  tendsto := factorial_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop
  I n := s → Fin n !
  card := ⟨Fintype.card s, .of_forall fun n => by simpa using Nat.one_le_pow _ _ n.factorial_pos⟩
  val a := a.1
  val_one := .of_forall fun _ => rfl
  val_add _ _ := .of_forall fun _ => rfl
  val_mul _ _ := .of_forall fun _ => rfl

def places : Unit ⊕ S → AbsoluteValue ℚ ℝ := Sum.elim (fun _ => realAbv) fun p => padicAbv p.1

private theorem padicNorm_natCast_eq (p : Place) {n : ℕ} (hn : n ≠ 0) :
    (padicNorm p.1 (n : ℚ) : ℝ) = ((p.1 ^ n.factorization p.1 : ℕ) : ℝ)⁻¹ := by
  rw [padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.2 hn), padicValRat.of_nat,
    ← Nat.factorization_def n p.2, Rat.cast_zpow, Rat.cast_natCast, zpow_neg, zpow_natCast, Nat.cast_pow]

theorem one_le_prod {x : ℚ} (h : x ∈ outside S) (h0 : x ≠ 0) : 1 ≤ ∏ p, places S p x := by
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 h0)
  have hden : x.den ≠ 0 := x.den_nz
  have hval (p : Place) : (padicNorm p.1 x : ℝ) =
      ((p.1 ^ x.den.factorization p.1 : ℕ) : ℝ) / ((p.1 ^ x.num.natAbs.factorization p.1 : ℕ) : ℝ) := by
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hna : padicNorm p.1 (x.num : ℚ) = padicNorm p.1 (x.num.natAbs : ℚ) := by
      rcases Int.natAbs_eq x.num with e | e
      · conv_lhs => rw [e, Int.cast_natCast]
      · conv_lhs => rw [e, Int.cast_neg, Int.cast_natCast, padicNorm.neg]
    conv_lhs => rw [hx]
    rw [padicNorm.div, Rat.cast_div, hna, padicNorm_natCast_eq p hnum, padicNorm_natCast_eq p hden,
      inv_div_inv]
  have hden_sub : x.den.primeFactors ⊆ S.image Subtype.val := fun q hq => by
    obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.1 hq
    refine Finset.mem_image.2 ⟨⟨q, hq_prime⟩, ?_, rfl⟩
    by_contra hm
    have hle := h ⟨q, hq_prime⟩ hm
    have hndvd : ¬(q ∣ x.num.natAbs) := fun hd =>
      hq_prime.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hd hq_dvd)
    have h1 : x.num.natAbs.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    have h2 : 1 ≤ x.den.factorization q := Nat.Prime.factorization_pos_of_dvd hq_prime hden hq_dvd
    rw [hval ⟨q, hq_prime⟩, h1, pow_zero, Nat.cast_one, div_one] at hle
    have : (1 : ℝ) < (q ^ x.den.factorization q : ℕ) :=
      Nat.one_lt_cast.2 (one_lt_pow₀ hq_prime.one_lt (by omega))
    linarith
  have hprod_den : ∏ p ∈ S, p.1 ^ x.den.factorization p.1 = x.den := by
    have h1 : ∏ q ∈ S.image Subtype.val, q ^ x.den.factorization q = ∏ p ∈ S, p.1 ^ x.den.factorization p.1 :=
      Finset.prod_image (fun _ _ _ _ e => Subtype.ext e)
    rw [← h1, ← Finset.prod_subset hden_sub (fun q hqS hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hqS
      rw [Nat.mem_primeFactors_of_ne_zero hden] at hq
      have hnd : ¬(p.1 ∣ x.den) := fun hd => hq ⟨p.2, hd⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero])]
    exact Nat.factorization_prod_pow_eq_self hden
  have hprod_num : ∏ p ∈ S, p.1 ^ x.num.natAbs.factorization p.1 ≤ x.num.natAbs := by
    have h1 : ∏ q ∈ S.image Subtype.val, q ^ x.num.natAbs.factorization q =
        ∏ p ∈ S, p.1 ^ x.num.natAbs.factorization p.1 :=
      Finset.prod_image (fun _ _ _ _ e => Subtype.ext e)
    have hdvd : ∏ p ∈ S, p.1 ^ x.num.natAbs.factorization p.1 ∣ x.num.natAbs := by
      rw [← h1]
      have hsub : ∏ q ∈ S.image Subtype.val, q ^ x.num.natAbs.factorization q =
          ∏ q ∈ S.image Subtype.val ∩ x.num.natAbs.primeFactors, q ^ x.num.natAbs.factorization q := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left fun q hq hni => ?_
        have hnd : ¬(q ∣ x.num.natAbs) := fun hd => hni <| Finset.mem_inter.2 ⟨hq, by
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
          exact Nat.mem_primeFactors.2 ⟨p.2, hd, hnum⟩⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      rw [hsub]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).trans
        (dvd_of_eq (Nat.factorization_prod_pow_eq_self hnum))
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hnum) hdvd
  rw [Fintype.prod_sum_type, Fintype.prod_unique]
  simp only [places, Sum.elim_inl, Sum.elim_inr, realAbv, padicAbv, AbsoluteValue.coe_mk, MulHom.coe_mk]
  rw [Finset.prod_coe_sort S fun p => (padicNorm p.1 x : ℝ),
    Finset.prod_congr rfl fun p _ => hval p, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    hprod_den, show |(x : ℝ)| = (x.num.natAbs : ℝ) / (x.den : ℝ) by
      rw [Rat.cast_def, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.abs_cast]]
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hden), one_le_div (Nat.cast_pos.2 (Finset.prod_pos fun p _ => pow_pos p.2.pos _))]
  exact_mod_cast hprod_num

open Classical in
def part (p : Unit ⊕ S) : (Spot → ℝ) →ₗ[ℝ] ℝ :=
  p.elim (fun _ => .proj none) fun p => .proj (some p.1)

theorem small {a : Adm s S} {D : Spot →₀ ℝ} (h : SizeLe a.1 D) (p) :
    (coeffs s S).Small (places S p) a (part S p D) := fun b hb => by
  refine Nat.hyperfilter_le_atTop ?_
  obtain ⟨⟩ | p := p
  · exact h none b hb
  · exact h (some p.1) b hb

theorem covers : (coeffs s S).Covers (places S) where
  nonempty := inferInstance
  bounded p a := let ⟨D, h⟩ := a.2.1
    ⟨_, small S (D := D) (fun v c l => .of_forall fun n i j => (h v n i j).trans (by gcongr)) p⟩
  integral := ⟨outside S, fun _ => one_le_prod S, fun a => .of_forall a.2.2⟩

theorem eventually_onSite (a : Large) : ∀ᶠ S in atTop, ∀ (s : Type) [Fintype s] [DecidableEq s] (x : s),
    (fun n => onSite x (a.1 n)) ∈ Adm s S := by
  obtain ⟨D, h⟩ := a.2
  filter_upwards [eventually_ge_atTop D.support.eraseNone] with S hS s _ _ x
  refine ⟨⟨D, fun v n i j => ?_⟩, fun n i j p m => ?_⟩ <;> simp only [onSite, of_apply] <;> split
  exacts [h .., by simp [Real.exp_nonneg], (h (some p) ..).trans (by
    simp [show D (some p) = 0 by simpa using mt (@hS p) m]), by simp]

theorem sizeLe_onSite {a : Large} {D} (h : SizeLe a.1 D) (x : s) : SizeLe (fun n => onSite x (a.1 n)) D :=
  fun v c l => (h v c l).mono fun n h i j => by simp only [onSite, of_apply]; split <;> simp [h, Real.exp_nonneg]

theorem sizeLe_moveIndex (σ : s → s) : SizeLe (fun n => moveIndex (Fin n !) σ) 0 :=
  fun v c (l : 0 < c) => .of_forall fun n i j => by simp only [moveIndex, of_apply]; split <;> simp <;> positivity

def index (σ : s → s) : Adm s S := ⟨fun n => moveIndex (Fin n !) σ,
  .of_zero_one fun n i j => by simp only [moveIndex, of_apply]; split <;> simp,
  fun n i j => by simp only [moveIndex, of_apply]; split <;> simp⟩

def finsuppDivisors : Divisors where
  P := Spot
  group := LinearMap.range Finsupp.lcoeFun
  sup_mem := by rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩; exact ⟨D ⊔ E, rfl⟩
  degree := Finsupp.linearCombination ℝ (fun _ => 1) ∘ₗ
    (LinearEquiv.ofInjective Finsupp.lcoeFun DFunLike.coe_injective).symm.toLinearMap
  degree_nonneg D h := by
    obtain ⟨D, rfl⟩ := (LinearEquiv.ofInjective Finsupp.lcoeFun DFunLike.coe_injective).surjective D
    simpa [Finsupp.linearCombination_apply] using Finsupp.sum_nonneg (f := D) (h₁ := fun _ x => x) fun p _ => h p

def divisor : (Spot →₀ ℝ) ≃ₗ[ℝ] finsuppDivisors.group := .ofInjective Finsupp.lcoeFun DFunLike.coe_injective

theorem degree_divisor (D : Spot →₀ ℝ) : finsuppDivisors.degree (divisor D) = D.sum fun _ x => x :=
  (congrArg (Finsupp.linearCombination ℝ fun _ => (1 : ℝ)) (divisor.symm_apply_apply D)).trans
    (by simp [Finsupp.linearCombination_apply])

theorem sum_part {D : Spot →₀ ℝ} (h : D.support.eraseNone ⊆ S) : ∑ p, part S p D = D.sum fun _ x => x := by
  rw [D.sum_of_support_subset (s := S.insertNone) (fun p m => Finset.mem_insertNone.2 fun q e =>
    h (by simp_all)) _ (by simp)]
  simp [part, Finset.sum_attach S fun p => D (some p)]

end GaussianFoundations.Cube
