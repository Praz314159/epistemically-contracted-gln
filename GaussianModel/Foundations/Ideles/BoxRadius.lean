import Mathlib.NumberTheory.Chebyshev
import GaussianModel.Foundations.Ideles.Boxes

noncomputable section
namespace GaussianFoundations.Ideles
open Filter Topology Function
open scoped Classical

theorem finite_pnorm_le (t : ℝ) : {p : Place | (pnorm p : ℝ) ≤ t}.Finite :=
  ((Finset.Iic ⌊t⌋₊).finite_toSet.preimage Subtype.val_injective.injOn).subset fun p (h : (p.1 : ℝ) ≤ t) =>
    Finset.mem_Iic.2 (Nat.le_floor h)

def IsRadius (X : Finset ℚ) (ρ : ℚˣ) (size : ℝ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (∃ m : ℤ, (m : ℚ) = (ρ : ℚ) / (a - b)) ∧ |((ρ : ℚ) / (a - b) : ℝ)| ≤ Real.exp size / 2

theorem exists_radii : ∃ C ≥ 1, ∃ (S : Finset Place) (ρ : Idele → ℚˣ), ∀ x, inorm x ≤ 1 →
    (∀ z, IsRadius (box x z) (ρ x) (C / inorm x)) ∧
    (∀ p : Place, Rat.padicValuation p.1 (ρ x : ℚ) ≤ WithZero.exp (ord p x)) ∧
    ∀ p ∉ S, ∀ j : ℕ, Rat.padicValuation p.1 (ρ (x * primeIdele p ^ j) : ℚ) = Rat.padicValuation p.1 (ρ x : ℚ) := by
  let ρ (x : Idele) : ℚˣ :=
    (ratPart x)⁻¹ * Units.mk0 (⌊2 / inorm x⌋₊.lcmUpto : ℚ) (Nat.cast_ne_zero.2 (Nat.lcmUpto_ne_zero _))
  refine ⟨16, by norm_num, ∅, ρ, fun x hx => ?_⟩
  have hxpos := inorm_pos x
  have ht1 : 1 ≤ 2 / inorm x := (one_le_div hxpos).2 (by linarith)
  have hL_le : (⌊2 / inorm x⌋₊.lcmUpto : ℝ) ≤ Real.exp (14 / inorm x) := by
    rw [← Real.log_le_iff_le_exp (mod_cast Nat.lcmUpto_pos _), ← Chebyshev.psi_eq_log_lcmUpto,
      ← Chebyshev.psi_eq_psi_coe_floor]
    have h4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hpsi := Chebyshev.psi_le_const_mul_self (zero_le_one.trans ht1)
    rw [add_mul] at hpsi
    have hm := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans ht1)
    have h14 : 3 * (2 / inorm x) + 4 * (2 / inorm x) = 14 / inorm x := by ring
    linarith
  refine ⟨fun z a ha b hb hne => ?_, fun p => ?_, fun p _ j => ?_⟩
  · have hsub : x.1 * algebraMap ℚ Adele (a - b) ∈ cube 2 := sub_mem_of_box ha hb
    have hq_int : algebraMap ℚ Adele ((ratPart x : ℚ) * (a - b)) ∈ integral := by
      intro p
      have h1 := hsub.2 p
      conv_lhs at h1 => rw [eq_diag_mul_ofClass x]
      simpa [Units.val_mul, map_mul, norm_mul, diag_val, ev_algebraMap, ev_ofClass,
        PadicInt.norm_units, Rat.cast_mul] using h1
    obtain ⟨m, hm⟩ := exists_int_of_mem_integral hq_int
    have hm_ne : m ≠ 0 := fun h0 => by
      rw [h0, Int.cast_zero] at hm
      exact mul_ne_zero (ratPart x).ne_zero (sub_ne_zero.2 hne) hm.symm
    have harch : |(m : ℝ)| * inorm x ≤ 2 := by
      have h1 := hsub.1
      conv_lhs at h1 => rw [eq_diag_mul_ofClass x]
      simp only [Units.val_mul, map_mul, diag_val, arch_algebraMap, arch_ofClass] at h1
      rw [show pos (.ofAdd (-Real.log (inorm x)), _) = -Real.log (inorm x) from rfl,
        neg_neg, Real.exp_log hxpos, mul_right_comm, ← Rat.cast_mul, ← hm, Real.norm_eq_abs,
        abs_mul, abs_of_pos hxpos] at h1
      simpa using h1
    have hmnat_le : m.natAbs ≤ ⌊2 / inorm x⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hxpos).2 (by simpa [Int.cast_abs] using harch))
    have hmnat_pos : 1 ≤ m.natAbs := Int.natAbs_pos.2 hm_ne
    have hdvd : m.natAbs ∣ ⌊2 / inorm x⌋₊.lcmUpto :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨hmnat_pos, hmnat_le⟩)
    obtain ⟨d, hd⟩ := hdvd
    have hdiv_eq : ((ρ x : ℚ) / (a - b)) = (⌊2 / inorm x⌋₊.lcmUpto : ℚ) / (m : ℚ) := by
      simp only [ρ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      have hqne : (ratPart x : ℚ) ≠ 0 := (ratPart x).ne_zero
      have habne : a - b ≠ 0 := sub_ne_zero.2 hne
      rw [hm]; field_simp [hqne, habne]
    constructor
    · have hm0 : (m.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hm_ne)
      rcases Int.natAbs_eq m with hme | hme
      · refine ⟨(d : ℤ), ?_⟩
        rw [hdiv_eq, hme, hd, Nat.cast_mul, Int.cast_natCast, Int.cast_natCast,
          mul_div_cancel_left₀ _ hm0]
      · refine ⟨-(d : ℤ), ?_⟩
        rw [hdiv_eq, hme, hd, Nat.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_neg,
          Int.cast_natCast, div_neg, mul_div_cancel_left₀ _ hm0]
    · rw [show ((ρ x : ℚ) / (a - b) : ℝ) = (((ρ x : ℚ) / (a - b) : ℚ) : ℝ) by push_cast; rfl,
        hdiv_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, abs_div, Nat.abs_cast]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hmnat_pos
      have h1 : (⌊2 / inorm x⌋₊.lcmUpto : ℝ) / |(m : ℝ)| ≤ (⌊2 / inorm x⌋₊.lcmUpto : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hm1
      have h2 : 2 ≤ Real.exp (2 / inorm x) := by linarith [Real.add_one_le_exp (2 / inorm x)]
      have h3 : Real.exp (14 / inorm x) ≤ Real.exp (16 / inorm x) / 2 := by
        rw [le_div_iff₀ two_pos, show (16 : ℝ) / inorm x = 14 / inorm x + 2 / inorm x by ring,
          Real.exp_add]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      exact h1.trans (hL_le.trans h3)
  · simp only [ρ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
    have hL1 : Rat.padicValuation p.1 (⌊2 / inorm x⌋₊.lcmUpto : ℚ) ≤ 1 := by
      rw [← Int.cast_natCast, Rat.padicValuation_cast]; exact Int.padicValuation_le_one _ _
    have hrat : Rat.padicValuation p.1 (ratPart x : ℚ) = WithZero.exp (-ord p x) := by
      have h1 := ord_ratPart p x
      rw [ord_diag] at h1
      simp [Rat.padicValuation, (ratPart x).ne_zero, h1]
    rw [hrat, ← WithZero.exp_neg, neg_neg]
    exact mul_le_of_le_one_right (WithZero.zero_le _) hL1
  · have hord : ord p (x * primeIdele p ^ j) = ord p x + j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ord_mul, ih, ord_primeIdele_self]; push_cast; ring
    have hx' : inorm (x * primeIdele p ^ j) = inorm x * (pnorm p : ℝ)⁻¹ ^ j := by
      rw [map_mul, map_pow, inorm_primeIdele]
    have hdiv : 2 / inorm (x * primeIdele p ^ j) = (2 / inorm x) * (pnorm p : ℝ) ^ j := by
      rw [hx', inv_pow, div_mul_eq_div_div, div_inv_eq_mul]
    have hval_L (y : Idele) (hy : inorm y ≤ 1) :
        Rat.padicValuation p.1 (⌊2 / inorm y⌋₊.lcmUpto : ℚ) =
          WithZero.exp (-(Nat.log p.1 ⌊2 / inorm y⌋₊ : ℤ)) := by
      simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
        if_neg (Nat.cast_ne_zero.2 (Nat.lcmUpto_ne_zero _)), padicValRat.of_nat]
      rw [← Nat.factorization_def _ p.2, Nat.factorization_lcmUpto _ p.2]
    have hlog_eq : Nat.log p.1 ⌊2 / inorm (x * primeIdele p ^ j)⌋₊ =
        Nat.log p.1 ⌊2 / inorm x⌋₊ + j := by
      have h1 : 1 ≤ 2 / inorm x := ht1
      have h2 : 1 ≤ 2 / inorm (x * primeIdele p ^ j) := by
        rw [hdiv]; exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (one_lt_pnorm' p).le)
      have hkey (k : ℕ) : k + j ≤ Nat.log p.1 ⌊2 / inorm (x * primeIdele p ^ j)⌋₊ ↔
          k ≤ Nat.log p.1 ⌊2 / inorm x⌋₊ := by
        rw [Nat.le_log_iff_pow_le p.2.one_lt (Nat.floor_pos.2 h2).ne',
          Nat.le_log_iff_pow_le p.2.one_lt (Nat.floor_pos.2 h1).ne',
          Nat.le_floor_iff (by positivity), Nat.le_floor_iff (by positivity),
          Nat.cast_pow, Nat.cast_pow, hdiv, pow_add,
          mul_le_mul_iff_left₀ (pow_pos (pnorm_pos p) j)]
      have a1 := hkey (Nat.log p.1 ⌊2 / inorm x⌋₊)
      have a2 := hkey (Nat.log p.1 ⌊2 / inorm x⌋₊ + 1)
      omega
    have hrat_val (y : Idele) :
        Rat.padicValuation p.1 (ratPart y : ℚ)⁻¹ = WithZero.exp (ord p y) := by
      have h1 := ord_ratPart p y
      rw [ord_diag] at h1
      rw [map_inv₀]
      simp [Rat.padicValuation, (ratPart y).ne_zero, h1]
    have hx'le : inorm (x * primeIdele p ^ j) ≤ 1 := by
      rw [hx']
      exact (mul_le_of_le_one_right hxpos.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' p).le))).trans hx
    simp only [ρ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      map_mul (Rat.padicValuation p.1)]
    rw [hrat_val, hrat_val, hval_L x hx, hval_L _ hx'le, hord, hlog_eq,
      ← WithZero.exp_add, ← WithZero.exp_add]
    congr 1; push_cast; ring

end GaussianFoundations.Ideles
