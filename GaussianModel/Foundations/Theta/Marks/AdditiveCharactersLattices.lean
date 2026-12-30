import GaussianModel.Foundations.Theta.Marks.Weyl
import GaussianModel.Foundations.Ideles.Boxes
import GaussianModel.Foundations.Ideles.Flow

noncomputable section
namespace GaussianFoundations.Theta.Marks
open Ideles hiding Class
open scoped Classical Pointwise

def chars : AddSubmonoid (Adele →+ UnitAddCircle) where
  carrier := {ψ | ∃ N ≠ 0, ∃ l : ℝ →L[ℝ] ℝ, ∀ z ∈ multiples N, ψ z = l (arch z)}
  zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
  add_mem' := fun ⟨N, n, l, h⟩ ⟨M, m, l', k⟩ => ⟨N * M, mul_ne_zero n m, l + l', fun z i => by
    simp [h z (multiples_le (by simp) i), k z (multiples_le (by simp) i)]⟩

theorem continuous_char (ψ) : ψ ∈ chars → Continuous ψ := fun ⟨N, n, l, h⟩ =>
  continuous_of_continuousAt_zero ψ (ContinuousAt.congr (f := fun z : Adele => (l (arch z) : UnitAddCircle)) (Continuous.continuousAt (by fun_prop))
    (Filter.mem_of_superset ((isOpen_multiples n).mem_nhds (zero_mem _)) fun z m => (h z m).symm))

private theorem norm_pow_mul_le_one (p : Place) (y : ℚ_[p.1]) {n : ℕ} (hn : -y.valuation ≤ n) :
    ‖(p.1 : ℚ_[p.1]) ^ n * y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg,
      Padic.norm_eq_zpow_neg_valuation hy, ← zpow_add₀ (pnorm_pos p).ne']
    exact zpow_le_one_of_nonpos₀ (one_lt_pnorm' p).le (by omega)

private theorem toAddCircle_toZModPow_shift (p : Place) (n : ℕ) (u : ℤ_[p.1]) :
    letI : NeZero (p.1 ^ (n + 1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    letI : NeZero (p.1 ^ n) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    ZMod.toAddCircle (PadicInt.toZModPow (n + 1) ((p.1 : ℤ_[p.1]) * u)) =
      ZMod.toAddCircle (PadicInt.toZModPow n u) := by
  haveI : NeZero (p.1 ^ n) := ⟨pow_ne_zero _ p.2.ne_zero⟩
  haveI : NeZero (p.1 ^ (n + 1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
  let r : ℕ := (PadicInt.toZModPow n u).val
  have hu : u - (r : ℤ_[p.1]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hu
  obtain ⟨q, hq⟩ := hu
  have hpu : (p.1 : ℤ_[p.1]) * u - ((p.1 * r : ℕ) : ℤ_[p.1]) ∈ RingHom.ker (PadicInt.toZModPow (n + 1)) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    rw [Nat.cast_mul, ← mul_sub, hq, pow_succ']; ring
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at hpu
  rw [hpu, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n u)]
  rw [← Int.cast_natCast (R := ZMod (p.1 ^ (n + 1))) (p.1 * r),
    ← Int.cast_natCast (R := ZMod (p.1 ^ n)) r,
    ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
  congr 1
  push_cast [pow_succ']
  have hp0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
  field_simp [hp0]

private theorem toAddCircle_toZModPow_shift_pow (p : Place) (n k : ℕ) (u : ℤ_[p.1]) :
    letI : NeZero (p.1 ^ (n + k)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    letI : NeZero (p.1 ^ n) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    ZMod.toAddCircle (PadicInt.toZModPow (n + k) ((p.1 : ℤ_[p.1]) ^ k * u)) =
      ZMod.toAddCircle (PadicInt.toZModPow n u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    haveI : NeZero (p.1 ^ (n + k)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    haveI : NeZero (p.1 ^ (n + k + 1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    haveI : NeZero (p.1 ^ n) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    have hmul : (p.1 : ℤ_[p.1]) ^ (k + 1) * u = (p.1 : ℤ_[p.1]) * ((p.1 : ℤ_[p.1]) ^ k * u) := by
      rw [pow_succ', mul_assoc]
    change ZMod.toAddCircle (PadicInt.toZModPow (n + k + 1) ((p.1 : ℤ_[p.1]) ^ (k + 1) * u)) = _
    rw [hmul]
    exact (toAddCircle_toZModPow_shift p (n + k) ((p.1 : ℤ_[p.1]) ^ k * u)).trans ih

private def padicCharFun (p : Place) (y : ℚ_[p.1]) : UnitAddCircle :=
  let n : ℕ := (-y.valuation).toNat
  haveI : NeZero (p.1 ^ n) := ⟨pow_ne_zero _ p.2.ne_zero⟩
  ZMod.toAddCircle (PadicInt.toZModPow n ⟨(p.1 : ℚ_[p.1]) ^ n * y, norm_pow_mul_le_one p y (Int.self_le_toNat _)⟩)

private theorem padicCharFun_eq (p : Place) (y : ℚ_[p.1]) {m : ℕ} (hm : ‖(p.1 : ℚ_[p.1]) ^ m * y‖ ≤ 1) :
    padicCharFun p y =
      letI : NeZero (p.1 ^ m) := ⟨pow_ne_zero _ p.2.ne_zero⟩
      ZMod.toAddCircle (PadicInt.toZModPow m ⟨(p.1 : ℚ_[p.1]) ^ m * y, hm⟩) := by
  let n : ℕ := (-y.valuation).toNat
  have hn : ‖(p.1 : ℚ_[p.1]) ^ n * y‖ ≤ 1 := norm_pow_mul_le_one p y (Int.self_le_toNat _)
  have hshift (a b : ℕ) (ha : ‖(p.1 : ℚ_[p.1]) ^ a * y‖ ≤ 1) (hb : ‖(p.1 : ℚ_[p.1]) ^ b * y‖ ≤ 1) (hle : a ≤ b) :
      letI : NeZero (p.1 ^ a) := ⟨pow_ne_zero _ p.2.ne_zero⟩
      letI : NeZero (p.1 ^ b) := ⟨pow_ne_zero _ p.2.ne_zero⟩
      ZMod.toAddCircle (PadicInt.toZModPow a ⟨(p.1 : ℚ_[p.1]) ^ a * y, ha⟩) =
        ZMod.toAddCircle (PadicInt.toZModPow b ⟨(p.1 : ℚ_[p.1]) ^ b * y, hb⟩) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    let ua : ℤ_[p.1] := ⟨(p.1 : ℚ_[p.1]) ^ a * y, ha⟩
    have hEq : (⟨(p.1 : ℚ_[p.1]) ^ (a + d) * y, hb⟩ : ℤ_[p.1]) = (p.1 : ℤ_[p.1]) ^ d * ua := Subtype.ext <| by
      change (p.1 : ℚ_[p.1]) ^ (a + d) * y = (((p.1 : ℤ_[p.1]) ^ d * ua : ℤ_[p.1]) : ℚ_[p.1])
      rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
      change (p.1 : ℚ_[p.1]) ^ (a + d) * y = (p.1 : ℚ_[p.1]) ^ d * ((p.1 : ℚ_[p.1]) ^ a * y)
      rw [← mul_assoc, ← pow_add, add_comm]
    haveI : NeZero (p.1 ^ a) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    haveI : NeZero (p.1 ^ (a + d)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    change ZMod.toAddCircle (PadicInt.toZModPow a ua) =
      ZMod.toAddCircle (PadicInt.toZModPow (a + d) ⟨(p.1 : ℚ_[p.1]) ^ (a + d) * y, hb⟩)
    rw [hEq]
    exact (toAddCircle_toZModPow_shift_pow p a d ua).symm
  have hmax : ‖(p.1 : ℚ_[p.1]) ^ max n m * y‖ ≤ 1 := by
    have hk : (p.1 : ℚ_[p.1]) ^ max n m * y =
        (p.1 : ℚ_[p.1]) ^ (max n m - n) * ((p.1 : ℚ_[p.1]) ^ n * y) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left n m)]
    rw [hk, norm_mul, norm_pow, Padic.norm_p]
    exact mul_le_one₀ (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' p).le))
      (norm_nonneg _) hn
  exact (hshift n (max n m) hn hmax (le_max_left n m)).trans
    (hshift m (max n m) hm hmax (le_max_right n m)).symm

private theorem padicCharFun_eq_zero_of_norm_le_one (p : Place) {y : ℚ_[p.1]} (hy : ‖y‖ ≤ 1) :
    padicCharFun p y = 0 := by
  have hy0 : ‖(p.1 : ℚ_[p.1]) ^ 0 * y‖ ≤ 1 := by simpa using hy
  rw [padicCharFun_eq p y (m := 0) hy0]
  haveI : NeZero (p.1 ^ 0) := ⟨pow_ne_zero _ p.2.ne_zero⟩
  let u0 : ℤ_[p.1] := ⟨(p.1 : ℚ_[p.1]) ^ 0 * y, hy0⟩
  change ZMod.toAddCircle (PadicInt.toZModPow 0 u0) = 0
  rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 0 u0)]
  have hval : (PadicInt.toZModPow 0 u0).val = 0 := by
    have hlt : (PadicInt.toZModPow 0 u0).val < 1 :=
      (ZMod.val_lt (PadicInt.toZModPow 0 u0)).trans_eq (pow_zero _)
    omega
  rw [hval, Nat.cast_zero, map_zero]

private def padicChar (p : Place) : ℚ_[p.1] →+ UnitAddCircle where
  toFun := padicCharFun p
  map_zero' := padicCharFun_eq_zero_of_norm_le_one p (by simp)
  map_add' x y := by
    let m : ℕ := max (-x.valuation).toNat (-y.valuation).toNat
    have hx : ‖(p.1 : ℚ_[p.1]) ^ m * x‖ ≤ 1 :=
      norm_pow_mul_le_one p x ((Int.self_le_toNat _).trans (Nat.cast_le.2 (le_max_left _ _)))
    have hy : ‖(p.1 : ℚ_[p.1]) ^ m * y‖ ≤ 1 :=
      norm_pow_mul_le_one p y ((Int.self_le_toNat _).trans (Nat.cast_le.2 (le_max_right _ _)))
    have hxy : ‖(p.1 : ℚ_[p.1]) ^ m * (x + y)‖ ≤ 1 := by
      rw [mul_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
    rw [padicCharFun_eq p (x + y) hxy, padicCharFun_eq p x hx, padicCharFun_eq p y hy]
    haveI : NeZero (p.1 ^ m) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    let ux : ℤ_[p.1] := ⟨(p.1 : ℚ_[p.1]) ^ m * x, hx⟩
    let uy : ℤ_[p.1] := ⟨(p.1 : ℚ_[p.1]) ^ m * y, hy⟩
    have hadd : (⟨(p.1 : ℚ_[p.1]) ^ m * (x + y), hxy⟩ : ℤ_[p.1]) = ux + uy :=
      Subtype.ext (mul_add _ x y)
    change ZMod.toAddCircle (PadicInt.toZModPow m _) =
      ZMod.toAddCircle (PadicInt.toZModPow m ux) + ZMod.toAddCircle (PadicInt.toZModPow m uy)
    rw [hadd, map_add, map_add]

theorem exists_char (z : Adele) (h : z ≠ 0) : ∃ ψ ∈ chars, ψ z ≠ 0 := by
  by_cases a : arch z = 0
  · obtain ⟨p, hpz⟩ : ∃ p : Place, ev p z ≠ 0 := by
      by_contra! hall; exact h (Adele.ext a hall)
    let v : ℤ := (ev p z).valuation
    let ψ : Adele →+ UnitAddCircle :=
      (padicChar p).comp ((AddMonoidHom.mulLeft ((p.1 : ℚ_[p.1]) ^ (-v - 1))).comp (ev p).toAddMonoidHom)
    let m : ℕ := (v + 1).toNat
    refine ⟨ψ, ⟨p.1 ^ m, pow_ne_zero _ p.2.ne_zero, 0, fun w hw => ?_⟩, ?_⟩
    · have hnorm : ‖(p.1 : ℚ_[p.1]) ^ (-v - 1) * ev p w‖ ≤ 1 := by
        rw [norm_mul, norm_zpow, Padic.norm_p, inv_zpow', neg_sub]
        have hwm : ‖ev p w‖ ≤ (pnorm p : ℝ) ^ (-(m : ℤ)) := by
          have := hw p
          rwa [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] at this
        calc (p.1 : ℝ) ^ (1 - (-v)) * ‖ev p w‖
            ≤ (p.1 : ℝ) ^ (1 - (-v)) * (p.1 : ℝ) ^ (-(m : ℤ)) :=
              mul_le_mul_of_nonneg_left hwm (zpow_nonneg (pnorm_pos p).le _)
          _ = (p.1 : ℝ) ^ (1 - (-v) + -(m : ℤ)) := (zpow_add₀ (pnorm_pos p).ne' _ _).symm
          _ ≤ 1 := zpow_le_one_of_nonpos₀ (one_lt_pnorm' p).le (by
              have := Int.self_le_toNat (v + 1)
              change 1 - -v + -(m : ℤ) ≤ 0
              have hm : (m : ℤ) = ((v + 1).toNat : ℤ) := rfl
              omega)
      exact (padicCharFun_eq_zero_of_norm_le_one p hnorm).trans (by simp)
    · have h1 : ‖(p.1 : ℚ_[p.1]) ^ 1 * ((p.1 : ℚ_[p.1]) ^ (-v - 1) * ev p z)‖ = 1 := by
        rw [norm_mul, norm_mul, pow_one, norm_zpow, Padic.norm_p, inv_zpow', neg_sub,
          Padic.norm_eq_zpow_neg_valuation hpz]
        have hv : (ev p z).valuation = v := rfl
        rw [hv, ← zpow_neg_one, ← zpow_add₀ (pnorm_pos p).ne', ← zpow_add₀ (pnorm_pos p).ne']
        have hexp : (-1 : ℤ) + (1 - -v + -v) = 0 := by ring
        rw [hexp, zpow_zero]
      change padicCharFun p ((p.1 : ℚ_[p.1]) ^ (-v - 1) * ev p z) ≠ 0
      rw [padicCharFun_eq p _ (m := 1) h1.le]
      haveI : NeZero (p.1 ^ 1) := ⟨pow_ne_zero _ p.2.ne_zero⟩
      let u : ℤ_[p.1] := ⟨(p.1 : ℚ_[p.1]) ^ 1 * ((p.1 : ℚ_[p.1]) ^ (-v - 1) * ev p z), h1.le⟩
      have hne0 : PadicInt.toZModPow 1 u ≠ 0 := fun hz => by
        have hmem : u ∈ RingHom.ker (PadicInt.toZModPow 1) := hz
        rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def] at hmem
        change ‖(p.1 : ℚ_[p.1]) ^ 1 * ((p.1 : ℚ_[p.1]) ^ (-v - 1) * ev p z)‖ ≤ (p.1 : ℝ) ^ (-(1 : ℤ)) at hmem
        rw [h1, zpow_neg_one] at hmem
        exact (inv_lt_one_of_one_lt₀ (one_lt_pnorm' p)).not_ge hmem
      let r : ℕ := (PadicInt.toZModPow 1 u).val
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hne0 (by
        rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 1 u), show (PadicInt.toZModPow 1 u).val = 0 from hr0, Nat.cast_zero])
      have hr_lt : r < p.1 ^ 1 := ZMod.val_lt _
      change ZMod.toAddCircle (PadicInt.toZModPow 1 u) ≠ 0
      rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 1 u)]
      rw [show (((PadicInt.toZModPow 1 u).val : ℕ) : ZMod (p.1 ^ 1)) = ((r : ℤ) : ZMod (p.1 ^ 1)) by simp [r]]
      rw [ZMod.toAddCircle_intCast]
      have hdiv_pos : (0 : ℝ) < (r : ℝ) / (p.1 ^ 1 : ℕ) :=
        div_pos (Nat.cast_pos.2 hr_pos) (Nat.cast_pos.2 (pow_pos p.2.pos 1))
      have hdiv_lt : (r : ℝ) / (p.1 ^ 1 : ℕ) < 1 :=
        (div_lt_one (Nat.cast_pos.2 (pow_pos p.2.pos 1))).2 (Nat.cast_lt.2 hr_lt)
      simpa using (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
        (a := (r : ℝ) / (p.1 ^ 1 : ℕ)) ⟨hdiv_pos.le, by simpa using hdiv_lt⟩).not.2 hdiv_pos.ne'
  · let l : ℝ →L[ℝ] ℝ := (2⁻¹ * (arch z)⁻¹) • ContinuousLinearMap.id ℝ ℝ
    refine ⟨.mk' (fun w => (l (arch w) : UnitAddCircle)) (by simp [l, mul_add]), ⟨1, one_ne_zero, l, fun _ _ => rfl⟩, ?_⟩
    have hl : l (arch z) = 2⁻¹ := by simp [l, mul_assoc, inv_mul_cancel₀ a]
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := 2⁻¹) (by norm_num)).not.2 (by simp)
    simpa [hl] using this

theorem isTest_digits (M : ℕ) {Ω : Type} [Fintype Ω] (ψ : Ω → chars) : ∃ N, IsTest N fun z ω => digit M ((ψ ω).1 z) := by
  have (ψ : chars) : ∃ N, IsTest N fun z => digit M (ψ.1 z) := by
    obtain ⟨ψ, N, n, l, h⟩ := ψ
    refine ⟨N, ((IsTest.floor n ((M : ℝ) • l) (g := fun z => M * (ψ z - l (arch z)).out + 1 / 2) fun z _ z' _ m => ?_).comp Int.cast).congr fun z _ => ?_⟩
    · rw [sub_eq_sub_iff_sub_eq_sub.1 (show ψ z' - ψ z = l (arch z') - l (arch z) by simpa using h _ m)]
    · simpa [round_eq, mul_add, add_assoc] using (digit_coe M (l (arch z) + (ψ z - l (arch z)).out)).symm
  choose N h using fun ω => this (ψ ω)
  have n : ∏ ω, N ω ≠ 0 := Finset.prod_ne_zero_iff.2 fun ω _ => (h ω).ne_zero
  exact ⟨_, .pi n fun ω => (h ω).mono n (Finset.dvd_prod_of_mem _ (by simp))⟩

theorem exists_moderate (u : Idele) {a : ℝ} (p : 0 < a) (b : ℝ) : ∃ (W : Set Idele) (F : Finset ℚ), IsCompact W ∧
    (∀ x, inorm x ∈ Set.Icc a b → ∃ y ∈ W, ∃ k, y * diag k = x) ∧
      ∀ x ∈ W, ∀ t, x.1 * algebraMap ℚ Adele t ∈ cube 2 ∨ (u * x).1 * algebraMap ℚ Adele t ∈ cube 2 → t ∈ F := by
  let C : Set Idele := ofClass '' {c : Ideles.Class | pos c = 0}
  have hc : IsCompact C := isCompact_ker.image ofClass.continuous
  have w := ((isCompact_Icc (a := -b.log) (b := -a.log)).image continuous_realIdele).mul hc
  have f := finite_of_isCompact (((w.union (w.smul u)).inv.image Units.continuous_val).mul (isCompact_cube (r := 2)))
  refine ⟨_, f.toFinset, w, fun x m => ?_, fun x m t k => f.mem_toFinset.2 ?_⟩
  · have q := inorm_pos x
    let z : Idele := (realIdele (-(inorm x).log))⁻¹ * x
    have hz1 : inorm z = 1 := by simp [z, Real.exp_log q, q.ne']
    have hpos : pos (toClass z) = 0 := by simp [pos_toClass, hz1]
    have hmem : ofClass (toClass z) ∈ C := ⟨toClass z, hpos, rfl⟩
    refine ⟨realIdele (-(inorm x).log) * ofClass (toClass z),
      Set.mul_mem_mul ⟨-(inorm x).log, ⟨by gcongr; exact m.2, by gcongr; exact m.1⟩, rfl⟩ hmem,
      ratPart z, ?_⟩
    have hzeq := (eq_diag_mul_ofClass z).symm
    change diag (ratPart z) * ofClass (toClass z) = z at hzeq
    rw [mul_assoc, mul_comm (ofClass (toClass z)), hzeq, mul_inv_cancel_left]
  · obtain k | k := k
    exacts [⟨_, ⟨x⁻¹, Set.inv_mem_inv.2 (.inl m), rfl⟩, _, k, x.inv_mul_cancel_left _⟩,
      ⟨_, ⟨(u * x)⁻¹, Set.inv_mem_inv.2 (.inr ⟨x, m, rfl⟩), rfl⟩, _, k, (u * x).inv_mul_cancel_left _⟩]

theorem exists_lattice (F : Finset ℚ) : ∃ w : Fin 1 → ℚ, LinearIndependent ℤ w ∧ ∃ k : ℕ,
    ∀ t ∈ F, ∃ l : Fin 1 → ℤ, ∑ j, ‖l j‖ ≤ k ∧ ∑ j, l j • w j = t := by
  let n : ℕ := ∏ t ∈ F, t.den
  have hn_pos : 0 < n := Finset.prod_pos fun t _ => t.pos
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
  let coeff (t : ℚ) : ℤ := t.num * ((n / t.den : ℕ) : ℤ)
  have hmul (t : ℚ) (ht : t ∈ F) : (coeff t : ℚ) * (n : ℚ)⁻¹ = t := by
    have hd : t.den ∣ n := Finset.dvd_prod_of_mem _ ht
    have hcast : ((n / t.den : ℕ) : ℚ) = (n : ℚ) / (t.den : ℚ) := Nat.cast_div hd (Nat.cast_ne_zero.2 t.den_nz)
    simp only [coeff, Int.cast_mul, Int.cast_natCast, hcast]
    have h1 : (n : ℚ) / (t.den : ℚ) * (n : ℚ)⁻¹ = (t.den : ℚ)⁻¹ := by field_simp [hn_ne]
    rw [mul_assoc, h1, ← div_eq_mul_inv, Rat.num_div_den]
  obtain ⟨k, hk⟩ := Finite.exists_le fun t : F => (coeff t.1).natAbs
  refine ⟨fun _ => (n : ℚ)⁻¹, ?_, k, fun t ht => ⟨fun _ => coeff t, ?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Fin.sum_univ_one, zsmul_eq_mul, mul_eq_zero, inv_eq_zero, hn_ne, or_false, Int.cast_eq_zero] at hg
    exact hg
  · simp only [Fin.sum_univ_one, Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hk ⟨t, ht⟩
  · simp only [Fin.sum_univ_one, zsmul_eq_mul]
    exact hmul t ht

theorem eq_zero_of_relation {u : Idele} (n : (u : Ideles.Class) ≠ 1) {a b : ℚ} (h : algebraMap ℚ Adele a + u.1 * algebraMap ℚ Adele b = 0) :
    a = 0 ∧ b = 0 := by
  have : Nontrivial Adele := arch.domain_nontrivial
  obtain rfl | z := eq_or_ne b 0
  · simpa using h
  have e : algebraMap ℚ Adele (-a * b⁻¹) = u.1 := by rw [map_mul, map_neg, neg_eq_of_add_eq_zero_right h, mul_assoc, ← map_mul]; simp [z]
  exact (n ((toClass_eq_one_iff u).2 ⟨.mk0 (-a * b⁻¹) fun k => u.ne_zero (by rw [← e, k, map_zero]), Units.ext e⟩)).elim

variable {κ : Type}

def bases (u : Idele) (w : κ → ℚ) (x : Idele) : κ ⊕ κ → Adele :=
  Sum.elim (fun j => x.1 * algebraMap ℚ Adele (w j)) fun j => (u * x).1 * algebraMap ℚ Adele (w j)

theorem no_relation [Fintype κ] {u : Idele} (n : (u : Ideles.Class) ≠ 1) {w : κ → ℚ} (free : LinearIndependent ℤ w) (x) (h : κ ⊕ κ → ℤ)
    (e : ∑ j, h j • bases u w x j = 0) : h = 0 := by
  have := eq_zero_of_relation n (a := ∑ j, h (.inl j) • w j) (b := ∑ j, h (.inr j) • w j) (x.mul_right_eq_zero.1 (by
    rw [← e, Fintype.sum_sum_type]
    simp only [bases, Sum.elim_inl, Sum.elim_inr, mul_add, map_sum, Finset.mul_sum, zsmul_eq_mul, map_mul, map_intCast, Units.val_mul]
    refine congrArg₂ _ ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring))
  rw [Fintype.linearIndependent_iff] at free
  ext (j | j); exacts [free (h <| .inl ·) this.1 j, free (h <| .inr ·) this.2 j]

end GaussianFoundations.Theta.Marks
