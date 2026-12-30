import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace GaussianFoundations
open Finset Filter Topology Real

def binTail (p : ℝ) : (m k : ℕ) → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => (1 - p) * binTail p m (k + 1) + p * binTail p m k

variable {p q ε t : ℝ} {m k : ℕ}

@[simp] theorem binTail_zero (p m) : binTail p m 0 = 1 := by simp [binTail]
@[simp] theorem binTail_nil (p k) : binTail p 0 (k + 1) = 0 := by simp [binTail]
theorem binTail_succ (p m k) : binTail p (m + 1) (k + 1) = (1 - p) * binTail p m (k + 1) + p * binTail p m k := by simp [binTail]

theorem binTail_eq_zero (p) (h : m < k) : binTail p m k = 0 := by fun_induction binTail p m k <;> simp_all [Nat.le_of_lt]
theorem binTail_one (p m) : binTail p m 1 = 1 - (1 - p) ^ m := by induction m <;> simp [binTail_succ, *]; ring
theorem binTail_self (p m) : binTail p m m = p ^ m := by induction m <;> simp [binTail_succ, binTail_eq_zero, pow_succ', *]

theorem binTail_sub (p m k) : binTail p m k - binTail p m (k + 1) = m.choose k * p ^ k * (1 - p) ^ (m - k) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k
    · simp [binTail_one]
    have : (m.choose (k + 1) : ℝ) * (1 - p) ^ (m - k) = m.choose (k + 1) * ((1 - p) ^ (m - (k + 1)) * (1 - p)) := by
      obtain l | l := lt_or_ge m (k + 1)
      · simp [Nat.choose_eq_zero_of_lt l]
      · rw [← pow_succ]; congr 2; omega
    rw [binTail_succ, binTail_succ, Nat.choose_succ_succ', Nat.add_sub_add_right]; push_cast
    linear_combination (1 - p) * ih (k + 1) + p * ih k - p ^ (k + 1) * this

theorem binTail_eq_sum (p m k) : binTail p m k = ∑ i ∈ Icc k m, m.choose i * p ^ i * (1 - p) ^ (m - i) := by
  obtain l | l := lt_or_ge m k
  · simp [binTail_eq_zero, l]
  have := sum_Icc_sub l (-binTail p m ·)
  simp only [neg_sub_neg, binTail_sub] at this; simp [this, binTail_eq_zero]

theorem one_sub_binTail (p m k) : 1 - binTail p m k = binTail (1 - p) m (m + 1 - k) := by
  fun_induction binTail p m k with
  | case1 | case2 => simp [binTail_eq_zero]
  | case3 m k h h' =>
    obtain l | l := lt_or_ge m k
    · simp [binTail_eq_zero, l, Nat.lt_succ_of_lt l, Nat.sub_eq_zero_of_le l]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.sub_add_comm l] at *
    rw [binTail_succ, ← h, ← h']; ring

theorem sum_binTail (p m) : ∑ r ∈ range m, binTail p m (r + 1) = m * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [binTail_succ, sum_add_distrib, ← mul_sum]
    rw [sum_range_succ, sum_range_succ', ih]; simp [binTail_eq_zero]; ring

theorem sum_choose_mul_eq_binTail (p : ℝ) (m k : ℕ) :
    ∑ i ∈ Icc (k + 1) (m + 1), (m + 1).choose i * i * p ^ (i - 1) * (1 - p) ^ (m + 1 - i) = (m + 1) * binTail p m k := by
  rw [binTail_eq_sum, mul_sum, ← map_add_right_Icc, sum_map]
  refine sum_congr rfl fun i _ => ?_
  have : ((m + 1).choose (i + 1) : ℝ) * (i + 1) = (m + 1) * m.choose i := mod_cast (Nat.add_one_mul_choose_eq m i).symm
  simp [this, mul_assoc]

theorem sum_choose_mul_pow_le (hp : 0 ≤ p) (ht : 1 ≤ t) (m k : ℕ) : ∑ i ∈ Icc k m, m.choose i * p ^ i ≤ exp (t * p * m) / t ^ k := by
  rw [le_div_iff₀ (by positivity), sum_mul, mul_comm _ (m : ℝ), exp_nat_mul]
  calc _ ≤ ∑ i ∈ Icc k m, m.choose i * p ^ i * t ^ i := by gcongr with i h; exact (mem_Icc.1 h).1
    _ ≤ ∑ i ∈ range (m + 1), m.choose i * p ^ i * t ^ i := sum_le_sum_of_subset_of_nonneg (by grind) (by intros; positivity)
    _ = (t * p + 1) ^ m := by rw [add_pow]; congr! 1; ring
    _ ≤ _ := by gcongr; exact add_one_le_exp _

variable (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

theorem binTail_antitone (m) : Antitone (binTail p m) := antitone_nat_of_succ_le fun k => by
  have := sub_nonneg.2 h1
  rw [← sub_nonneg, binTail_sub]; positivity

theorem binTail_le_one (m k) : binTail p m k ≤ 1 := by simpa using binTail_antitone h0 h1 m k.zero_le
theorem binTail_nonneg (m k) : 0 ≤ binTail p m k :=
  (binTail_eq_zero p (by omega)).ge.trans (binTail_antitone h0 h1 m (k.le_add_right (m + 1)))

omit h1 in
theorem binTail_mono (l : p ≤ q) (h1 : q ≤ 1) (m k) : binTail p m k ≤ binTail q m k := by
  fun_induction binTail p m k with
  | case1 | case2 => simp
  | case3 m k h h' =>
    rw [binTail_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 (binTail_antitone (h0.trans l) h1 m k.le_succ)),
      mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 (l.trans h1)) (sub_nonneg.2 h)]

theorem bernoulli_mgf_le (t : ℝ) : 1 - p + p * exp t ≤ exp (p * t + t ^ 2 / 8) := by
  rcases h0.eq_or_lt with rfl | hp0
  · simp [one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  rcases h1.eq_or_lt with rfl | hp1
  · simp; positivity
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  let d (x : ℝ) := 1 - p + p * exp x
  have hd (x : ℝ) : 0 < d x := by positivity
  let q (x : ℝ) := p * exp x / d x
  let g (x : ℝ) := log (d x) - p * x - x ^ 2 / 8
  let g' (x : ℝ) := q x - p - x / 4
  have hd_deriv (x : ℝ) : HasDerivAt d (p * exp x) x :=
    ((hasDerivAt_exp x).const_mul p).const_add (1 - p)
  have hq_deriv (x : ℝ) : HasDerivAt q (q x * (1 - q x)) x := by
    have h := ((hasDerivAt_exp x).const_mul p).div (hd_deriv x) (hd x).ne'
    convert h using 1
    have hne : d x ≠ 0 := (hd x).ne'
    dsimp [q, d] at hne ⊢
    field_simp
  have hg_deriv (x : ℝ) : HasDerivAt g (g' x) x := by
    have h1 := ((hd_deriv x).log (hd x).ne').sub (by simpa using (hasDerivAt_id x).const_mul p)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 8 using 1
      ring
    exact h1.sub h2
  have hg'_deriv (x : ℝ) : HasDerivAt g' (q x * (1 - q x) - 1 / 4) x :=
    ((hq_deriv x).sub_const p).sub (by simpa using (hasDerivAt_id x).div_const 4)
  have hg'_anti : Antitone g' := antitone_of_deriv_nonpos (fun x => (hg'_deriv x).differentiableAt) fun x => by
    rw [(hg'_deriv x).deriv]
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hg'0 : g' 0 = 0 := by simp [g', q, d]
  have hg0 : g 0 = 0 := by simp [g, d]
  have hg_le : g t ≤ 0 := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt) fun x _ => hg_deriv x
      have hc0 : 0 ≤ g' c := hg'0.symm.trans_le (hg'_anti hc.2.le)
      rw [hslope, hg0, zero_sub, zero_sub] at hc0
      nlinarith [div_mul_cancel₀ (-g t) (neg_ne_zero.2 ht.ne), mul_nonneg hc0 (neg_pos.2 ht).le]
    · exact hg0.le
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt) fun x _ => hg_deriv x
      have hc0 : g' c ≤ 0 := (hg'_anti hc.1.le).trans_eq hg'0
      rw [hslope, hg0, sub_zero, sub_zero] at hc0
      nlinarith [div_mul_cancel₀ (g t) ht.ne', mul_nonpos_of_nonpos_of_nonneg hc0 ht.le]
  have hlog : log (d t) ≤ p * t + t ^ 2 / 8 := by dsimp [g] at hg_le; linarith
  simpa [d, exp_log (hd t)] using exp_le_exp.2 hlog

theorem binTail_le_exp (ht : 0 ≤ t) (m k : ℕ) : binTail p m k * exp t ^ k ≤ (1 - p + p * exp t) ^ m := by
  fun_induction binTail p m k with
  | case1 => simpa using one_le_pow₀ (by nlinarith [one_le_exp ht])
  | case2 => simp
  | case3 m k h h' =>
    have := sub_nonneg.2 h1
    simp only [Nat.succ_eq_add_one]; linear_combination (1 - p) * h + p * exp t * h'

theorem binTail_hoeffding (hε : 0 ≤ ε) (h : (p + ε) * m ≤ k) : binTail p m k ≤ exp (-2 * ε ^ 2 * m) := by
  have := sub_nonneg.2 h1
  have := (binTail_le_exp h0 h1 (t := 4 * ε) (by positivity) m k).trans (pow_le_pow_left₀ (by positivity) (bernoulli_mgf_le h0 h1 _) m)
  rw [← le_div_iff₀ (by positivity), ← exp_nat_mul, ← exp_nat_mul, ← exp_sub] at this
  exact this.trans (exp_le_exp.2 (by nlinarith))

theorem one_sub_binTail_hoeffding (hε : 0 ≤ ε) (h : k ≤ (p - ε) * m + 1) : 1 - binTail p m k ≤ exp (-2 * ε ^ 2 * m) := by
  have : (m + 1 : ℝ) ≤ (m + 1 - k : ℕ) + k := by norm_cast; omega
  rw [one_sub_binTail]; exact binTail_hoeffding (by linarith) (by linarith) hε (by linarith)

omit h0 h1 in
theorem tendsto_hoeffding (hε : 0 < ε) : Tendsto (fun m : ℕ => exp (-2 * ε ^ 2 * m)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith))

theorem tendsto_binTail_zero {k : ℕ → ℕ} (h : p < t) (hk : ∀ᶠ m : ℕ in atTop, t * m ≤ k m) :
    Tendsto (fun m => binTail p m (k m)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => binTail_nonneg h0 h1 ..) (hk.mono fun m l => binTail_hoeffding h0 h1 (sub_pos.2 h).le (by linarith))
    (tendsto_hoeffding (sub_pos.2 h))

theorem tendsto_binTail_one {k : ℕ → ℕ} (h : t < p) (hk : ∀ᶠ m : ℕ in atTop, k m ≤ t * m + 1) :
    Tendsto (fun m => binTail p m (k m)) atTop (𝓝 1) := by
  simpa using (squeeze_zero' (.of_forall fun m => sub_nonneg.2 (binTail_le_one h0 h1 m (k m)))
    (hk.mono fun m l => one_sub_binTail_hoeffding h0 h1 (sub_pos.2 h).le (by linarith)) (tendsto_hoeffding (sub_pos.2 h))).const_sub 1

omit h0 h1

theorem card_range_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : #{r ∈ range j | ((r : ℕ) + 1 : ℝ) ≤ x} ≤ x :=
  le_trans (Nat.cast_le.2 ((card_le_card fun r h => mem_range.2 (Nat.le_floor (by simpa using (mem_filter.1 h).2))).trans (card_range _).le))
    (Nat.floor_le hx)

theorem eventually_sum_min_binTail (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ p a w : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ a → 0 ≤ w →
    ∑ r ∈ range j, min a (w * binTail p j (r + 1)) ≤ j * ((p + ε) * a + ε * w) := by
  filter_upwards [(tendsto_hoeffding hε).eventually_le_const hε] with j hj p a w h0 h1 ha hw
  have := card_range_le j (x := (p + ε) * j) (by positivity)
  calc _ ≤ ∑ r ∈ range j, ((if (r + 1 : ℝ) ≤ (p + ε) * j then 1 else 0) * a + w * ε) := sum_le_sum fun r _ => ?_
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_range, nsmul_eq_mul]; nlinarith
  split
  · exact (min_le_left ..).trans (by nlinarith)
  · have := binTail_hoeffding h0 h1 hε.le (m := j) (k := r + 1) (by push_cast; linarith)
    exact (min_le_right ..).trans (by nlinarith)

theorem eventually_sum_binTail (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∑ r ∈ range j with j * p < (r : ℕ) + 1, binTail p j (r + 1) ≤ ε * j := by
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [(tendsto_hoeffding hδ).eventually_le_const hδ,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop 1] with j hj big p h0 h1
  let I := Ico ⌊j * p⌋₊ (⌊j * p⌋₊ + ⌈ε / 3 * j⌉₊)
  have : #{r ∈ range j | r ∈ I} ≤ ε / 3 * j + 1 :=
    le_trans (Nat.cast_le.2 ((card_le_card fun r h => (mem_filter.1 h).2).trans (by simp [I]))) (Nat.ceil_lt_add_one (by positivity)).le
  rw [sum_filter]
  calc _ ≤ ∑ r ∈ range j, ((if r ∈ I then 1 else 0) + ε / 3) := sum_le_sum fun r _ => ?_
    _ ≤ _ := by rw [sum_add_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul]; linarith
  split_ifs with l m <;> try linarith [binTail_le_one h0 h1 j (r + 1)]
  have f : ⌊j * p⌋₊ < r + 1 := (Nat.floor_lt (by positivity)).2 (by simpa)
  have : (⌊j * p⌋₊ + ⌈ε / 3 * j⌉₊ : ℝ) ≤ r := by rw [mem_Ico] at m; exact_mod_cast (by omega)
  linarith [binTail_hoeffding h0 h1 hδ.le (m := j) (k := r + 1) (by push_cast; linarith [Nat.lt_floor_add_one (j * p), Nat.le_ceil (ε / 3 * j)])]

end GaussianFoundations
