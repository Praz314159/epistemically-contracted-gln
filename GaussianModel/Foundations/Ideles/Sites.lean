import Mathlib.Data.Nat.ModEq
import GaussianModel.Foundations.Ideles.TestFunctions
import GaussianModel.Foundations.Ideles.Flow

noncomputable section
namespace GaussianFoundations.Ideles
open Filter Topology Function Set MeasureTheory
open scoped Classical

variable {α β : Type*} {N j : ℕ} {y : Adele → α} {x u : Idele} {z z' : Adele} {a b : ℚ} {δ ε : ℝ}

def site (x : Idele) (z : Adele) (a : ℚ) : Adele := z + x.1 * algebraMap ℚ Adele a

@[simp] theorem site_zero (x : Idele) (z : Adele) : site x z 0 = z := by simp [site]
@[simp] theorem site_site (x : Idele) (z : Adele) (a b : ℚ) : site x (site x z a) b = site x z (a + b) := by
  simp [site, mul_add, add_assoc]
theorem site_sub (x : Idele) (z : Adele) (a b : ℚ) : site x z a - site x z b = x.1 * algebraMap ℚ Adele (a - b) := by
  simp [site, mul_sub]
theorem site_mul_diag (x : Idele) (z : Adele) (b : ℚˣ) (a : ℚ) :
    site (x * diag b) z a = site x z (b * a) := by simp [site, mul_assoc]
@[fun_prop] theorem continuous_site (x : Idele) (a : ℚ) : Continuous fun z => site x z a := by
  unfold site; fun_prop
theorem site_injective (x : Idele) (z : Adele) : Injective (site x z) := fun a b h => by
  have : algebraMap ℚ Adele (a - b) = 0 := by
    have h1 : x.1 * algebraMap ℚ Adele (a - b) = 0 := by rw [← site_sub x z, h, sub_self]
    have := congrArg (x⁻¹.1 * ·) h1
    simpa [← mul_assoc] using this
  have h2 := congrArg arch this
  simp only [arch_algebraMap, map_zero, Rat.cast_eq_zero] at h2
  exact sub_eq_zero.1 h2

theorem finite_sites {C : Set Adele} (h : IsCompact C) (x : Idele) (z : Adele) : (site x z ⁻¹' C).Finite := by
  refine (finite_of_isCompact ((h.image (continuous_sub_right z)).image (continuous_const_mul x⁻¹.1))).subset ?_
  rintro a (m : site x z a ∈ C)
  exact ⟨x.1 * algebraMap ℚ Adele a, ⟨site x z a, m, by simp [site]⟩, by simp [← mul_assoc]⟩

def fine : Filter Idele := comap inorm (𝓝 0)

theorem tendsto_inorm : Tendsto inorm fine (𝓝 0) := tendsto_comap

theorem eventually_fine {P : Idele → Prop} : (∀ᶠ x in fine, P x) ↔ ∃ ε > 0, ∀ x, inorm x ≤ ε → P x := by
  simp only [fine, eventually_comap, Metric.eventually_nhds_iff, Real.dist_eq, sub_zero]
  constructor
  · rintro ⟨ε, p, h⟩
    exact ⟨ε / 2, half_pos p, fun x l => h (by rw [abs_of_pos (inorm_pos x)]; linarith) x rfl⟩
  · rintro ⟨ε, p, h⟩
    exact ⟨ε, p, fun {y} l x e => h x (by rw [← e, abs_of_pos (inorm_pos x)] at l; exact l.le)⟩

theorem tendsto_pos : Tendsto (fun x : Idele => pos (x : Class)) fine atTop := by
  have : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact this.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inorm, .of_forall inorm_pos⟩)

theorem eventually_norm_nat {N : ℕ} (n : N ≠ 0) : ∀ᶠ p : Place in cofinite, ‖(N : ℚ_[p.1])‖ = 1 := by
  rw [Filter.Eventually, Filter.mem_cofinite]
  refine (N.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset fun p hp => ?_
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hp
  exact Nat.mem_primeFactors.2 ⟨p.2, by_contra fun nd =>
    hp (Padic.norm_natCast_eq_one_iff.2 (p.2.coprime_iff_not_dvd.2 nd)), n⟩

/-! ### CRT approximation and 1D arithmetic-progression structure of `box x z` -/

theorem norm_sub_le_of_toZModPow_eq {p : Place} {k : ℕ} {w : ℤ_[p.1]} {m : ℕ}
    (h : PadicInt.toZModPow k (m : ℤ_[p.1]) = PadicInt.toZModPow k w) :
    ‖(m : ℚ_[p.1]) - (w : ℚ_[p.1])‖ ≤ (pnorm p : ℝ) ^ (-(k : ℤ)) := by
  have hmem : (m : ℤ_[p.1]) - w ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow] at hmem
  have hle := (PadicInt.norm_le_pow_iff_mem_span_pow ((m : ℤ_[p.1]) - w) k).2 hmem
  simpa [PadicInt.norm_def] using hle

theorem exists_nat_approx (S : Finset Place) (e : Place → ℕ) (w : ZHat) :
    ∃ m : ℕ, 0 < m ∧ ∀ p ∈ S, ‖(m : ℚ_[p.1]) - (w p : ℚ_[p.1])‖ ≤ (pnorm p : ℝ) ^ (-(e p : ℤ)) := by
  have haux : ∀ T : Finset Place, ∃ m : ℕ, ∀ p ∈ T,
      PadicInt.toZModPow (e p) (m : ℤ_[p.1]) = PadicInt.toZModPow (e p) (w p) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert p T hp ih =>
      obtain ⟨m₀, hm₀⟩ := ih
      let M := ∏ q ∈ T, q.1 ^ e q
      have hcop : (p.1 ^ e p).Coprime M :=
        Nat.Coprime.prod_right fun q hq =>
          ((Nat.coprime_primes p.2 q.2).2 (fun h => hp (Subtype.ext h ▸ hq))).pow _ _
      let r := (PadicInt.toZModPow (e p) (w p)).val
      let cr := Nat.chineseRemainder hcop r m₀
      refine ⟨cr.1, fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hqT
      · have hmod : (cr.1 : ZMod (q.1 ^ e q)) = (r : ZMod (q.1 ^ e q)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).2 cr.2.1
        rw [map_natCast, hmod, ZMod.natCast_zmod_val]
      · have hdvd : q.1 ^ e q ∣ M := Finset.dvd_prod_of_mem _ hqT
        have hmod : (cr.1 : ZMod (q.1 ^ e q)) = (m₀ : ZMod (q.1 ^ e q)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).2 (cr.2.2.of_dvd hdvd)
        rw [map_natCast, hmod, ← map_natCast (PadicInt.toZModPow (e q)), hm₀ q hqT]
  obtain ⟨m₀, hm₀⟩ := haux S
  let M := ∏ q ∈ S, q.1 ^ e q
  have hMpos : 0 < M := Finset.prod_pos fun q _ => pow_pos q.2.pos _
  refine ⟨m₀ + M, Nat.add_pos_right _ hMpos, fun p hp => norm_sub_le_of_toZModPow_eq ?_⟩
  have hdvd : p.1 ^ e p ∣ M := Finset.dvd_prod_of_mem _ hp
  rw [Nat.cast_add, map_add, hm₀ p hp, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 hdvd, add_zero]

theorem exists_base (x : Idele) (z : Adele) : ∃ r₀ : ℚ, site x z r₀ ∈ integral := by
  let S : Finset Place := (eventually_cofinite.1 z.2.2).toFinset
  let e (p : Place) : ℕ := (-((ev p z).valuation)).toNat
  let M : ℕ := ∏ p ∈ S, p.1 ^ e p
  have hMne : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.2.ne_zero
  have hMnorm_mem (p : Place) (hp : p ∈ S) : ‖(M : ℚ_[p.1])‖ = (pnorm p : ℝ) ^ (-(e p : ℤ)) := by
    have hsplit : M = p.1 ^ e p * ∏ q ∈ S.erase p, q.1 ^ e q := (Finset.mul_prod_erase S _ hp).symm
    have hcop : p.1.Coprime (∏ q ∈ S.erase p, q.1 ^ e q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes p.2 q.2).2 (fun h => (Finset.ne_of_mem_erase hq) (Subtype.ext h.symm))).pow_right _
    rw [hsplit, Nat.cast_mul, norm_mul, Padic.norm_natCast_eq_one_iff.2 hcop, mul_one,
      Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hMnorm_notMem (p : Place) (hp : p ∉ S) : ‖(M : ℚ_[p.1])‖ = 1 := by
    have hcop : p.1.Coprime M :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes p.2 q.2).2 (fun h => hp (Subtype.ext h ▸ hq))).pow_right _
    exact Padic.norm_natCast_eq_one_iff.2 hcop
  have hMz (p : Place) : ‖(M : ℚ_[p.1]) * ev p z‖ ≤ 1 := by
    rw [norm_mul]
    by_cases hp : p ∈ S
    · by_cases hz0 : ev p z = 0
      · simp [hz0]
      · rw [hMnorm_mem p hp, Padic.norm_eq_zpow_neg_valuation hz0, ← zpow_add₀ (pnorm_pos p).ne']
        refine zpow_le_one_of_nonpos₀ (one_lt_pnorm' p).le ?_
        have hle := Int.self_le_toNat (-(ev p z).valuation)
        change -(e p : ℤ) + -(ev p z).valuation ≤ 0
        have he : (e p : ℤ) = ((-(ev p z).valuation).toNat : ℤ) := rfl
        omega
    · have hz1 : ‖ev p z‖ ≤ 1 := by
        by_contra hlt
        exact hp ((eventually_cofinite.1 z.2.2).mem_toFinset.2 hlt)
      rw [hMnorm_notMem p hp, one_mul]; exact hz1
  let u : ZHatUnit := (toClass x).2
  have hu_norm (p : Place) : ‖((u p : ℤ_[p.1]) : ℚ_[p.1])‖ = 1 := PadicInt.norm_units (u p)
  have hu_ne (p : Place) : ((u p : ℤ_[p.1]) : ℚ_[p.1]) ≠ 0 := norm_pos_iff.1 (by linarith [hu_norm p])
  let w : ZHat := fun p => ⟨-((M : ℚ_[p.1]) * ev p z) * ((u p : ℤ_[p.1]) : ℚ_[p.1])⁻¹, by
    rw [norm_mul, norm_neg, norm_inv, hu_norm, inv_one, mul_one]; exact hMz p⟩
  obtain ⟨m, -, hm⟩ := exists_nat_approx S e w
  let q : ℚˣ := ratPart x
  refine ⟨(q : ℚ)⁻¹ * ((m : ℚ) / (M : ℚ)), fun p => ?_⟩
  have hxq : ev p x.1 = (q : ℚ_[p.1]) * ((u p : ℤ_[p.1]) : ℚ_[p.1]) := by
    conv_lhs => rw [eq_diag_mul_ofClass x]
    simp [Units.val_mul, u, toClass, q]
  have hev : ev p (site x z ((q : ℚ)⁻¹ * ((m : ℚ) / (M : ℚ)))) =
      ev p z + ((u p : ℤ_[p.1]) : ℚ_[p.1]) * ((m : ℚ_[p.1]) / (M : ℚ_[p.1])) := by
    rw [site, map_add, map_mul, hxq, ev_algebraMap]
    push_cast
    have hqne : ((q : ℚ) : ℚ_[p.1]) ≠ 0 := Rat.cast_ne_zero.2 q.ne_zero
    field_simp [hqne]
  rw [hev]
  by_cases hp : p ∈ S
  · have hM0 : (M : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.2 hMne
    have hfac : ev p z + ((u p : ℤ_[p.1]) : ℚ_[p.1]) * ((m : ℚ_[p.1]) / (M : ℚ_[p.1])) =
        ((u p : ℤ_[p.1]) : ℚ_[p.1]) / (M : ℚ_[p.1]) * ((m : ℚ_[p.1]) - (w p : ℚ_[p.1])) := by
      simp only [w]
      have hu0 := hu_ne p
      field_simp [hM0, hu0]
      ring
    rw [hfac, norm_mul, norm_div, hu_norm, hMnorm_mem p hp, one_div, zpow_neg, inv_inv]
    calc (pnorm p : ℝ) ^ (e p : ℤ) * ‖(m : ℚ_[p.1]) - (w p : ℚ_[p.1])‖
        ≤ (pnorm p : ℝ) ^ (e p : ℤ) * (pnorm p : ℝ) ^ (-(e p : ℤ)) :=
          mul_le_mul_of_nonneg_left (hm p hp) (zpow_nonneg (pnorm_pos p).le _)
      _ = 1 := by rw [← zpow_add₀ (pnorm_pos p).ne', add_neg_cancel, zpow_zero]
  · have hz1 : ‖ev p z‖ ≤ 1 := by
      by_contra hlt
      exact hp ((eventually_cofinite.1 z.2.2).mem_toFinset.2 hlt)
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le hz1 ?_)
    rw [norm_mul, norm_div, hu_norm, hMnorm_notMem p hp, one_mul, div_one]
    exact norm_nat_le p m

theorem mem_integral_site_iff {r₀ : ℚ} (hr₀ : site x z r₀ ∈ integral) {a : ℚ} :
    site x z a ∈ integral ↔ ∃ k : ℤ, a = r₀ + (ratPart x : ℚ)⁻¹ * k := by
  have hdiff : site x z a ∈ integral ↔ x.1 * algebraMap ℚ Adele (a - r₀) ∈ integral := by
    rw [← site_sub x z a r₀]
    exact ⟨fun h => sub_mem h hr₀, fun h => by simpa using add_mem h hr₀⟩
  have hq : x.1 * algebraMap ℚ Adele (a - r₀) ∈ integral ↔
      algebraMap ℚ Adele ((ratPart x : ℚ) * (a - r₀)) ∈ integral := by
    refine forall_congr' fun p => ?_
    have h1 : ‖ev p (x.1 * algebraMap ℚ Adele (a - r₀))‖ =
        ‖ev p (algebraMap ℚ Adele ((ratPart x : ℚ) * (a - r₀)))‖ := by
      conv_lhs => rw [eq_diag_mul_ofClass x]
      simp [Units.val_mul, map_mul, norm_mul, diag_val, ev_algebraMap, ev_ofClass,
        PadicInt.norm_units, Rat.cast_mul]
    rw [h1]
  rw [hdiff, hq]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_int_of_mem_integral h
    refine ⟨k, ?_⟩
    have hqne : (ratPart x : ℚ) ≠ 0 := (ratPart x).ne_zero
    have : a - r₀ = (ratPart x : ℚ)⁻¹ * k := by
      rw [hk]; field_simp [hqne]
    linarith
  · rintro ⟨k, rfl⟩
    have : (ratPart x : ℚ) * (r₀ + (ratPart x : ℚ)⁻¹ * k - r₀) = (k : ℚ) := by
      rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ (ratPart x).ne_zero, one_mul]
    rw [this]; intro p; simp only [ev_algebraMap, Rat.cast_intCast]
    exact Padic.norm_int_le_one _

theorem arch_site_ap (x : Idele) (z : Adele) (r₀ : ℚ) (k : ℤ) :
    arch (site x z (r₀ + (ratPart x : ℚ)⁻¹ * k)) = arch (site x z r₀) + inorm x * k := by
  have hx : arch x.1 = (ratPart x : ℝ) * inorm x := by
    conv_lhs => rw [eq_diag_mul_ofClass x]
    rw [Units.val_mul, map_mul, diag_val, arch_algebraMap, arch_ofClass,
      show pos (.ofAdd (-Real.log (inorm x)), _) = -Real.log (inorm x) from rfl,
      neg_neg, Real.exp_log (inorm_pos x)]
  rw [← site_site, site, map_add, map_mul, arch_algebraMap, hx]
  push_cast
  have hqne : ((ratPart x : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (ratPart x).ne_zero
  field_simp [hqne]

theorem ev_site_ap (p : Place) (x : Idele) (z : Adele) (r₀ : ℚ) (k : ℤ) :
    ev p (site x z (r₀ + (ratPart x : ℚ)⁻¹ * k)) =
      ev p (site x z r₀) + (((toClass x).2 p : ℤ_[p.1]) : ℚ_[p.1]) * (k : ℚ_[p.1]) := by
  have hx : ev p x.1 = (ratPart x : ℚ_[p.1]) * (((toClass x).2 p : ℤ_[p.1]) : ℚ_[p.1]) := by
    conv_lhs => rw [eq_diag_mul_ofClass x]
    simp [Units.val_mul, toClass]
  rw [← site_site, site, map_add, map_mul, ev_algebraMap, hx]
  push_cast
  have hqne : ((ratPart x : ℚ) : ℚ_[p.1]) ≠ 0 := Rat.cast_ne_zero.2 (ratPart x).ne_zero
  field_simp [hqne]

theorem card_int_Icc_bounds {t s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    (b - a) / s - 1 ≤ ((Finset.Icc ⌈(a - t) / s⌉ ⌊(b - t) / s⌋).card : ℝ) ∧
    ((Finset.Icc ⌈(a - t) / s⌉ ⌊(b - t) / s⌋).card : ℝ) ≤ (b - a) / s + 1 := by
  rw [Int.card_Icc]
  have hfl : (b - t) / s - 1 < ⌊(b - t) / s⌋ := Int.sub_one_lt_floor _
  have hfl' : (⌊(b - t) / s⌋ : ℝ) ≤ (b - t) / s := Int.floor_le _
  have hcl : (a - t) / s ≤ ⌈(a - t) / s⌉ := Int.le_ceil _
  have hcl' : (⌈(a - t) / s⌉ : ℝ) < (a - t) / s + 1 := Int.ceil_lt_add_one _
  have hdiff : (b - t) / s - (a - t) / s = (b - a) / s := by ring
  constructor
  · have h1 : ((⌊(b - t) / s⌋ + 1 - ⌈(a - t) / s⌉ : ℤ) : ℝ) ≤
        ((⌊(b - t) / s⌋ + 1 - ⌈(a - t) / s⌉).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    push_cast at h1; linarith
  · by_cases hnn : 0 ≤ ⌊(b - t) / s⌋ + 1 - ⌈(a - t) / s⌉
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hnn]
      push_cast; linarith
    · rw [Int.toNat_of_nonpos (le_of_not_ge hnn), Nat.cast_zero]
      have : 0 ≤ (b - a) / s := div_nonneg (sub_nonneg.2 hab) hs.le
      linarith

theorem mem_Icc_iff_int_bounds {t s a b : ℝ} (hs : 0 < s) (k : ℤ) :
    (a ≤ t + s * k ∧ t + s * k ≤ b) ↔ k ∈ Finset.Icc ⌈(a - t) / s⌉ ⌊(b - t) / s⌋ := by
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀' hs, le_div_iff₀' hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem ncard_sites_cube_bounds {r : ℝ} (hr : 0 ≤ r) (x : Idele) (z : Adele) :
    2 * r - inorm x ≤ inorm x * (site x z ⁻¹' cube r).ncard ∧
    inorm x * (site x z ⁻¹' cube r).ncard ≤ 2 * r + inorm x := by
  obtain ⟨r₀, hr₀⟩ := exists_base x z
  let S : Finset ℤ := Finset.Icc ⌈(-r - arch (site x z r₀)) / inorm x⌉ ⌊(r - arch (site x z r₀)) / inorm x⌋
  let f : ℤ → ℚ := fun k => r₀ + (ratPart x : ℚ)⁻¹ * k
  have hf_inj : Injective f := fun k₁ k₂ h => by
    have h1 : (ratPart x : ℚ)⁻¹ * k₁ = (ratPart x : ℚ)⁻¹ * k₂ := add_left_cancel h
    exact Int.cast_injective (mul_left_cancel₀ (inv_ne_zero (ratPart x).ne_zero) h1)
  have himg : site x z ⁻¹' cube r = f '' (S : Set ℤ) := by
    ext a; constructor
    · intro ha
      obtain ⟨k, rfl⟩ := (mem_integral_site_iff hr₀).1 ha.2
      refine ⟨k, ?_, rfl⟩
      rw [Finset.mem_coe, ← mem_Icc_iff_int_bounds (inorm_pos x)]
      have harch := ha.1
      rw [Real.norm_eq_abs, abs_le, arch_site_ap] at harch
      exact harch
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, ← mem_Icc_iff_int_bounds (inorm_pos x)] at hk
      refine ⟨?_, (mem_integral_site_iff hr₀).2 ⟨k, rfl⟩⟩
      rw [Real.norm_eq_abs, abs_le, arch_site_ap]; exact hk
  rw [himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset]
  have hcb := card_int_Icc_bounds (t := arch (site x z r₀)) (a := -r) (b := r) (inorm_pos x) (by linarith)
  have hpos := inorm_pos x
  have h1 := mul_le_mul_of_nonneg_left hcb.1 hpos.le
  have h2 := mul_le_mul_of_nonneg_left hcb.2 hpos.le
  rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one, show r - -r = 2 * r by ring] at h1
  rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one, show r - -r = 2 * r by ring] at h2
  exact ⟨h1, h2⟩

/-! ### `box` and basic properties -/

def box (x : Idele) (z : Adele) : Finset ℚ := (finite_sites (isCompact_cube (r := 1)) x z).toFinset

theorem mem_box : a ∈ box x z ↔ site x z a ∈ cube 1 := Finite.mem_toFinset _
@[simp] theorem zero_mem_box : 0 ∈ box x z ↔ z ∈ cube 1 := by simp [mem_box]
theorem mem_box_site : b ∈ box x (site x z a) ↔ a + b ∈ box x z := by simp [mem_box]
theorem card_box_site : (box x (site x z a)).card = (box x z).card := Finset.card_equiv (.addLeft a) fun _ => mem_box_site
theorem mem_box_diag {b : ℚˣ} : a ∈ box (x * diag b) z ↔ (b : ℚ) * a ∈ box x z := by simp [mem_box, site_mul_diag]

theorem sub_mem_of_box (p : a ∈ box x z) (q : b ∈ box x z) : x.1 * algebraMap ℚ Adele (a - b) ∈ cube 2 := by
  rw [← site_sub x z, ← one_add_one_eq_two]; exact sub_mem_cube (mem_box.1 p) (mem_box.1 q)

theorem mem_cube_of_small {r : ℝ} (h : z' - z ∈ small N 0) (m : z ∈ cube r) : z' ∈ cube r := by
  simpa using sub_mem_cube m (small_subset_cube (neg_mem_small.2 h))

theorem site_sub_site (m : z ∈ cube 1) (h : a ∈ box x z) (p : u.1 - 1 ∈ small N δ) (q : z' - z ∈ small N ε) :
    site (u * x) z' a - site x z a ∈ small N (δ * 2 + ε) := by
  convert add_mem_small (mul_mem_small p (sub_mem_of_box h (zero_mem_box.2 m))) q using 1
  simp [site]; ring

theorem box_level (m : z ∈ cube 1) (h : u ∈ level N) : box (u * x) z = box x z := by
  have key (x u) (h : u ∈ level N) : box x z ⊆ box (u * x) z := fun a k => mem_box.2 <| mem_cube_of_small (N := N)
    (by simpa using site_sub_site (z' := z) (ε := 0) m k (sub_one_of_level h) (by simp [small])) (mem_box.1 k)
  exact subset_antisymm (by simpa using key (u * x) u⁻¹ (inv_mem h)) (key x u h)

theorem IsTest.site_level (t : IsTest N y) (m : z ∈ cube 1) (h : u ∈ Ideles.level N) (k : a ∈ box x z) :
    y (site (u * x) z a) = y (site x z a) :=
  t.level _ (mem_box.1 k) _ (mem_box.1 (by rwa [box_level m h]))
    (by simpa using site_sub_site (z' := z) (ε := 0) m k (sub_one_of_level h) (by simp [small]))

theorem ncard_sites (P : Adele → Prop) [DecidablePred fun a => P (site x z a)] :
    (site x z ⁻¹' {s ∈ cube 1 | P s}).ncard = {a ∈ box x z | P (site x z a)}.card := by
  rw [← ncard_coe_finset]; simp [mem_box]

theorem card_box : (box x z).card = (site x z ⁻¹' cube 1).ncard := (ncard_eq_toFinset_card _ _).symm

theorem card_box_near (p : 0 < ε) : ∀ᶠ x in fine, ∀ z, |inorm x * (box x z).card - volume.real (cube 1)| < ε := by
  refine eventually_fine.2 ⟨ε / 2, half_pos p, fun x hx z => ?_⟩
  have hb := ncard_sites_cube_bounds zero_le_one x z
  rw [volume_cube zero_le_one, card_box]
  rw [abs_lt]; constructor <;> linarith

theorem card_box_bounds : ∀ᶠ x in fine, ∀ z,
    volume.real (cube 1) / 2 ≤ inorm x * (box x z).card ∧ inorm x * (box x z).card ≤ 2 * volume.real (cube 1) :=
  (card_box_near (half_pos (volume_cube_pos one_pos))).mono fun x h z => by constructor <;> linarith [abs_lt.1 (h z)]

theorem lt_sites_cube {r t : ℝ} (hr : 0 ≤ r) (ht : t < 2 * r) :
    ∀ᶠ x in fine, ∀ z, t < inorm x * (site x z ⁻¹' cube r).ncard := by
  refine eventually_fine.2 ⟨(2 * r - t) / 2, by linarith, fun x hx z => ?_⟩
  linarith [(ncard_sites_cube_bounds hr x z).1]

theorem law_real_half_le : law.real {s : Adele | ‖arch s‖ ≤ 2⁻¹} = 1 / 2 := by
  rw [law_real, show cube 1 ∩ {s : Adele | ‖arch s‖ ≤ 2⁻¹} = cube 2⁻¹ by
    ext s; simp only [Set.mem_inter_iff, cube, Set.mem_setOf_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.2⟩, fun h => ⟨⟨h.1.trans (by norm_num), h.2⟩, h.1⟩⟩,
    volume_cube (by norm_num)]
  norm_num

theorem law_real_half_gt : law.real {s : Adele | ¬‖arch s‖ ≤ 2⁻¹} = 1 / 2 := by
  rw [law_real, show cube 1 ∩ {s : Adele | ¬‖arch s‖ ≤ 2⁻¹} = cube 1 \ cube 2⁻¹ by
    ext s; simp only [Set.mem_inter_iff, Set.mem_diff, cube, Set.mem_setOf_eq]
    tauto,
    measureReal_sdiff (cube_mono (by norm_num)) measurableSet_cube volume_cube_ne_top,
    volume_cube zero_le_one, volume_cube (by norm_num)]
  norm_num

theorem proportion_near_half_le (p : 0 < ε) :
    ∀ᶠ x in fine, ∀ z, |({a ∈ box x z | ‖arch (site x z a)‖ ≤ 2⁻¹}.card : ℝ) / (box x z).card - 1 / 2| < ε := by
  refine eventually_fine.2 ⟨min (1 / 2) (ε / 2), by positivity, fun x hx z => ?_⟩
  rw [le_min_iff] at hx
  have hbox := ncard_sites_cube_bounds zero_le_one x z
  have hhalf := ncard_sites_cube_bounds (r := 2⁻¹) (by norm_num) x z
  have heq : {a ∈ box x z | ‖arch (site x z a)‖ ≤ 2⁻¹}.card = (site x z ⁻¹' cube 2⁻¹).ncard := by
    rw [← ncard_sites (P := fun s => ‖arch s‖ ≤ 2⁻¹)]
    congr 1; ext s; simp only [cube, Set.mem_setOf_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.2⟩, fun h => ⟨⟨h.1.trans (by norm_num), h.2⟩, h.1⟩⟩
  rw [card_box] at *
  rw [heq]
  have hpos := inorm_pos x
  have hden : 0 < inorm x * ((site x z ⁻¹' cube 1).ncard : ℝ) := by linarith
  have hnc_pos : (0 : ℝ) < (site x z ⁻¹' cube 1).ncard := pos_of_mul_pos_right hden hpos.le
  rw [show ((site x z ⁻¹' cube 2⁻¹).ncard : ℝ) / ((site x z ⁻¹' cube 1).ncard : ℝ) =
      (inorm x * (site x z ⁻¹' cube 2⁻¹).ncard) / (inorm x * (site x z ⁻¹' cube 1).ncard) by
        rw [mul_div_mul_left _ _ hpos.ne'],
    div_sub' hden.ne', abs_div, abs_of_pos hden, div_lt_iff₀ hden, abs_lt]
  constructor <;> nlinarith

theorem proportion_near_half_gt (p : 0 < ε) :
    ∀ᶠ x in fine, ∀ z, |({a ∈ box x z | ¬‖arch (site x z a)‖ ≤ 2⁻¹}.card : ℝ) / (box x z).card - 1 / 2| < ε := by
  refine (proportion_near_half_le p).mono fun x hx z => ?_
  have hsum_nat : {a ∈ box x z | ‖arch (site x z a)‖ ≤ 2⁻¹}.card +
      {a ∈ box x z | ¬‖arch (site x z a)‖ ≤ 2⁻¹}.card = (box x z).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h hn => hn h)]
    congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsum : ({a ∈ box x z | ‖arch (site x z a)‖ ≤ 2⁻¹}.card : ℝ) +
      ({a ∈ box x z | ¬‖arch (site x z a)‖ ≤ 2⁻¹}.card : ℝ) = (box x z).card := by
    exact_mod_cast hsum_nat
  by_cases h0 : (box x z).card = 0
  · have := hx z; simp [h0] at this ⊢; exact this
  · have hpos : ((box x z).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    set c₁ : ℝ := ({a ∈ box x z | ‖arch (site x z a)‖ ≤ 2⁻¹}.card : ℝ)
    set c₂ : ℝ := ({a ∈ box x z | ¬‖arch (site x z a)‖ ≤ 2⁻¹}.card : ℝ)
    have h1 : c₂ / (box x z).card - 1 / 2 = -(c₁ / (box x z).card - 1 / 2) := by
      field_simp [hpos]; linarith
    rw [h1, abs_neg]; exact hx z

end GaussianFoundations.Ideles
