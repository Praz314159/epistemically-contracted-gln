import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import GaussianModel.Foundations.Defs.Flow

noncomputable section
namespace GaussianFoundations.Ideles
open Filter Topology Function Set MeasureTheory
open scoped Classical RestrictedProduct

abbrev Place := { p : ℕ // Nat.Prime p }

instance (priority := low) instFactPrimePlace (p : Place) : Fact p.1.Prime := ⟨p.2⟩

abbrev pnorm (p : Place) : ℕ := p.1

theorem one_lt_pnorm (p : Place) : 1 < pnorm p := p.2.one_lt
theorem one_lt_pnorm' (p : Place) : (1 : ℝ) < pnorm p := mod_cast one_lt_pnorm p
theorem pnorm_pos (p : Place) : (0 : ℝ) < pnorm p := one_pos.trans (one_lt_pnorm' p)

abbrev ZHat := ∀ p : Place, ℤ_[p.1]

abbrev ZHatUnit := ∀ p : Place, (ℤ_[p.1])ˣ

instance instCompactSpacePadicIntUnits (p : Place) : CompactSpace (ℤ_[p.1])ˣ :=
  isCompact_univ_iff.1 <| by
    simpa using (@Units.isClosedEmbedding_embedProduct (ℤ_[p.1]) _ _ _).isCompact_preimage
      (isCompact_univ.prod isCompact_univ)

instance instMetrizableSpacePadicIntUnits (p : Place) : TopologicalSpace.MetrizableSpace (ℤ_[p.1])ˣ :=
  (@Units.isClosedEmbedding_embedProduct (ℤ_[p.1]) _ _ _).isEmbedding.metrizableSpace

instance instSecondCountableZHat : SecondCountableTopology ZHat := inferInstance
instance instSecondCountableZHatUnit : SecondCountableTopology ZHatUnit := inferInstance
instance instMetrizableSpaceZHatUnit : TopologicalSpace.MetrizableSpace ZHatUnit := inferInstance

abbrev FinAdele := Πʳ p : Place, [ℚ_[p.1], PadicInt.subring p.1]

theorem isOpen_padicIntSubring (p : Place) : IsOpen (PadicInt.subring p.1 : Set ℚ_[p.1]) := by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p.1]) one_ne_zero
  ext y; simp [Metric.closedBall, PadicInt.mem_subring_iff]

instance instFactIsOpenPadicIntSubring :
    Fact (∀ p : Place, IsOpen (PadicInt.subring p.1 : Set ℚ_[p.1])) :=
  ⟨isOpen_padicIntSubring⟩

abbrev Adele := ℝ × FinAdele

def arch : Adele →+* ℝ := RingHom.fst _ _

def ev (p : Place) : Adele →+* ℚ_[p.1] := (RestrictedProduct.evalRingHom _ p).comp (RingHom.snd _ _)

theorem Adele.ext {z z' : Adele} (a : arch z = arch z') (f : ∀ p, ev p z = ev p z') : z = z' :=
  Prod.ext a (Subtype.ext (funext f))

@[fun_prop] theorem continuous_arch : Continuous arch := continuous_fst
@[fun_prop] theorem continuous_ev (p : Place) : Continuous (ev p) :=
  (RestrictedProduct.continuous_eval p).comp continuous_snd

instance : T2Space Adele :=
  .of_injective_continuous (f := fun z => (arch z, fun p => ev p z))
    (fun _ _ h => Adele.ext (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2)) (by fun_prop)

def ratFin (q : ℚ) : FinAdele :=
  ⟨fun p => (q : ℚ_[p.1]), by
    rw [Filter.Eventually, Filter.mem_cofinite]
    refine (q.den.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset fun p hp => ?_
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, PadicInt.mem_subring_iff] at hp
    exact Nat.mem_primeFactors.2 ⟨p.2, by_contra fun nd => hp (Padic.norm_rat_le_one nd), q.den_nz⟩⟩

def ratHom : ℚ →+* Adele where
  toFun q := ((q : ℝ), ratFin q)
  map_one' := Adele.ext (by simp [arch]) (fun p => by change ((1 : ℚ) : ℚ_[p.1]) = 1; simp)
  map_mul' a b := Adele.ext (by simp [arch]) (fun p => by change (((a * b : ℚ) : ℚ_[p.1])) = (a : ℚ_[p.1]) * (b : ℚ_[p.1]); simp)
  map_zero' := Adele.ext (by simp [arch]) (fun p => by change ((0 : ℚ) : ℚ_[p.1]) = 0; simp)
  map_add' a b := Adele.ext (by simp [arch]) (fun p => by change (((a + b : ℚ) : ℚ_[p.1])) = (a : ℚ_[p.1]) + (b : ℚ_[p.1]); simp)

instance : Algebra ℚ Adele := ratHom.toAlgebra

@[simp] theorem arch_algebraMap (q : ℚ) : arch (algebraMap ℚ Adele q) = (q : ℝ) := rfl
@[simp] theorem ev_algebraMap (p : Place) (q : ℚ) : ev p (algebraMap ℚ Adele q) = (q : ℚ_[p.1]) := rfl

def emb : ℝ × ZHat →+* Adele where
  toFun z := (z.1, RestrictedProduct.structureMap (fun p : Place => ℚ_[p.1])
    (fun p : Place => (PadicInt.subring p.1 : Set ℚ_[p.1])) cofinite z.2)
  map_one' := Adele.ext rfl (fun _ => rfl)
  map_mul' _ _ := Adele.ext rfl (fun _ => rfl)
  map_zero' := Adele.ext rfl (fun _ => rfl)
  map_add' _ _ := Adele.ext rfl (fun _ => rfl)

@[simp] theorem arch_emb (z : ℝ × ZHat) : arch (emb z) = z.1 := rfl
@[simp] theorem ev_emb (p : Place) (z : ℝ × ZHat) : ev p (emb z) = (z.2 p : ℚ_[p.1]) := rfl

theorem isOpenEmbedding_emb : IsOpenEmbedding emb :=
  IsOpenEmbedding.id.prodMap
    (RestrictedProduct.isOpenEmbedding_structureMap isOpen_padicIntSubring)

@[fun_prop] theorem continuous_emb : Continuous emb := isOpenEmbedding_emb.continuous

def withArch (t : ℝ) (z : Adele) : Adele := (t, z.2)
@[simp] theorem arch_withArch (t : ℝ) (z : Adele) : arch (withArch t z) = t := rfl
@[simp] theorem ev_withArch (p : Place) (t : ℝ) (z : Adele) : ev p (withArch t z) = ev p z := rfl

def integral : Subring Adele where
  carrier := {z | ∀ p, ‖ev p z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' hx hy p := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx p) (hy p))
  mul_mem' hx hy p := by rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx p)).trans (hy p)

def multiples (N : ℕ) : AddSubgroup Adele where
  carrier := {z | ∀ p, ‖ev p z‖ ≤ ‖(N : ℚ_[p.1])‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' hx hy p := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx p) (hy p))

def cube (r : ℝ) : Set Adele := {z | ‖arch z‖ ≤ r ∧ z ∈ integral}
def small (N : ℕ) (r : ℝ) : Set Adele := {z | ‖arch z‖ ≤ r ∧ z ∈ multiples N}

theorem mem_integral {z : Adele} : z ∈ integral ↔ ∀ p, ‖ev p z‖ ≤ 1 := Iff.rfl
theorem mem_multiples {z : Adele} {N : ℕ} : z ∈ multiples N ↔ ∀ p, ‖ev p z‖ ≤ ‖(N : ℚ_[p.1])‖ := Iff.rfl
@[simp] theorem mem_multiples_one {z : Adele} : z ∈ multiples 1 ↔ z ∈ integral := by simp [mem_integral, mem_multiples]
@[simp] theorem small_one {r : ℝ} : small 1 r = cube r := by simp [small, cube]

theorem norm_nat_le (p : Place) (N : ℕ) : ‖(N : ℚ_[p.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ N
theorem norm_nat_le_of_dvd (p : Place) {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[p.1])‖ ≤ ‖(N : ℚ_[p.1])‖ := by
  obtain ⟨k, rfl⟩ := h; rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le p k)

theorem multiples_le {N M : ℕ} (h : N ∣ M) : multiples M ≤ multiples N := fun _ m p => (m p).trans (norm_nat_le_of_dvd p h)
theorem integral_of_multiple {z : Adele} {N : ℕ} (h : z ∈ multiples N) : z ∈ integral := fun p => (h p).trans (norm_nat_le p N)
theorem small_mono {N M : ℕ} {r s : ℝ} (h : N ∣ M) (l : r ≤ s) : small M r ⊆ small N s := fun _ m => ⟨m.1.trans l, multiples_le h m.2⟩
theorem small_subset_cube {N : ℕ} {r : ℝ} : small N r ⊆ cube r := fun _ m => ⟨m.1, integral_of_multiple m.2⟩
theorem cube_mono {r s : ℝ} (l : r ≤ s) : cube r ⊆ cube s := fun _ m => ⟨m.1.trans l, m.2⟩

theorem add_mem_small {z z' : Adele} {N : ℕ} {r s : ℝ} (p : z ∈ small N r) (q : z' ∈ small N s) : z + z' ∈ small N (r + s) :=
  ⟨by rw [map_add]; exact norm_add_le_of_le p.1 q.1, add_mem p.2 q.2⟩
@[simp] theorem neg_mem_small {z : Adele} {N : ℕ} {r : ℝ} : -z ∈ small N r ↔ z ∈ small N r := by simp [small]
theorem sub_mem_small {z z' : Adele} {N : ℕ} {r s : ℝ} (p : z ∈ small N r) (q : z' ∈ small N s) : z - z' ∈ small N (r + s) := by
  rw [sub_eq_add_neg]; exact add_mem_small p (neg_mem_small.2 q)
theorem sub_mem_cube {z z' : Adele} {r s : ℝ} (p : z ∈ cube r) (q : z' ∈ cube s) : z - z' ∈ cube (r + s) := by
  rw [← small_one] at *; exact sub_mem_small p q
theorem mul_mem_small {z z' : Adele} {N : ℕ} {r s : ℝ} (p : z ∈ small N r) (q : z' ∈ cube s) : z * z' ∈ small N (r * s) :=
  ⟨by rw [map_mul]; exact norm_mul_le_of_le p.1 q.1, fun v => by simpa using norm_mul_le_of_le (p.2 v) (q.2 v)⟩

theorem range_emb : Set.range emb = (integral : Set Adele) := by
  ext z; constructor
  · rintro ⟨w, rfl⟩ p; exact PadicInt.norm_le_one (w.2 p)
  · intro hz; exact ⟨(arch z, fun p => ⟨ev p z, hz p⟩), Adele.ext rfl (fun _ => rfl)⟩

theorem isOpen_integral : IsOpen (integral : Set Adele) := range_emb ▸ isOpenEmbedding_emb.isOpen_range
theorem isClosed_integral : IsClosed (integral : Set Adele) := (integral).toAddSubgroup.isClosed_of_isOpen isOpen_integral

theorem isOpen_multiples {N : ℕ} (h : N ≠ 0) : IsOpen (multiples N : Set Adele) := by
  convert isOpen_integral.preimage (continuous_const_mul (algebraMap ℚ Adele (N : ℚ)⁻¹))
  ext z; refine forall_congr' fun p => ?_
  rw [map_mul, ev_algebraMap, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv,
    inv_mul_le_one₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 h))]

theorem isClosed_multiples (N : ℕ) : IsClosed (multiples N : Set Adele) := by
  change IsClosed {z | ∀ p, ‖ev p z‖ ≤ ‖(N : ℚ_[p.1])‖}
  rw [ofPred_forall]; exact isClosed_iInter fun p => isClosed_le (by fun_prop) continuous_const

theorem emb_preimage_cube (r : ℝ) : emb ⁻¹' cube r = Set.Icc (-r) r ×ˢ Set.univ := by
  ext ⟨t, w⟩
  simp only [Set.mem_preimage, cube, Set.mem_setOf_eq, arch_emb, Real.norm_eq_abs, abs_le,
    mem_integral, ev_emb, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  exact and_iff_left fun p => PadicInt.norm_le_one (w p)

theorem cube_eq_image (r : ℝ) : cube r = emb '' (Set.Icc (-r) r ×ˢ Set.univ) := by
  rw [← emb_preimage_cube, Set.image_preimage_eq_iff.2]
  rw [range_emb]; exact fun _ h => h.2

theorem isCompact_cube {r : ℝ} : IsCompact (cube r) :=
  cube_eq_image r ▸ (isCompact_Icc.prod isCompact_univ).image continuous_emb

theorem isCompact_small {N : ℕ} {r : ℝ} : IsCompact (small N r) :=
  isCompact_cube.of_isClosed_subset ((isClosed_le continuous_arch.norm continuous_const).inter (isClosed_multiples N)) small_subset_cube

theorem small_mem_nhds {N : ℕ} {r : ℝ} (h : N ≠ 0) (p : 0 < r) : small N r ∈ 𝓝 (0 : Adele) :=
  ((continuous_arch.norm.tendsto' 0 0 (by simp)).eventually_le_const p).and ((isOpen_multiples h).mem_nhds (zero_mem _))

theorem cube_mem_nhds {r : ℝ} (p : 0 < r) : cube r ∈ 𝓝 (0 : Adele) := by simpa using small_mem_nhds one_ne_zero p

theorem exists_small_subset {V : Set Adele} (h : V ∈ 𝓝 0) : ∃ N : ℕ, N ≠ 0 ∧ small N (N : ℝ)⁻¹ ⊆ V := by
  have sub {N M : ℕ+} (h : N ∣ M) : small M (M : ℝ)⁻¹ ⊆ small N (N : ℝ)⁻¹ :=
    small_mono (PNat.dvd_iff.1 h) (inv_anti₀ (mod_cast N.pos) (mod_cast PNat.le_of_dvd h))
  obtain ⟨N, k⟩ := exists_subset_nhds_of_isCompact (V := fun N : ℕ+ => small N (N : ℝ)⁻¹) (U := V)
    (fun N M => ⟨N * M, sub (dvd_mul_right ..), sub (dvd_mul_left ..)⟩) (fun _ => isCompact_small) <|
    mem_nhdsSet_iff_forall.2 fun z m => by
      rw [mem_iInter] at m
      convert h
      refine Adele.ext ?_ fun p => ?_ <;> rw [map_zero] <;> by_contra n
      · obtain ⟨N, p, l⟩ := Real.exists_nat_pos_inv_lt (norm_pos_iff.2 n)
        exact l.not_ge (m ⟨N, p⟩).1
      · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 n) (inv_lt_one_of_one_lt₀ (one_lt_pnorm' p))
        have hlt : ‖((p.1 ^ k : ℕ) : ℚ_[p.1])‖ < ‖ev p z‖ := by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p]; exact hk
        exact hlt.not_ge ((m ⟨p.1 ^ k, pow_pos p.2.pos k⟩).2 p)
  exact ⟨N, N.ne_zero, k⟩

theorem exists_int_of_mem_integral {q : ℚ} (h : algebraMap ℚ Adele q ∈ integral) : ∃ m : ℤ, (m : ℚ) = q := by
  have hd : q.den = 1 := by
    by_contra h1
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1
    haveI : Fact p.Prime := ⟨hp⟩
    have hle : ‖(q : ℚ_[p])‖ ≤ 1 := h ⟨p, hp⟩
    rw [Padic.eq_padicNorm] at hle
    have hle' : padicNorm p q ≤ 1 := by exact_mod_cast hle
    have hq0 : q ≠ 0 := fun e => by subst e; exact h1 rfl
    rw [padicNorm.eq_zpow_of_nonzero hq0] at hle'
    have hnd : ¬(p ∣ q.num.natAbs) := fun d => hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd d hdvd)
    have hv : padicValRat p q < 0 := by
      rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero, zero_sub,
        ← Nat.factorization_def q.den hp]
      exact neg_lt_zero.2 (Nat.cast_pos.2 (Nat.Prime.factorization_pos_of_dvd hp q.den_nz hdvd))
    have : (1 : ℚ) < (p : ℚ) ^ (-padicValRat p q) := one_lt_zpow₀ (mod_cast hp.one_lt) (neg_pos.2 hv)
    linarith
  exact ⟨q.num, by conv_rhs => rw [← q.num_div_den]; simp [hd]⟩

theorem eq_zero_of_mem_cube {r : ℝ} {a : ℚ} (h : algebraMap ℚ Adele a ∈ cube r) (l : r < 1) : a = 0 := by
  obtain ⟨m, rfl⟩ := exists_int_of_mem_integral h.2
  have hm : |(m : ℝ)| < 1 := (h.1 : ‖(m : ℝ)‖ ≤ r).trans_lt l
  have hm' : |m| < 1 := by exact_mod_cast hm
  have : m = 0 := Int.abs_lt_one_iff.1 hm'
  simp [this]

theorem finite_of_isCompact {C : Set Adele} (h : IsCompact C) : (algebraMap ℚ Adele ⁻¹' C).Finite := by
  refine h.induction_on (p := fun C => (algebraMap ℚ Adele ⁻¹' C).Finite) finite_empty
    (fun _ _ s f => f.subset (preimage_mono s)) (fun _ _ => Finite.union) fun z _ =>
      ⟨(· - z) ⁻¹' cube (1 / 3), mem_nhdsWithin_of_mem_nhds
        ((continuous_sub_right z).tendsto' z 0 (sub_self z) (cube_mem_nhds (by norm_num))),
        Subsingleton.finite fun a p b q =>
          sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 3 + 1 / 3) (by simpa using sub_mem_cube p q) (by norm_num))⟩

abbrev Idele := Adeleˣ

def diag : ℚˣ →* Idele := Units.map ratHom.toMonoidHom

@[simp] theorem diag_val (a : ℚˣ) : (diag a).1 = algebraMap ℚ Adele a := rfl
@[simp] theorem ev_inv (p : Place) (x : Idele) : ev p x⁻¹.1 = (ev p x.1)⁻¹ := map_units_inv (ev p) x
@[simp] theorem ev_zpow (p : Place) (x : Idele) (n : ℤ) : ev p (x ^ n).1 = ev p x.1 ^ n := by
  change ((Units.map (ev p).toMonoidHom (x ^ n)) : ℚ_[p.1]) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

theorem norm_ev_pos (p : Place) (x : Idele) : 0 < ‖ev p x.1‖ :=
  norm_pos_iff.2 (Units.map (ev p).toMonoidHom x).ne_zero

theorem eventually_unit (x : Idele) : ∀ᶠ p : Place in cofinite, ‖ev p x.1‖ = 1 := by
  filter_upwards [x.1.2.2, x.2.2.2] with p h1 h2
  have h1 : ‖ev p x.1‖ ≤ 1 := h1
  have h2 : ‖ev p x⁻¹.1‖ ≤ 1 := h2
  rw [ev_inv, norm_inv, inv_le_one₀ (norm_ev_pos p x)] at h2
  exact le_antisymm h1 h2

def ord (p : Place) (x : Idele) : ℤ := (ev p x.1).valuation

theorem norm_ev (p : Place) (x : Idele) : ‖ev p x.1‖ = (pnorm p : ℝ) ^ (-ord p x) :=
  Padic.norm_eq_zpow_neg_valuation (Units.map (ev p).toMonoidHom x).ne_zero

theorem ord_eq_zero_iff (p : Place) (x : Idele) : ord p x = 0 ↔ ‖ev p x.1‖ = 1 := by
  rw [norm_ev, zpow_eq_one_iff_right₀ (pnorm_pos p).le (one_lt_pnorm' p).ne', neg_eq_zero]

theorem ord_mul (p : Place) (x y : Idele) : ord p (x * y) = ord p x + ord p y := by
  have h := norm_ev p (x * y)
  rw [Units.val_mul, map_mul, norm_mul, norm_ev, norm_ev, ← zpow_add₀ (pnorm_pos p).ne'] at h
  have := (zpow_right_strictMono₀ (one_lt_pnorm' p)).injective h
  omega

theorem ord_inv (p : Place) (x : Idele) : ord p x⁻¹ = -ord p x := by
  have h := ord_mul p x x⁻¹
  rw [mul_inv_cancel] at h
  have h1 : ord p 1 = 0 := by simp [ord]
  omega

theorem ord_diag (p : Place) (a : ℚˣ) : ord p (diag a) = padicValRat p.1 a := by
  simp [ord]

def inorm : Idele →* ℝ where
  toFun x := |arch x.1| * ∏ᶠ p, ‖ev p x.1‖
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, abs_mul, norm_mul]
    rw [finprod_mul_distrib (eventually_unit x) (eventually_unit y)]; ring

theorem inorm_pos (x : Idele) : 0 < inorm x := by
  have ha : 0 < |arch x.1| := abs_pos.2 (Units.map arch.toMonoidHom x).ne_zero
  have hf : 0 < ∏ᶠ p, ‖ev p x.1‖ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := (eventually_cofinite.1 (eventually_unit x)).toFinset) (by simp)]
    exact Finset.prod_pos fun p _ => norm_ev_pos p x
  exact mul_pos ha hf

@[simp] theorem inorm_diag (a : ℚˣ) : inorm (diag a) = 1 := by
  have hq : (a : ℚ) ≠ 0 := a.ne_zero
  have hnum : (a : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq)
  have hden : (a : ℚ).den ≠ 0 := (a : ℚ).den_nz
  let S : Finset Place := ((a : ℚ).num.natAbs.primeFactors ∪ (a : ℚ).den.primeFactors).attach.image
    fun ⟨q, hq⟩ => ⟨q, by rcases Finset.mem_union.1 hq with h | h <;> exact (Nat.mem_primeFactors.1 h).1⟩
  have hS (p : Place) (hp : p ∉ S) : ‖ev p (diag a).1‖ = 1 := by
    have hnn : ¬(p.1 ∣ (a : ℚ).num.natAbs) := fun hd => hp <| Finset.mem_image.2
      ⟨⟨p.1, Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨p.2, hd, hnum⟩)⟩, Finset.mem_attach _ _, rfl⟩
    have hdn : ¬(p.1 ∣ (a : ℚ).den) := fun hd => hp <| Finset.mem_image.2
      ⟨⟨p.1, Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨p.2, hd, hden⟩)⟩, Finset.mem_attach _ _, rfl⟩
    rw [diag_val, ev_algebraMap, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq,
      padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnn, padicValNat.eq_zero_of_not_dvd hdn]
    simp
  have hval (p : Place) : ‖ev p (diag a).1‖ =
      ((p.1 ^ (a : ℚ).den.factorization p.1 : ℕ) : ℝ) / ((p.1 ^ (a : ℚ).num.natAbs.factorization p.1 : ℕ) : ℝ) := by
    rw [diag_val, ev_algebraMap, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq,
      padicValRat, padicValInt, ← Nat.factorization_def _ p.2, ← Nat.factorization_def _ p.2,
      neg_sub, Rat.cast_zpow, Rat.cast_natCast, zpow_sub₀ (pnorm_pos p).ne', zpow_natCast, zpow_natCast,
      Nat.cast_pow, Nat.cast_pow]
  have hprod (m : ℕ) (hm : m ≠ 0) (hsub : m.primeFactors ⊆ S.image Subtype.val) :
      ∏ p ∈ S, p.1 ^ m.factorization p.1 = m := by
    have h1 : ∏ q ∈ S.image Subtype.val, q ^ m.factorization q = ∏ p ∈ S, p.1 ^ m.factorization p.1 :=
      Finset.prod_image (fun _ _ _ _ e => Subtype.ext e)
    rw [← h1, ← Finset.prod_subset hsub (fun q hqS hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hqS
      rw [Nat.mem_primeFactors_of_ne_zero hm] at hq
      have hnd : ¬(p.1 ∣ m) := fun hd => hq ⟨p.2, hd⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero])]
    exact Nat.factorization_prod_pow_eq_self hm
  have hsub_num : (a : ℚ).num.natAbs.primeFactors ⊆ S.image Subtype.val := fun q hq =>
    Finset.mem_image.2 ⟨⟨q, (Nat.mem_primeFactors.1 hq).1⟩, Finset.mem_image.2
      ⟨⟨q, Finset.mem_union_left _ hq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hsub_den : (a : ℚ).den.primeFactors ⊆ S.image Subtype.val := fun q hq =>
    Finset.mem_image.2 ⟨⟨q, (Nat.mem_primeFactors.1 hq).1⟩, Finset.mem_image.2
      ⟨⟨q, Finset.mem_union_right _ hq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  rw [inorm, MonoidHom.coe_mk, OneHom.coe_mk, finprod_eq_prod_of_mulSupport_subset _ (s := S)
    (fun p hp => by_contra fun n => hp (hS p n)), Finset.prod_congr rfl fun p _ => hval p,
    Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hprod _ hden hsub_den, hprod _ hnum hsub_num,
    diag_val, arch_algebraMap, show |((a : ℚ) : ℝ)| = ((a : ℚ).num.natAbs : ℝ) / ((a : ℚ).den : ℝ) by
      rw [Rat.cast_def, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.abs_cast]]
  field_simp

def ratPart (x : Idele) : ℚˣ :=
  (if 0 < arch x.1 then 1 else -1) *
    ∏ᶠ p : Place, (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.2 p.2.ne_zero)) ^ ord p x

theorem ord_ratPart (p : Place) (x : Idele) : ord p (diag (ratPart x)) = ord p x := by
  have hfin : (Function.mulSupport fun q : Place => (Units.mk0 (q.1 : ℚ) (Nat.cast_ne_zero.2 q.2.ne_zero)) ^ ord q x).Finite :=
    (eventually_cofinite.1 (eventually_unit x)).subset fun q hq => by
      simp only [Function.mem_mulSupport, Set.mem_setOf_eq] at hq ⊢
      exact mt (ord_eq_zero_iff q x).2 fun e => hq (by simp [e])
  let S := hfin.toFinset
  have hr : ratPart x = (if 0 < arch x.1 then 1 else -1) *
      ∏ q ∈ S, (Units.mk0 (q.1 : ℚ) (Nat.cast_ne_zero.2 q.2.ne_zero)) ^ ord q x := by
    rw [ratPart, finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun q hq => hfin.mem_toFinset.2 hq)]
  have hsign : ord p (diag (if 0 < arch x.1 then 1 else -1)) = 0 := by
    rw [ord_eq_zero_iff]; split_ifs <;> simp
  rw [hr, map_mul, ord_mul, hsign, zero_add, map_prod]
  have hord_prod : ∀ T : Finset Place, ord p (∏ q ∈ T, diag ((Units.mk0 (q.1 : ℚ) (Nat.cast_ne_zero.2 q.2.ne_zero)) ^ ord q x)) =
      ∑ q ∈ T, if q = p then ord q x else 0 := by
    intro T; induction T using Finset.cons_induction with
    | empty => simp [ord]
    | cons q T hq ih =>
      rw [Finset.prod_cons, ord_mul, ih, Finset.sum_cons, add_left_inj, map_zpow]
      have : ‖ev p (diag (Units.mk0 (q.1 : ℚ) (Nat.cast_ne_zero.2 q.2.ne_zero)) ^ ord q x).1‖ =
          (pnorm p : ℝ) ^ (-(if q = p then ord q x else 0)) := by
        rw [ev_zpow, norm_zpow, diag_val, ev_algebraMap, Units.val_mk0, Rat.cast_natCast]
        split_ifs with e
        · subst e; rw [Padic.norm_p, inv_zpow', zpow_neg]
        · have hc : p.1.Coprime q.1 := (Nat.coprime_primes p.2 q.2).2 (fun h => e (Subtype.ext h.symm))
          rw [Padic.norm_natCast_eq_one_iff.2 hc, one_zpow, neg_zero, zpow_zero]
      rw [norm_ev] at this
      exact neg_injective ((zpow_right_strictMono₀ (one_lt_pnorm' p)).injective this)
  rw [hord_prod, Finset.sum_ite_eq']
  split_ifs with hp
  · rfl
  · have h0 : ord p x = 0 := by
      by_contra h
      apply hp
      rw [hfin.mem_toFinset, Function.mem_mulSupport]
      intro e
      have h1 := congrArg (fun u : ℚˣ => padicValRat p.1 u) e
      simp [padicValRat.zpow, padicValRat.self] at h1
      exact h h1
    exact h0.symm

theorem ratPart_arch_pos (x : Idele) : 0 < arch (diag (ratPart x)⁻¹ * x).1 := by
  have hprod_pos : 0 < ((∏ᶠ p : Place, (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.2 p.2.ne_zero)) ^ ord p x : ℚˣ) : ℚ) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := (eventually_cofinite.1 (eventually_unit x)).toFinset)
      (fun q hq => (eventually_cofinite.1 (eventually_unit x)).mem_toFinset.2 fun e => by
        simp [Function.mem_mulSupport, (ord_eq_zero_iff q x).2 e] at hq)]
    rw [← Units.coeHom_apply, map_prod]
    exact Finset.prod_pos fun p _ => by
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact zpow_pos (Nat.cast_pos.2 p.2.pos) _
  have hne : arch x.1 ≠ 0 := (Units.map arch.toMonoidHom x).ne_zero
  rw [Units.val_mul, map_mul, diag_val, Units.val_inv_eq_inv_val, arch_algebraMap, Rat.cast_inv, ratPart]
  rw [Units.val_mul, Rat.cast_mul, mul_inv, mul_assoc]
  have h1 : 0 < (((∏ᶠ p : Place, (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.2 p.2.ne_zero)) ^ ord p x : ℚˣ) : ℚ) : ℝ)⁻¹ :=
    inv_pos.2 (Rat.cast_pos.2 hprod_pos)
  split_ifs with hp
  · simp; exact mul_pos h1 hp
  · have hn : arch x.1 < 0 := lt_of_le_of_ne (not_lt.1 hp) hne
    simp only [Units.val_neg, Units.val_one, Rat.cast_neg, Rat.cast_one, inv_neg, inv_one, neg_mul, one_mul]
    nlinarith

theorem norm_ev_unitPart (p : Place) (x : Idele) : ‖ev p (diag (ratPart x)⁻¹ * x).1‖ = 1 := by
  rw [← ord_eq_zero_iff, ord_mul, map_inv, ord_inv, ord_ratPart, neg_add_cancel]

abbrev Class := Multiplicative ℝ × ZHatUnit

instance : CommGroup Class := inferInstance

def flow : Flow := Flow.prod ZHatUnit

def toFlow : Class ≃ₜ* flow := .refl _

instance : IsMulCommutative flow := inferInstanceAs (IsMulCommutative (Flow.prod ZHatUnit))

def pos (c : Class) : ℝ := c.1.toAdd
def real (t : ℝ) : Class := (.ofAdd t, 1)

@[simp] theorem pos_mul (c c' : Class) : pos (c * c') = pos c + pos c' := rfl
@[simp] theorem pos_one : pos 1 = 0 := rfl
@[simp] theorem pos_inv (c : Class) : pos c⁻¹ = -pos c := rfl
@[simp] theorem pos_div (c c' : Class) : pos (c / c') = pos c - pos c' := sub_eq_add_neg ..
@[simp] theorem pos_pow (c : Class) (n : ℕ) : pos (c ^ n) = n * pos c := by simp [pos]
@[simp] theorem pos_zpow (c : Class) (n : ℤ) : pos (c ^ n) = n * pos c := by simp [pos]
@[fun_prop] theorem continuous_pos : Continuous pos := continuous_toAdd.comp continuous_fst

theorem real_add (s t : ℝ) : real (s + t) = real s * real t := Prod.ext rfl (by simp [real])
@[simp] theorem real_zero : real 0 = 1 := rfl
theorem real_neg (t : ℝ) : real (-t) = (real t)⁻¹ := Prod.ext rfl (by simp [real])
@[simp] theorem pos_real (t : ℝ) : pos (real t) = t := rfl
@[fun_prop] theorem continuous_real : Continuous real := continuous_ofAdd.prodMk continuous_const

@[simp] theorem pos_toFlow (c : Class) : flow.pos (toFlow c) = pos c := rfl
@[simp] theorem pos_toFlow_symm (z : flow) : pos (toFlow.symm z) = flow.pos z := rfl
@[simp] theorem toFlow_real (t : ℝ) : toFlow (real t) = flow.real t := rfl
@[simp] theorem toFlow_symm_real (t : ℝ) : toFlow.symm (flow.real t) = real t := rfl

def ofClassHom : Class →* Idele where
  toFun c :=
    { val := emb (Real.exp (-pos c), fun p => (c.2 p : ℤ_[p.1]))
      inv := emb (Real.exp (pos c), fun p => ((c.2 p)⁻¹ : (ℤ_[p.1])ˣ).1)
      val_inv := by
        rw [← map_mul]; refine Adele.ext ?_ (fun p => ?_)
        · simp [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]
        · change ((c.2 p : ℤ_[p.1]) * (((c.2 p)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) = 1
          rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
      inv_val := by
        rw [← map_mul]; refine Adele.ext ?_ (fun p => ?_)
        · simp [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
        · change ((((c.2 p)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) * (c.2 p : ℤ_[p.1]) : ℚ_[p.1]) = 1
          rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one] }
  map_one' := Units.ext (Adele.ext (by simp [arch_emb]) (fun _ => by simp [ev_emb]))
  map_mul' a b := Units.ext (Adele.ext (by
    show arch (emb _) = arch (emb _ * emb _)
    rw [map_mul, arch_emb, arch_emb, arch_emb, pos_mul, neg_add, Real.exp_add])
    (fun p => by
      show ev p (emb _) = ev p (emb _ * emb _)
      rw [map_mul, ev_emb, ev_emb, ev_emb]; simp))

def ofClass : Class →ₜ* Idele where
  toMonoidHom := ofClassHom
  continuous_toFun := Units.continuous_iff.2
    ⟨continuous_emb.comp ((continuous_pos.neg.rexp).prodMk (continuous_pi fun p => Units.continuous_val.comp (continuous_apply p |>.comp continuous_snd))),
     continuous_emb.comp ((continuous_pos.rexp).prodMk (continuous_pi fun p => Units.continuous_val.comp (continuous_inv.comp (continuous_apply p |>.comp continuous_snd))))⟩

@[simp] theorem arch_ofClass (c : Class) : arch (ofClass c).1 = Real.exp (-pos c) := rfl
@[simp] theorem ev_ofClass (p : Place) (c : Class) : ev p (ofClass c).1 = ((c.2 p : ℤ_[p.1]) : ℚ_[p.1]) := rfl
@[simp] theorem inorm_ofClass (c : Class) : inorm (ofClass c) = Real.exp (-pos c) := by
  have hf (p : Place) : ‖ev p (ofClass c).1‖ = 1 := by
    rw [ev_ofClass]; exact PadicInt.norm_units (c.2 p)
  simp [inorm, hf, abs_of_pos (Real.exp_pos _)]

private def unitPart (x : Idele) : ZHatUnit := fun p =>
  ⟨⟨ev p (diag (ratPart x)⁻¹ * x).1, (norm_ev_unitPart p x).le⟩,
   ⟨ev p (diag (ratPart x)⁻¹ * x)⁻¹.1, by rw [ev_inv, norm_inv, norm_ev_unitPart, inv_one]⟩,
   Subtype.ext (by change ev p _ * ev p _ = 1; rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]),
   Subtype.ext (by change ev p _ * ev p _ = 1; rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])⟩

theorem eq_diag_mul_ofClass (x : Idele) :
    x = diag (ratPart x) * ofClass (.ofAdd (-Real.log (inorm x)), unitPart x) := by
  apply Units.ext; apply Adele.ext
  · have hpos := ratPart_arch_pos x
    have hnorm : arch (diag (ratPart x)⁻¹ * x).1 = inorm x := by
      have hi : inorm (diag (ratPart x)⁻¹ * x) = inorm x := by simp
      have hfin : ∏ᶠ p : Place, ‖ev p (diag (ratPart x)⁻¹ * x).1‖ = 1 :=
        finprod_eq_one_of_forall_eq_one fun p => norm_ev_unitPart p x
      have hdef : inorm (diag (ratPart x)⁻¹ * x) = |arch (diag (ratPart x)⁻¹ * x).1| * 1 := by
        rw [← hfin]; rfl
      rw [← hi, hdef, mul_one, abs_of_pos hpos]
    rw [Units.val_mul, map_mul, arch_ofClass, show pos (.ofAdd (-Real.log (inorm x)), unitPart x) = -Real.log (inorm x) from rfl,
      neg_neg, Real.exp_log (inorm_pos x), ← hnorm, ← map_mul, ← Units.val_mul, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]
  · intro p
    rw [Units.val_mul, map_mul, ev_ofClass]
    change ev p x.1 = ev p (diag (ratPart x)).1 * ev p (diag (ratPart x)⁻¹ * x).1
    rw [← map_mul, ← Units.val_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem diag_mul_ofClass_inj {a b : ℚˣ} {c d : Class} (h : diag a * ofClass c = diag b * ofClass d) :
    a = b ∧ c = d := by
  have h1 : diag (a⁻¹ * b) = ofClass (c * d⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc (diag a)⁻¹ * diag b = (diag a)⁻¹ * (diag a * ofClass c * (ofClass d)⁻¹) := by
          rw [h, mul_inv_cancel_right]
      _ = ofClass c * (ofClass d)⁻¹ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hf (p : Place) : ‖ev p (diag (a⁻¹ * b)).1‖ = 1 := by
    rw [h1, ev_ofClass]; exact PadicInt.norm_units _
  have hab : a⁻¹ * b = 1 := by
    obtain ⟨m, hm⟩ := exists_int_of_mem_integral (q := (a⁻¹ * b : ℚˣ)) fun p => (hf p).le
    have harch : 0 < arch (diag (a⁻¹ * b)).1 := by rw [h1, arch_ofClass]; exact Real.exp_pos _
    have hin : inorm (diag (a⁻¹ * b)) = 1 := inorm_diag _
    rw [inorm, MonoidHom.coe_mk, OneHom.coe_mk, finprod_eq_one_of_forall_eq_one hf, mul_one,
      abs_of_pos harch, diag_val, arch_algebraMap, ← hm] at hin
    have hm1 : m = 1 := by exact_mod_cast hin
    exact Units.ext (by rw [← hm, hm1]; simp)
  obtain rfl : a = b := by rwa [inv_mul_eq_one] at hab
  have hcd : ofClass c = ofClass d := mul_left_cancel h
  refine ⟨rfl, Prod.ext ?_ (funext fun p => Units.ext (Subtype.ext ?_))⟩
  · have := congrArg (fun x : Idele => arch x.1) hcd
    simpa [arch_ofClass, Real.exp_eq_exp, pos] using this
  · simpa [ev_ofClass] using congrArg (fun x : Idele => ev p x.1) hcd

def toClass : Idele →* Class where
  toFun x := (.ofAdd (-Real.log (inorm x)), unitPart x)
  map_one' := by
    have h := diag_mul_ofClass_inj (a := 1) (b := ratPart 1) (c := 1) (d := (.ofAdd (-Real.log (inorm 1)), unitPart 1))
      (by rw [map_one, map_one, one_mul, ← eq_diag_mul_ofClass 1])
    exact h.2.symm
  map_mul' x y := by
    have hxy := eq_diag_mul_ofClass (x * y)
    have hmul : x * y = diag (ratPart x * ratPart y) *
        ofClass ((.ofAdd (-Real.log (inorm x)), unitPart x) * (.ofAdd (-Real.log (inorm y)), unitPart y)) := by
      conv_lhs => rw [eq_diag_mul_ofClass x, eq_diag_mul_ofClass y]
      rw [map_mul, map_mul]; ac_rfl
    exact (diag_mul_ofClass_inj (hxy.symm.trans hmul)).2

instance : Coe Idele Class := ⟨toClass⟩

theorem toClass_apply (x : Idele) : (x : Class) = toClass x := rfl
@[simp] theorem toClass_ofClass (c : Class) : toClass (ofClass c) = c := by
  have h := diag_mul_ofClass_inj (a := 1) (b := ratPart (ofClass c)) (c := c) (d := toClass (ofClass c))
    (by rw [map_one, one_mul]; exact eq_diag_mul_ofClass (ofClass c))
  exact h.2.symm
@[simp] theorem toClass_diag (a : ℚˣ) : toClass (diag a) = 1 := by
  have h := diag_mul_ofClass_inj (a := a) (b := ratPart (diag a)) (c := 1) (d := toClass (diag a))
    (by rw [map_one, mul_one]; exact eq_diag_mul_ofClass (diag a))
  exact h.2.symm
theorem toClass_eq_one_iff (x : Idele) : toClass x = 1 ↔ ∃ a : ℚˣ, diag a = x :=
  ⟨fun h => ⟨ratPart x, by
    have hx := eq_diag_mul_ofClass x
    change x = diag (ratPart x) * ofClass (toClass x) at hx
    rw [h, map_one, mul_one] at hx; exact hx.symm⟩,
   fun ⟨a, h⟩ => h ▸ toClass_diag a⟩
theorem toClass_eq_iff (x y : Idele) : toClass x = toClass y ↔ ∃ a : ℚˣ, y = x * diag a := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, toClass_eq_one_iff]
  exact exists_congr fun a => ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
theorem toClass_surjective : Surjective toClass := fun c => ⟨ofClass c, toClass_ofClass c⟩
theorem pos_toClass (x : Idele) : pos (toClass x) = -Real.log (inorm x) := rfl
theorem inorm_eq_exp (x : Idele) : inorm x = Real.exp (-pos (x : Class)) := by
  rw [toClass_apply, pos_toClass, neg_neg, Real.exp_log (inorm_pos x)]

@[fun_prop] theorem continuous_toClass : Continuous toClass := by
  refine continuous_of_continuousAt_one toClass ?_
  have h1 : ∀ᶠ x : Idele in 𝓝 1, 0 < arch x.1 ∧ ∀ p, ‖ev p x.1‖ = 1 := by
    have ha : ∀ᶠ x : Idele in 𝓝 1, 0 < arch x.1 :=
      (continuous_arch.comp Units.continuous_val).tendsto' 1 1 (by simp) (Ioi_mem_nhds zero_lt_one)
    have hf : ∀ᶠ x : Idele in 𝓝 1, x.1 ∈ integral :=
      (Units.continuous_val.tendsto' 1 1 rfl (isOpen_integral.mem_nhds (one_mem _)))
    have hfi : ∀ᶠ x : Idele in 𝓝 1, x⁻¹.1 ∈ integral := (continuous_inv.tendsto' 1 1 inv_one).eventually hf
    filter_upwards [ha, hf, hfi] with x h1 h2 h3
    refine ⟨h1, fun p => le_antisymm (h2 p) ?_⟩
    have := h3 p; rw [ev_inv, norm_inv, inv_le_one₀ (norm_ev_pos p x)] at this; exact this
  have hrat : ∀ᶠ x : Idele in 𝓝 1, ratPart x = 1 := h1.mono fun x ⟨ha, hf⟩ => by
    have h0 (p) : ord p x = 0 := (ord_eq_zero_iff p x).2 (hf p)
    simp [ratPart, ha, h0]
  refine ContinuousAt.prodMk ?_ (continuousAt_pi.2 fun p => ?_)
  · refine ContinuousAt.congr
      (continuous_ofAdd.continuousAt.comp (continuous_neg.continuousAt.comp
        ((Real.continuousAt_log one_ne_zero).comp (f := fun x : Idele => arch x.1)
          (continuous_arch.comp Units.continuous_val).continuousAt))) ?_
    filter_upwards [h1] with x ⟨ha, hf⟩
    show Multiplicative.ofAdd (-Real.log (arch x.1)) = Multiplicative.ofAdd (-Real.log (inorm x))
    rw [inorm, MonoidHom.coe_mk, OneHom.coe_mk, finprod_eq_one_of_forall_eq_one hf, mul_one, abs_of_pos ha]
  · rw [Units.isInducing_embedProduct.continuousAt_iff]
    refine ContinuousAt.prodMk ?_ ?_
    · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 <|
        ((continuous_ev p).comp Units.continuous_val).continuousAt.congr <|
        hrat.mono fun x hr => by
          change ev p x.1 = ev p (diag (ratPart x)⁻¹ * x).1
          rw [hr, inv_one, map_one, one_mul]
    · exact MulOpposite.continuous_op.continuousAt.comp <|
        Topology.IsInducing.subtypeVal.continuousAt_iff.2 <|
        ((continuous_ev p).comp (Units.continuous_val.comp continuous_inv)).continuousAt.congr <|
        hrat.mono fun x hr => by
          change ev p x⁻¹.1 = ev p (diag (ratPart x)⁻¹ * x)⁻¹.1
          rw [hr, inv_one, map_one, one_mul]

def realIdele (t : ℝ) : Idele := ofClass (real t)
@[simp] theorem arch_realIdele (t : ℝ) : arch (realIdele t).1 = Real.exp (-t) := rfl
@[simp] theorem ev_realIdele (p : Place) (t : ℝ) : ev p (realIdele t).1 = 1 := rfl
@[simp] theorem inorm_realIdele (t : ℝ) : inorm (realIdele t) = Real.exp (-t) := inorm_ofClass (real t)
@[simp] theorem toClass_realIdele (t : ℝ) : toClass (realIdele t) = real t := toClass_ofClass (real t)
theorem realIdele_add (s t : ℝ) : realIdele (s + t) = realIdele s * realIdele t := by simp [realIdele, real_add]
@[simp] theorem realIdele_zero : realIdele 0 = 1 := by simp [realIdele]
theorem realIdele_neg (t : ℝ) : realIdele (-t) = (realIdele t)⁻¹ := by simp [realIdele, real_neg]
@[fun_prop] theorem continuous_realIdele : Continuous realIdele := ofClass.continuous.comp continuous_real

def primeIdele (p : Place) : Idele :=
  { val := (1, ⟨fun q => if q = p then (p.1 : ℚ_[q.1]) else 1, by
      rw [Filter.Eventually, Filter.mem_cofinite]
      exact (Set.finite_singleton p).subset fun q hq => by
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        exact hq (by simp [PadicInt.mem_subring_iff, hne])⟩)
    inv := (1, ⟨fun q => if q = p then (p.1 : ℚ_[q.1])⁻¹ else 1, by
      rw [Filter.Eventually, Filter.mem_cofinite]
      exact (Set.finite_singleton p).subset fun q hq => by
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        exact hq (by simp [PadicInt.mem_subring_iff, hne])⟩)
    val_inv := Adele.ext (by simp [arch]) fun q => by
      change (if q = p then (p.1 : ℚ_[q.1]) else 1) * (if q = p then (p.1 : ℚ_[q.1])⁻¹ else 1) = 1
      split_ifs with h
      · subst h; exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 q.2.ne_zero)
      · simp
    inv_val := Adele.ext (by simp [arch]) fun q => by
      change (if q = p then (p.1 : ℚ_[q.1])⁻¹ else 1) * (if q = p then (p.1 : ℚ_[q.1]) else 1) = 1
      split_ifs with h
      · subst h; exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.2.ne_zero)
      · simp }

@[simp] theorem arch_primeIdele (p : Place) : arch (primeIdele p).1 = 1 := rfl
@[simp] theorem ev_primeIdele_self (p : Place) : ev p (primeIdele p).1 = (p.1 : ℚ_[p.1]) := by
  change (if p = p then (p.1 : ℚ_[p.1]) else 1) = _; simp
theorem ev_primeIdele_ne {p q : Place} (h : q ≠ p) : ev q (primeIdele p).1 = 1 := by
  change (if q = p then (p.1 : ℚ_[q.1]) else 1) = 1; simp [h]
@[simp] theorem norm_ev_primeIdele (p : Place) : ‖ev p (primeIdele p).1‖ = (pnorm p : ℝ)⁻¹ := by
  rw [ev_primeIdele_self, Padic.norm_p]
@[simp] theorem inorm_primeIdele (p : Place) : inorm (primeIdele p) = (pnorm p : ℝ)⁻¹ := by
  rw [inorm, MonoidHom.coe_mk, OneHom.coe_mk, arch_primeIdele, abs_one, one_mul,
    finprod_eq_single _ p fun q hq => by simp [ev_primeIdele_ne hq], norm_ev_primeIdele]
@[simp] theorem ord_primeIdele_self (p : Place) : ord p (primeIdele p) = 1 := by
  rw [ord, ev_primeIdele_self, Padic.valuation_natCast, padicValNat.self p.2.one_lt]; rfl
theorem ord_primeIdele_ne {p q : Place} (h : q ≠ p) : ord q (primeIdele p) = 0 := by
  rw [ord, ev_primeIdele_ne h, Padic.valuation_one]

def primeClass (p : Place) : Class := toClass (primeIdele p)
@[simp] theorem pos_primeClass (p : Place) : pos (primeClass p) = Real.log (pnorm p) := by
  simp [primeClass, pos_toClass, inorm_primeIdele]

def level (N : ℕ) : Subgroup Idele where
  carrier := {x | arch x.1 = 1 ∧ ∀ p, ‖ev p x.1‖ = 1 ∧ ‖ev p x.1 - 1‖ ≤ ‖(N : ℚ_[p.1])‖}
  one_mem' := by simp
  mul_mem' {x y} p q := ⟨by simp [p.1, q.1], fun v => ⟨by simp [(p.2 v).1, (q.2 v).1], by
    have := IsUltrametricDist.norm_add_le_max (ev v x.1 * (ev v y.1 - 1)) (ev v x.1 - 1)
    rw [norm_mul, (p.2 v).1, one_mul, mul_sub_one, sub_add_sub_cancel] at this
    exact this.trans (max_le (q.2 v).2 (p.2 v).2)⟩⟩
  inv_mem' {x} p := ⟨by simp [p.1], fun v => ⟨by simp [(p.2 v).1], by
    have hne : ev v x.1 ≠ 0 := (Units.map (ev v).toMonoidHom x).ne_zero
    rw [ev_inv, ← one_mul ‖_‖, ← (p.2 v).1, ← norm_mul, mul_sub_one, mul_inv_cancel₀ hne, norm_sub_rev]
    exact (p.2 v).2⟩⟩

theorem mem_level {N : ℕ} {x : Idele} :
    x ∈ level N ↔ arch x.1 = 1 ∧ ∀ p, ‖ev p x.1‖ = 1 ∧ ‖ev p x.1 - 1‖ ≤ ‖(N : ℚ_[p.1])‖ := Iff.rfl

def U (N : ℕ) : Subgroup Class where
  carrier := {c | pos c = 0 ∧ ∀ p, ‖((c.2 p : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ ≤ ‖(N : ℚ_[p.1])‖}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], fun p => by
    have h1 : ‖((a.2 p : ℤ_[p.1]) : ℚ_[p.1])‖ = 1 := PadicInt.norm_units (a.2 p)
    have := IsUltrametricDist.norm_add_le_max (((a.2 p : ℤ_[p.1]) : ℚ_[p.1]) * (((b.2 p : ℤ_[p.1]) : ℚ_[p.1]) - 1))
      (((a.2 p : ℤ_[p.1]) : ℚ_[p.1]) - 1)
    rw [norm_mul, h1, one_mul, mul_sub_one, sub_add_sub_cancel] at this
    exact this.trans (max_le (hb.2 p) (ha.2 p))⟩
  inv_mem' {a} ha := ⟨by simp [ha.1], fun p => by
    have h1 : ‖((a.2 p : ℤ_[p.1]) : ℚ_[p.1])‖ = 1 := PadicInt.norm_units (a.2 p)
    have hm : ((a.2 p : ℤ_[p.1]) : ℚ_[p.1]) * ((((a.2 p)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) = 1 := by
      rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
    have hmul : ‖((a.2 p : ℤ_[p.1]) : ℚ_[p.1])‖ * ‖((((a.2 p)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ =
        ‖((a.2 p : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ := by
      rw [← norm_mul, mul_sub_one, hm, norm_sub_rev]
    rw [h1, one_mul] at hmul
    exact hmul.le.trans (ha.2 p)⟩

theorem mem_U {N : ℕ} {c : Class} :
    c ∈ U N ↔ pos c = 0 ∧ ∀ p, ‖((c.2 p : ℤ_[p.1]) : ℚ_[p.1]) - 1‖ ≤ ‖(N : ℚ_[p.1])‖ := Iff.rfl

theorem U_eq_map_level (N : ℕ) : U N = (level N).map toClass := by
  ext c; constructor
  · intro hc
    refine ⟨ofClass c, ⟨by simp [hc.1], fun p => ⟨by rw [ev_ofClass]; exact PadicInt.norm_units (c.2 p), by rw [ev_ofClass]; exact hc.2 p⟩⟩, toClass_ofClass c⟩
  · rintro ⟨x, hx, rfl⟩
    have hr : ratPart x = 1 := by
      have h0 (p) : ord p x = 0 := (ord_eq_zero_iff p x).2 (hx.2 p).1
      simp [ratPart, hx.1, h0]
    refine ⟨?_, fun p => ?_⟩
    · rw [pos_toClass, inorm, MonoidHom.coe_mk, OneHom.coe_mk, hx.1, abs_one, one_mul,
        finprod_eq_one_of_forall_eq_one fun p => (hx.2 p).1, Real.log_one, neg_zero]
    · simp only [toClass, MonoidHom.coe_mk, OneHom.coe_mk, unitPart, hr, inv_one, map_one, one_mul]
      exact (hx.2 p).2

theorem level_le {N M : ℕ} (h : N ∣ M) : level M ≤ level N :=
  fun _ m => ⟨m.1, fun p => ⟨(m.2 p).1, (m.2 p).2.trans (norm_nat_le_of_dvd p h)⟩⟩
theorem U_le {N M : ℕ} (h : N ∣ M) : U M ≤ U N := fun _ m => ⟨m.1, fun p => (m.2 p).trans (norm_nat_le_of_dvd p h)⟩
theorem pos_of_U {N : ℕ} {c : Class} (h : c ∈ U N) : pos c = 0 := h.1
theorem sub_one_of_level {N : ℕ} {u : Idele} (h : u ∈ level N) : u.1 - 1 ∈ small N 0 :=
  ⟨by simp [h.1], fun p => by simpa using (h.2 p).2⟩
theorem inorm_of_level {N : ℕ} {u : Idele} (h : u ∈ level N) : inorm u = 1 := by
  simp [inorm, h.1, (h.2 _).1]

instance (priority := high) : MeasurableSpace Class := inferInstanceAs (MeasurableSpace flow)
instance : BorelSpace Class := inferInstanceAs (BorelSpace flow)
instance : MeasureSpace Class := inferInstanceAs (MeasureSpace flow)

structure Onto (Z : Flow) where
  map : Class →ₜ* Z
  surjective : Surjective map
  pos_map : ∀ c, Z.pos (map c) = pos c
  map_real : ∀ t, map (real t) = Z.real t

attribute [simp] Onto.pos_map Onto.map_real

class Facts : Prop where
  t2 : T2Space Class
  locallyCompact : LocallyCompactSpace Class
  secondCountable : SecondCountableTopology Class
  haar : (volume : Measure Class).IsHaarMeasure
  isCompact_preimage_pos {s : Set ℝ} : IsCompact s → IsCompact (pos ⁻¹' s : Set Class)
  measurePreserving_pos : MeasurePreserving pos
  measurePreserving {Z : Flow} (f : Onto Z) : MeasurePreserving f.map
  exists_U_subset {V : Set Class} : V ∈ 𝓝 1 → ∃ N ≠ 0, (U N : Set Class) ⊆ V
  exists_U_le_ker (χ : Class →ₜ* Circle) : ∃ N ≠ 0, ∀ u ∈ U N, χ u = 1

attribute [instance] Facts.t2 Facts.locallyCompact Facts.secondCountable Facts.haar

end GaussianFoundations.Ideles