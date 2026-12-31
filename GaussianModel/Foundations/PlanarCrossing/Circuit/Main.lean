import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements
import GaussianModel.Foundations.PlanarCrossing.Compression.FrameSums

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Circ

/-! ### Circuits to plane networks and counted tile sets -/

lemma fast_plane {h n K L b : ℕ} {ok : ℕ → ℕ → ℕ → Prop} (H : Fast h n K fun X a f => if ok X a f then 1 else 0)
    (hh : h ≤ L) (h2 : 2 ≤ L) (hb : 1 ≤ b) (hL : b ≤ L) (hX : ∀ X a f, ok X a f → X < 2 ^ b) :
    ∃ F, Plane (2 ^ (n + 3)) (4 * (4 * L + L ^ K + 2) ^ 2) b F ∧ ∀ x : ℕ → Bool,
      F ((List.range b).map fun k => (x k).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if ok (Nat.ofBits fun k : Fin b => x k) a f then 1 else 0 := by
  sorry

def single (b : ℕ) : Box ℕ where
  Edge := Empty
  Tile := Unit
  ports _ := (List.range b).map fun l => (.inl l, true)
  legs := by simp

private lemma turns_append {W : Type} {φ : Port W → ZMod 2} {a b c : ZMod 2}
    {u v : List (Port W)} (hu : Turns φ a u b) (hv : Turns φ b v c) :
    Turns φ a (u ++ v) c := by
  induction u generalizing a with
  | nil => exact hu ▸ hv
  | cons d u ih => exact ⟨hu.1, ih hu.2⟩

private lemma turns_reverse_mate {W : Type} {φ : Port W → ZMod 2} {a b : ZMod 2}
    {v : List (Port W)} (h : Turns φ a v b) :
    Turns φ b (v.map mate).reverse a := by
  induction v generalizing a with
  | nil => exact h.symm
  | cons d v ih =>
    rw [List.map_cons, List.reverse_cons]
    exact turns_append (ih h.2) ⟨rfl, by simpa [Turns] using h.1⟩

private lemma single_count_eq {b : ℕ} {ls : List ℕ} {R : Multiset (single b).Tile}
    (hR : R ∈ (single b).diagrams ls) (l : ℕ) :
    ls.count l = R.card * (List.range b).count l := by
  let u₀ : (single b).Tile := ()
  have hports (S : Multiset (single b).Tile) (d : Port (ℕ ⊕ (single b).Edge)) :
      Multiset.count d (allPorts (S.map (single b).ports)) =
        S.card * Multiset.count d (((single b).ports u₀ : List _) : Multiset _) := by
    induction S using Multiset.induction with
    | empty => simp
    | cons u S ih =>
      have hu : u = u₀ := by cases u; rfl
      subst hu
      rw [Multiset.map_cons, allPorts_cons, Multiset.count_add, ih, Multiset.card_cons]
      ring
  have houter_f :
      Multiset.count ((.inl l, false) : Port (ℕ ⊕ (single b).Edge))
          ((outerVertex ls : List (Port (ℕ ⊕ (single b).Edge))) : Multiset _) =
        ls.count l := by
    have hinj : Function.Injective (fun k : ℕ => ((.inl k, false) : Port (ℕ ⊕ (single b).Edge))) := by
      intro _ _ h; simpa using h
    rw [outerVertex, ← Multiset.map_coe, Multiset.coe_reverse,
      Multiset.count_map_eq_count' _ _ hinj, Multiset.coe_count]
  have houter_t :
      Multiset.count ((.inl l, true) : Port (ℕ ⊕ (single b).Edge))
          ((outerVertex ls : List (Port (ℕ ⊕ (single b).Edge))) : Multiset _) = 0 := by
    rw [Multiset.count_eq_zero]
    simp [outerVertex]
  have htile_f :
      Multiset.count ((.inl l, false) : Port (ℕ ⊕ (single b).Edge))
          (((single b).ports u₀ : List _) : Multiset _) = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_coe]
    exact (single b).legs u₀ l
  have htile_t :
      Multiset.count ((.inl l, true) : Port (ℕ ⊕ (single b).Edge))
          (((single b).ports u₀ : List _) : Multiset _) = (List.range b).count l := by
    have hinj : Function.Injective (fun k : ℕ => ((.inl k, true) : Port (ℕ ⊕ (single b).Edge))) := by
      intro _ _ h; simpa using h
    change Multiset.count ((.inl l, true) : Port (ℕ ⊕ (single b).Edge))
      (((List.range b).map (fun k : ℕ => ((.inl k, true) : Port (ℕ ⊕ (single b).Edge))) : List _) :
        Multiset _) = (List.range b).count l
    rw [← Multiset.map_coe, Multiset.count_map_eq_count' _ _ hinj, Multiset.coe_count]
  have hpair := congrArg (Multiset.count ((.inl l, false) : Port (ℕ ⊕ (single b).Edge))) hR
  have hmap :
      Multiset.count ((.inl l, false) : Port (ℕ ⊕ (single b).Edge))
          ((allPorts (outerVertex ls ::ₘ R.map (single b).ports)).map mate) =
        Multiset.count ((.inl l, true) : Port (ℕ ⊕ (single b).Edge))
          (allPorts (outerVertex ls ::ₘ R.map (single b).ports)) :=
    Multiset.count_map_eq_count' mate _ mate_injective ((.inl l, true) : Port (ℕ ⊕ (single b).Edge))
  rw [hmap] at hpair
  simp only [allPorts_cons, Multiset.count_add, houter_f, houter_t, hports, htile_f, htile_t,
    mul_zero, add_zero, zero_add] at hpair
  exact hpair.symm

lemma single_props {b : ℕ} (hb : 1 ≤ b) :
    (single b).Good (List.range b) 1 ∧ (single b).Tight id b ∧
    ∀ {A : Type} [CommSemiring A] (F : (single b).Tile → List ℕ → A) (x : ℕ → Bool),
      (single b).contraction 2 F b x = F () ((List.range b).map fun k => (x k).toNat) := by
  let u₀ : (single b).Tile := ()
  have hcount0 : (List.range b).count 0 = 1 := by
    rw [List.count_range]
    simp
    omega
  have hcard_one : ∀ R ∈ (single b).diagrams (List.range b), R.card = 1 := by
    intro R hR
    have h0 := single_count_eq hR 0
    rw [hcount0, mul_one] at h0
    exact h0.symm
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    have hcard : R.card = 1 := hcard_one R hR
    have hReq : R = u₀ ::ₘ 0 := by
      obtain ⟨u, rfl⟩ := Multiset.card_eq_one.1 hcard
      have hu : u = u₀ := by cases u; rfl
      rw [hu]
      rfl
    refine ⟨hcard.le, ?_⟩
    subst hReq
    simp only [Multiset.map_cons, Multiset.map_zero]
    refine ⟨by simpa only [Box.diagrams, Set.mem_setOf_eq, Multiset.map_cons,
      Multiset.map_zero] using hR, ?_, ?_, ?_, ?_⟩
    · rw [allPorts_cons, allPorts_zero, add_zero, Multiset.coe_nodup]
      refine List.Nodup.map ?_ List.nodup_range
      intro _ _ h
      cases h
      rfl
    · intro l hl
      simp only [allPorts_cons, allPorts_zero, add_zero, Multiset.mem_coe] at hl
      exact (single b).legs u₀ l hl
    · refine ⟨?_, ?_⟩
      · intro v hv
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hv
        subst hv
        intro hnil
        have hlen := congrArg List.length hnil
        simp [single] at hlen
        omega
      · intro c hc d hd d' hd' hcd
        simp only [allPorts_cons, allPorts_zero, add_zero, Multiset.mem_coe] at hd hd'
        exact hc ((single b).ports u₀) (Multiset.mem_cons_self _ _) d hd d' hd' hcd
    · intro f hf
      let s (k : ℕ) : ZMod 2 := ∑ j ∈ Finset.range k, f (.inl j)
      let φ : Port (ℕ ⊕ (single b).Edge) → ZMod 2
        | (.inl k, true) => s k
        | (.inl k, false) => s (k + 1)
        | (.inr e, _) => e.elim
      have htwo (z : ZMod 2) : z + z = 0 := by
        fin_cases z <;> decide
      have hturns (n : ℕ) :
          Turns φ 0 ((List.range n).map fun l => (.inl l, true)) (s n) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.map_singleton]
          exact turns_append ih ⟨rfl, rfl⟩
      have hsum_eq (n : ℕ) :
          s n = ((List.range n).map fun l => f (.inl l)).sum := by
        induction n with
        | zero => simp [s]
        | succ n ih => simp [s, Finset.sum_range_succ, List.range_succ, ih]
      have hsb : s b = 0 := by
        have hev := hf.even ((single b).ports u₀) (by simp)
        simpa [hsum_eq b, single, Function.comp_def] using hev
      have htv : Turns φ 0 ((single b).ports u₀) 0 := by
        simpa [single, hsb] using hturns b
      have houter_eq : outerVertex (List.range b) = (((single b).ports u₀).map mate).reverse := by
        simp [outerVertex, single, mate, List.map_reverse]
      refine ⟨φ, ?_, ?_⟩
      · rintro ⟨k | e, b'⟩ _
        · cases b'
          · simp only [φ, mate, Bool.not_false, s, Finset.sum_range_succ]
            rw [add_right_comm, htwo, zero_add]
          · simp only [φ, mate, Bool.not_true, s, Finset.sum_range_succ]
            rw [← add_assoc, htwo, zero_add]
        · exact e.elim
      · intro v hv
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨0, houter_eq ▸ turns_reverse_mate htv⟩
        · exact ⟨0, htv⟩
  · intro ls R hR h0
    simp only [List.map_id] at h0 ⊢
    have hcard : R.card = 1 := by
      have h := single_count_eq hR 0
      rw [h0, hcount0, mul_one] at h
      exact h.symm
    rw [List.perm_iff_count]
    intro l
    rw [single_count_eq hR l, hcard, one_mul]
  · intro A _ F x
    let xs : List (Fin 2) := (List.range b).map fun k => ⟨(x k).toNat, by cases x k <;> decide⟩
    let t₀ : ((single b).expand 2).Tile := ⟨u₀, ⟨xs, by simp [xs, single]⟩⟩
    have ht₀_ports :
        ((single b).expand 2).ports t₀ =
          (List.range b).map fun k => (.inl (k, (x k).toNat), true) := by
      apply List.ext_getElem
      · simp [Box.expand, t₀, xs, single]
      · intro i h1 h2
        simp [Box.expand, t₀, xs, single, addIndex]
    have hmem : (t₀ ::ₘ 0 : Multiset _) ∈ ((single b).expand 2).diagrams (legWords b x) := by
      change Paired (outerVertex (legWords b x) ::ₘ
        (t₀ ::ₘ 0 : Multiset _).map ((single b).expand 2).ports)
      rw [Paired, Multiset.map_cons, Multiset.map_zero, allPorts_cons, allPorts_cons,
        allPorts_zero, add_zero]
      have houter :
          Multiset.ofList (outerVertex (E := ((single b).expand 2).Edge) (legWords b x)) =
            Multiset.map mate (Multiset.ofList (((single b).expand 2).ports t₀)) := by
        rw [ht₀_ports, outerVertex, legWords, ← Multiset.map_coe, Multiset.coe_reverse,
          ← Multiset.map_coe, ← Multiset.map_coe, Multiset.map_map, Multiset.map_map]
        rfl
      rw [houter, Multiset.map_add, Multiset.map_map]
      have hcomp :
          (mate (W := (ℕ × ℕ) ⊕ ((single b).expand 2).Edge)) ∘ mate = id :=
        funext mate_mate
      rw [hcomp, Multiset.map_id, add_comm]
    have hdiag : ((single b).expand 2).diagrams (legWords b x) = {t₀ ::ₘ 0} := by
      ext R
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hR => ?_, fun hR => hR ▸ hmem⟩
      have hcard : R.card = 1 :=
        (Multiset.card_map (Sigma.fst : ((single b).expand 2).Tile → (single b).Tile) R).symm.trans
          (hcard_one (R.map Sigma.fst) (Round.expand_diagram hR))
      obtain ⟨t, rfl⟩ := Multiset.card_eq_one.1 hcard
      change t ::ₘ 0 = t₀ ::ₘ 0
      congr 1
      obtain ⟨s, ⟨ys, hys⟩⟩ := t
      have hs : s = u₀ := by cases s; rfl
      subst hs
      have hys_len : ys.length = b := by
        simpa [single] using hys
      have hys_eq : ys = xs := by
        apply List.ext_getElem (by simp [xs, hys_len])
        intro k hk1 hk2
        have hkb : k < b := hys_len ▸ hk1
        apply Fin.ext
        let t' : ((single b).expand 2).Tile := ⟨u₀, ⟨ys, hys⟩⟩
        let d : Port ((ℕ × ℕ) ⊕ ((single b).expand 2).Edge) := (.inl (k, (ys[k]).val), true)
        have hd_ports : d ∈ ((single b).expand 2).ports t' := by
          rw [List.mem_iff_getElem]
          refine ⟨k, by simp [Box.expand, single, hys_len, hkb, t'], ?_⟩
          simp [Box.expand, single, addIndex, d, t']
        have hR' : (t' ::ₘ 0 : Multiset _) ∈ ((single b).expand 2).diagrams (legWords b x) := hR
        have hd_all :
            d ∈ allPorts (outerVertex (legWords b x) ::ₘ
              (t' ::ₘ 0 : Multiset _).map ((single b).expand 2).ports) := by
          rw [Multiset.map_cons, Multiset.map_zero, allPorts_cons, allPorts_cons,
            allPorts_zero, add_zero]
          exact Multiset.mem_add.2 (.inr (Multiset.mem_coe.2 hd_ports))
        have hmate_all :
            mate d ∈ allPorts (outerVertex (legWords b x) ::ₘ
              (t' ::ₘ 0 : Multiset _).map ((single b).expand 2).ports) := by
          have hpair : Paired _ := hR'
          rw [Paired] at hpair
          rw [← hpair]
          exact Multiset.mem_map_of_mem mate hd_all
        simp only [Multiset.map_cons, Multiset.map_zero, allPorts_cons, allPorts_zero, add_zero,
          Multiset.mem_add, Multiset.mem_coe] at hmate_all
        rcases hmate_all with houter | hinner
        · simp only [outerVertex, legWords, List.mem_map, List.mem_reverse, List.mem_range,
            mate, d, Bool.not_true] at houter
          obtain ⟨⟨j, z⟩, ⟨j', hj', hpair_eq⟩, hport_eq⟩ := houter
          have h1 : j' = k := by
            have := congrArg (fun p => p.1) hport_eq
            have h2 := congrArg Prod.fst (Sum.inl.inj this)
            have h3 := congrArg Prod.fst hpair_eq
            exact h3.trans h2
          have h2 : (x j').toNat = (ys[k]).val := by
            have := congrArg (fun p => p.1) hport_eq
            have h3 := congrArg Prod.snd (Sum.inl.inj this)
            have h4 := congrArg Prod.snd hpair_eq
            exact h4.trans h3
          subst h1
          simpa [xs] using h2.symm
        · exact (((single b).expand 2).legs t' (k, (ys[k]).val) hinner).elim
      subst hys_eq
      rfl
    rw [Box.contraction, Box.total, hdiag, finsum_mem_singleton,
      Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    simp [t₀, xs]
    rfl

lemma kit_of_planes (hD : DrawClaim) {Tag : Type} [Fintype Tag] (cnt : Tag → Counter) {N : Tag → List ℕ → ℕ}
    {h w r n m k : ℕ} (hb : 1 ≤ numLegs h w) (hm : 2 ≤ m) (hN : ∀ τ, Plane m k (numLegs h w) (N τ)) (hk : k ≤ 2 ^ r)
    (hn : Fintype.card Tag * k * m ^ 3 ≤ 2 ^ n) (h0 : ∀ τ, 0 ≤ cnt τ) (h1 : ∀ τ j, cnt τ j ≤ 2 ^ r)
    (h2 : ∀ τ j, r ≤ j → cnt τ j = 0) : ∃ P : CountedTileSet, P.Fits (numLegs h w) r n ∧ ∀ x, P.value h w x =
      ∑ y : Setting h w, ∏ i, ∑ τ,
        N τ ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) * weight (cnt τ) := by
  obtain ⟨hSgood, hStight, hScontr⟩ := single_props hb
  obtain ⟨P₀, c, hgood, htight, hcard, hdegc, _, htotal⟩ :=
    hD (single (numLegs h w)) (numLegs h w) 1 2 m k Tag (fun _ => ()) cnt (fun _ => k) N
      hb le_rfl hm hSgood hStight fun τ => ⟨le_rfl, by simpa [single] using hN τ⟩
  let P : CountedTileSet := ⟨P₀, c, 0⟩
  have hPgood : ∀ x, P.Good (legWords (numLegs h w) x) (2 ^ r) :=
    fun x R hR => ⟨(hgood x R hR).1.trans (by simpa using hk), (hgood x R hR).2⟩
  have hweight_add : ∀ {c₁ c₂ : Counter}, 0 ≤ c₁ → 0 ≤ c₂ → weight (c₁ + c₂) = weight c₁ * weight c₂ := by
    intro c₁ c₂ hc₁ hc₂
    have hc : 0 ≤ c₁ + c₂ := add_nonneg hc₁ hc₂
    simp only [weight, hc₁, hc₂, hc, ↓reduceIte, Pi.add_apply, neg_add,
      zpow_add₀ (show (-1 : ℝ) ≠ 0 by norm_num), zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num)]
    ring
  have hweight_sum : ∀ (s : Finset (Fin (2 ^ h))) (f : Fin (2 ^ h) → Tag),
      weight (∑ i ∈ s, cnt (f i)) = ∏ i ∈ s, weight (cnt (f i)) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [weight]
    | @insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha,
        hweight_add (h0 (f a)) (sum_nonneg fun i _ => h0 (f i)), ih]
  refine ⟨P, ⟨hPgood, htight, fun t => (hdegc t).1, hcard.trans hn, ?_, ?_, ?_, fun _ _ => rfl⟩, fun x => ?_⟩
  · intro t j
    rcases (hdegc t).2 with hct | ⟨τ, hct⟩
    · simp [P, hct]
    · rw [show P.count t j = cnt τ j from congrFun hct j, abs_of_nonneg (h0 τ j)]
      exact h1 τ j
  · intro j
    simp [P]
  · intro t j hj
    rcases (hdegc t).2 with hct | ⟨τ, hct⟩
    · simp [P, hct]
    · rw [show P.count t j = cnt τ j from congrFun hct j]
      exact h2 τ j hj
  · have htotal' (z : ℕ → Bool) :
        P₀.total (legWords (numLegs h w) z) (fun t => mono (c t)) =
          ∑ τ, N τ ((List.range (numLegs h w)).map fun k => (z k).toNat) • mono (cnt τ) := by
      rw [htotal, hScontr]
      exact sum_congr rfl fun _ _ => if_pos rfl
    rw [Round.value_eq hPgood]
    simp only [P, smul_zero, Round.frameSum, htotal']
    rw [map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum, map_sum, Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    have hprod :
        ∏ i : Fin (2 ^ h),
          N (f i) ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) • mono (cnt (f i)) =
        (∏ i : Fin (2 ^ h), N (f i) ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat)) •
          mono (∑ i : Fin (2 ^ h), cnt (f i)) := by
      simp_rw [nsmul_eq_mul]
      rw [prod_mul_distrib, ← Nat.cast_prod, Round.prod_mono]
    rw [hprod, map_nsmul, Round.eval_mono, zero_add, nsmul_eq_mul, Nat.cast_prod,
      hweight_sum univ f, ← prod_mul_distrib]

/-! ### Frame encoding of a `Machine` -/

def NodeOk (M : Machine) (h w w' : ℕ) (half : Bool) (X a f : ℕ) : Prop :=
  (∀ r < h, ∀ p < w', (X.testBit (h ^ 3 + 2 * w' * r + p) = true ↔ if p < w then a.testBit p = true else f = 1)) ∧
  (X.testBit (h ^ 3 + 2 * w' * 0 + (2 * w' - 1 - w)) = true ↔ f = 1) ∧
  if f = 1 then half = true ∧ a = 0 else
    M.ok (X % 2 ^ h ^ 3) a (∑ r ∈ range h,
      (∑ p ∈ range w, 2 ^ p * (X.testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r)) = true

def expo (M : Machine) (h X a f : ℕ) : ℕ :=
  if f = 1 then if X % 2 ^ h ^ 3 % 2 ^ h = 0 then 1 else 0 else M.share a

def parity (M : Machine) (a f : ℕ) : ℕ := if f = 1 then 0 else M.sign a % 2

def nodeWeight (M : Machine) (h w w' : ℕ) (half : Bool) (X a f : ℕ) : ℝ :=
  if NodeOk M h w w' half X a f then (-1) ^ parity M a f * 2⁻¹ ^ expo M h X a f else 0

lemma sum_nodeWeight {M : Machine} {h w w' : ℕ} {half : Bool} {x : ℕ → ℕ} (hh : 1 ≤ h) (hw : w < w') :
    ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len),
      nodeWeight M h w w' half (Nat.ofBits fun k : Fin (numLegs h w') => nodeBits x y i k) a f =
      M.value h w x + half.toNat / 2 := by
  sorry

/-! ### Main machine-to-tile-set theorem -/

def Accepts (M : Machine) (h w w' : ℕ) (half : Bool) (e s X a f : ℕ) : Prop :=
  X < 2 ^ numLegs h w' ∧ expo M h X a f = e ∧ parity M a f = s ∧ f ∈ range 2 ∧ a ∈ range (2 ^ M.len) ∧
    NodeOk M h w w' half X a f

private abbrev Node (K : ℕ) :=
  { p : (Fin 6 → ℕ) × Machine × Bool //
    2 ≤ p.1 1 ∧ p.2.1.Fits (p.1 0) (p.1 1) K ∧ ∀ i : Fin 4, p.1 ⟨i + 2, by omega⟩ ≤ p.1 0 ^ K }

private lemma fast_accepts (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Node K,
    Fast (p.1.1 0) (p.1.1 1) K' fun X a f =>
      if Accepts p.1.2.1 (p.1.1 0) (p.1.1 2) (p.1.1 3) p.1.2.2 (p.1.1 4) (p.1.1 5) X a f then 1 else 0 :=
  eventually_fast (I := Node K) (·.1.1 0) (·.1.1 1) (·.2.1) _ fun Ω _ P X a f hP hX ha hf => by
    have := hP.short (·.1.1 2) K (fun p => p.2.2.2 0)
    have := hP.short (·.1.1 3) K (fun p => p.2.2.2 1)
    have := hP.short (·.1.1 4) K (fun p => p.2.2.2 2)
    have := hP.short (·.1.1 5) K (fun p => p.2.2.2 3)
    have := hP.short (·.1.2.1.len) K (·.2.2.1.guess.len_le)
    have := hP.call₁ (·.1.2.1.sign) (·.2.2.1.guess.sign) ha
    have := hP.call₁ (·.1.2.1.share) (·.2.2.1.guess.share) ha
    have ok {u z : Ω → ℕ} (hu : Easy u) (hz : Easy z) : Test fun ω => (P ω).1.2.1.ok (u ω) (a ω) (z ω) = true :=
      .of_toNat (hP.call _ (·.2.2.1.ok) hu ha hz)
    refine .ite ?_ (.const 1) (.const 0)
    simp only [Accepts, numLegs, expo, parity, NodeOk, mem_range]
    easy [ok]

def tagCounter (e s : ℕ) : Counter := fun j => if j = 0 then e else if j = 1 then s else 0

lemma sum_accepts {M : Machine} {h w w' T L X : ℕ} {half} (hT : 1 ≤ T) (hs : ∀ a, M.share a ≤ T) (h1 : 1 ≤ L)
    (hL : M.len ≤ L) (hX : X < 2 ^ numLegs h w') : ∑ τ : Fin (T + 1) × Fin 2,
      (∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 : ℕ) *
        weight (tagCounter τ.1 τ.2) = ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f := by
  have hwt (e s : ℕ) : weight (tagCounter e s) = (-1 : ℝ) ^ s * 2⁻¹ ^ e := by
    have h0 : 0 ≤ tagCounter e s := by
      intro j
      dsimp [tagCounter]
      split_ifs <;> positivity
    simp [weight, h0, tagCounter, zpow_neg, inv_pow]
  have hpush (τ : Fin (T + 1) × Fin 2) :
      ((∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L),
          if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 : ℕ) : ℝ) *
          weight (tagCounter τ.1 τ.2) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L),
          if Accepts M h w w' half τ.1 τ.2 X a f then weight (tagCounter τ.1 τ.2) else 0 := by
    push_cast
    simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
  have hf_sub : range 2 ⊆ range (2 ^ L) :=
    range_mono (by simpa using Nat.pow_le_pow_right (by norm_num) h1)
  have ha_sub : range (2 ^ M.len) ⊆ range (2 ^ L) :=
    range_mono (Nat.pow_le_pow_right (by norm_num) hL)
  simp_rw [hpush]
  rw [sum_comm]
  have hswap :
      ∑ f ∈ range (2 ^ L), ∑ τ : Fin (T + 1) × Fin 2, ∑ a ∈ range (2 ^ L),
          (if Accepts M h w w' half τ.1 τ.2 X a f then weight (tagCounter τ.1 τ.2) else 0) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), ∑ τ : Fin (T + 1) × Fin 2,
          (if Accepts M h w w' half τ.1 τ.2 X a f then weight (tagCounter τ.1 τ.2) else 0) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  rw [← sum_subset hf_sub (fun f _ hf => sum_eq_zero fun a _ => sum_eq_zero fun τ _ =>
    if_neg fun hacc => hf hacc.2.2.2.1)]
  rw [Fin.sum_univ_eq_sum_range (fun f => ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f) 2]
  refine sum_congr rfl fun f hf => ?_
  rw [← sum_subset ha_sub (fun a _ ha => sum_eq_zero fun τ _ =>
    if_neg fun hacc => ha hacc.2.2.2.2.1)]
  rw [Fin.sum_univ_eq_sum_range (fun a => nodeWeight M h w w' half X a f) (2 ^ M.len)]
  refine sum_congr rfl fun a ha => ?_
  have he : expo M h X a f < T + 1 := by
    dsimp [expo]
    split_ifs
    · omega
    · omega
    · exact Nat.lt_succ_of_le (hs a)
  have hp : parity M a f < 2 := by
    dsimp [parity]
    split_ifs
    · omega
    · exact Nat.mod_lt _ (by omega)
  let τ₀ : Fin (T + 1) × Fin 2 := (⟨expo M h X a f, he⟩, ⟨parity M a f, hp⟩)
  by_cases hok : NodeOk M h w w' half X a f
  · have hiff (τ : Fin (T + 1) × Fin 2) : Accepts M h w w' half τ.1 τ.2 X a f ↔ τ = τ₀ := by
      simp only [Accepts, hX, hf, ha, hok, true_and, and_true, Prod.ext_iff, Fin.ext_iff, τ₀, eq_comm]
    simp_rw [hiff]
    simp [nodeWeight, hok, hwt, τ₀]
  · have hneg (τ : Fin (T + 1) × Fin 2) : ¬ Accepts M h w w' half τ.1 τ.2 X a f :=
      fun hacc => hok hacc.2.2.2.2.2
    simp [nodeWeight, hok, hneg]

theorem machineClaim (hD : DrawClaim) : MachineClaim := by
  sorry

end GaussianFoundations.Seed.Circ
