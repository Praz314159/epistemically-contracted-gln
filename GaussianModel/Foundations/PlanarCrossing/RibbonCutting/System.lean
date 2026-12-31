import GaussianModel.Foundations.PlanarCrossing.Division.Defs
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

/-! ### Bit-field encoding of `Finset ℕ` and rank selection -/

lemma fld_lt (W a i : ℕ) : fld W a i < 2 ^ W := Nat.mod_lt _ (by positivity)

private lemma fld_succ (W a i : ℕ) : fld W a (i + 1) = fld W (a / 2 ^ W) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, mul_add_one, pow_add, mul_comm]

private lemma fld_ext {W Q a b : ℕ} (ha : a < 2 ^ (W * Q)) (hb : b < 2 ^ (W * Q))
    (h : ∀ i < Q, fld W a i = fld W b i) : a = b := by
  induction Q generalizing a b with
  | zero => simp_all
  | succ Q ih =>
    rw [mul_add_one, pow_add, ← Nat.div_lt_iff_lt_mul (by positivity)] at ha hb
    exact Nat.ext_div_mod (ih ha hb fun i hi => by simpa only [fld_succ] using h (i + 1) (by omega))
      (by simpa [fld] using h 0 (by omega))

private lemma exists_fld {W : ℕ} (Q : ℕ) (f : ℕ → ℕ) (h : ∀ i < Q, f i < 2 ^ W) :
    ∃ a < 2 ^ (W * Q), ∀ i < Q, fld W a i = f i := by
  induction Q generalizing f with
  | zero => simp
  | succ Q ih =>
    obtain ⟨a, ha, e⟩ := ih (fun i => f (i + 1)) fun i hi => h _ (by omega)
    have h0 := h 0 (by omega)
    refine ⟨f 0 + 2 ^ W * a, (mul_add_one W Q).symm ▸ (pow_add 2 (W * Q) W).symm ▸ by nlinarith, ?_⟩
    rintro (_ | i) hi
    · simp [fld, Nat.mod_eq_of_lt h0]
    · rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, e i (by omega)]

def IsCode (W Q a : ℕ) : Prop :=
  a < 2 ^ (W * (Q + 1)) ∧ fld W a 0 ≤ Q ∧
    (∀ i < Q, ∀ j < Q, j < i → i < fld W a 0 → fld W a (j + 1) < fld W a (i + 1)) ∧
    ∀ i < Q, fld W a 0 ≤ i → fld W a (i + 1) = 0

def decode (W Q a : ℕ) : Finset ℕ :=
  if IsCode W Q a then ((List.range (fld W a 0)).map fun i => fld W a (i + 1)).toFinset else ∅

private lemma IsCode.sorted {W Q a : ℕ} (h : IsCode W Q a) :
    ((List.range (fld W a 0)).map fun i => fld W a (i + 1)).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.2 fun i j _ hj hij => by
    have hj : j < fld W a 0 := by simpa using hj
    simpa using h.2.2.1 j (by linarith [h.2.1]) i (by linarith [h.2.1]) hij hj

lemma IsCode.val {W Q a : ℕ} (h : IsCode W Q a) :
    (decode W Q a).val = (List.range (fld W a 0)).map fun i => fld W a (i + 1) := by
  rw [decode, ite_eq_left h, List.toFinset_val, List.Nodup.dedup (h.sorted.imp ne_of_lt)]

lemma IsCode.inj {W Q a b : ℕ} (ha : IsCode W Q a) (hb : IsCode W Q b)
    (h : decode W Q a = decode W Q b) : a = b := by
  have e := ha.sorted.eq_of_mem_iff hb.sorted fun x => by
    simpa [decode, ha, hb] using Finset.ext_iff.1 h x
  have e0 : fld W a 0 = fld W b 0 := by simpa using congrArg List.length e
  refine fld_ext ha.1 hb.1 ?_
  rintro (_ | i) hi
  · exact e0
  by_cases c : i < fld W b 0
  · exact List.map_inj_left.1 (e0 ▸ e) i (List.mem_range.2 c)
  · rw [ha.2.2.2 i (by omega) (by omega), hb.2.2.2 i (by omega) (by omega)]

lemma exists_code {W Q : ℕ} (hQ : Q < 2 ^ W) {X : Finset ℕ} (hX : X.card ≤ Q)
    (h : ∀ x ∈ X, x < 2 ^ W) : ∃ a, IsCode W Q a ∧ decode W Q a = X := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List ℕ, l.Pairwise (· < ·) ∧ l.toFinset = X :=
    ⟨X.sort, X.sortedLT_sort.pairwise, by simp⟩
  rw [List.toFinset_card_of_nodup (hl.imp ne_of_lt)] at hX
  obtain ⟨a, ha, e⟩ := exists_fld (W := W) (Q + 1) (fun i => (l.length :: l).getD i 0) fun i _ => by
    rcases i with _ | i
    · exact hX.trans_lt hQ
    by_cases c : i < l.length
    · simpa [c] using h l[i] (by simp)
    · simp [c]
  have e0 : fld W a 0 = l.length := e 0 (by omega)
  have e1 (i) (hi : i < l.length) : fld W a (i + 1) = l[i] := by simpa [hi] using e (i + 1) (by omega)
  have hcode : IsCode W Q a := ⟨ha, e0 ▸ hX,
    fun i _ j _ hj hi =>
      (e1 i (by omega)).symm ▸ (e1 j (by omega)).symm ▸ List.pairwise_iff_getElem.1 hl _ _ _ _ hj,
    fun i hi c => by simpa [e0 ▸ c] using e (i + 1) (by omega)⟩
  exact ⟨a, hcode, by
    rw [decode, ite_eq_left hcode]
    exact congrArg List.toFinset (List.ext_getElem (by simp [e0]) fun i _ hi => by simp [e1 i hi])⟩

lemma sum_decode {W Q a : ℕ} (f : ℕ → ℕ) :
    ∑ x ∈ decode W Q a, f x =
      ∑ i ∈ range Q, if IsCode W Q a ∧ i < fld W a 0 then f (fld W a (i + 1)) else 0 := by
  by_cases h : IsCode W Q a
  · rw [← sum_filter, sum_eq_multiset_sum, h.val, show (range Q).filter _ = range (fld W a 0) from
      Finset.ext fun i => by simpa [h] using and_iff_right_of_imp fun hi => hi.trans_le h.2.1]
    simp only [Multiset.map_coe, List.map_map]
    rfl
  · simp [decode, h]

lemma forall_decode {W Q a : ℕ} (P : ℕ → Prop) :
    (∀ x ∈ decode W Q a, P x) ↔ ∀ i < Q, IsCode W Q a ∧ i < fld W a 0 → P (fld W a (i + 1)) := by
  by_cases h : IsCode W Q a <;> simp [decode, h]
  exact ⟨fun H i _ hi => H i hi, fun H i hi => H i (hi.trans_le h.2.1) hi⟩

lemma sum_rank_filter (N : ℕ) (p : ℕ → Prop) (f : ℕ → ℕ) :
    ((List.range ((range N).filter p).card).map
      (fun r => ∑ m ∈ range N, if p m ∧ ((range m).filter p).card = r then f m else 0) =
      ((List.range N).filter fun m => decide (p m)).map f) ∧
    ∀ r, ((range N).filter p).card ≤ r →
      (∑ m ∈ range N, if p m ∧ ((range m).filter p).card = r then f m else 0) = 0 := by
  let g (n r : ℕ) := ∑ m ∈ range n, if p m ∧ ((range m).filter p).card = r then f m else 0
  have hzero (n r) (hr : ((range n).filter p).card ≤ r) : g n r = 0 :=
    sum_eq_zero fun m hm => if_neg fun ⟨hpm, hEq⟩ => by
      have : ((range m).filter p).card < ((range n).filter p).card := card_lt_card
        ((ssubset_iff_of_subset (filter_subset_filter _ (range_mono (mem_range.1 hm).le))).2
          ⟨m, mem_filter.2 ⟨hm, hpm⟩, by simp⟩)
      omega
  refine ⟨?_, hzero N⟩
  change (List.range ((range N).filter p).card).map (g N) = _
  induction N with
  | zero => simp [g]
  | succ N ih =>
    have hstep (r) : g (N + 1) r = g N r + if p N ∧ ((range N).filter p).card = r then f N else 0 :=
      sum_range_succ _ N
    by_cases hp : p N
    · rw [show ((range (N + 1)).filter p).card = ((range N).filter p).card + 1 by
          simp [range_add_one, filter_insert, hp],
        List.range_succ, List.map_append, List.map_singleton, List.range_succ, List.filter_append,
        List.map_append, List.map_congr_left fun r hr => by
          rw [hstep, if_neg fun h => ne_of_lt (List.mem_range.1 hr) h.2.symm, add_zero],
        ih, hstep, hzero N _ le_rfl, zero_add, if_pos ⟨hp, rfl⟩]
      simp [hp]
    · simp [range_add_one, filter_insert, hp, List.range_succ, List.filter_append,
        show g (N + 1) = g N from funext fun r => by simp [hstep, hp], ih]

/-! ### Port word encoding and single-code ribbon-cutting `System` -/

def recode {W W' : Type} (f : W → W') (d : Port W) : Port W' := (f d.1, d.2)
def quad (a b c d : ℕ) : ℕ := Nat.pair (Nat.pair a b) (Nat.pair c d)
def toPort (c : ℕ) : Port ℕ := (c / 2, c % 2 = 1)

def sideOf (h w k c : ℕ) : ℕ :=
  if 2 ≤ c then c % 2 else if k < h ^ 3 ∨ (k - h ^ 3) % (2 * w) < w then 1 else 0

def wordOf (h w i k c A : ℕ) : ℕ :=
  if 2 ≤ c then quad (2 * A + 2) i k 0 else if k < h ^ 3 then quad 0 i k c
  else if (k - h ^ 3) % (2 * w) < w then quad (2 * A + 1) i k c
  else quad (2 * A + 1) ((i + 2 ^ min ((k - h ^ 3) / (2 * w)) h) % 2 ^ h)
    (h ^ 3 + 2 * w * ((k - h ^ 3) / (2 * w)) + (2 * w - 1 - (k - h ^ 3) % (2 * w))) c

def codeOf (h w i k c own nb : ℕ) : ℕ :=
  2 * wordOf h w i k c (if sideOf h w k c = 1 then Nat.pair own nb else Nat.pair nb own) + sideOf h w k c

@[simp] private lemma quad_inj {a b c d a' b' c' d'} :
    quad a b c d = quad a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by simp [quad, and_assoc]

lemma pair_lt {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) : Nat.pair a b < 2 ^ (m * 2) :=
  (Nat.pair_lt_max_add_one_sq a b).trans_le ((pow_mul 2 m 2).symm ▸ Nat.pow_le_pow_left (by omega) 2)

lemma toPort_inj : Function.Injective toPort := fun a b h => by
  have h1 : a / 2 = b / 2 := congrArg Prod.fst h
  have h2 : (a % 2 = 1) ↔ (b % 2 = 1) := by simpa [toPort] using congrArg Prod.snd h
  omega

private lemma toPort_mate (c : ℕ) : toPort (c + 1 - 2 * (c % 2)) = mate (toPort c) := by
  simp [toPort, mate]
  grind

private lemma toPort_mk (w : ℕ) (b : Bool) : toPort (2 * w + b.toNat) = (w, b) := by
  cases b <;> simp [toPort]
  omega

private lemma allPorts_recode {α W W' : Type} (Y : Multiset α) (v : α → List (Port W)) (f : W → W') :
    allPorts (Y.map fun y => (v y).map (recode f)) = (allPorts (Y.map v)).map (recode f) := by
  induction Y using Multiset.induction <;> simp_all

private lemma exists_inner {W : Type} {G : Net W} (h : (allPorts G).Nodup) :
    ∃ B, B.map mate = B ∧ allPorts G = loose G + B :=
  ⟨(allPorts G).filter fun d => mate d ∈ allPorts G,
    (((h.filter _).map mate_injective).ext (h.filter _)).2 fun d => by
      conv_lhs => rw [← mate_mate d]
      rw [Multiset.mem_map_of_injective mate_injective]
      simp [and_comm],
    by unfold loose
       convert (Multiset.filter_add_not (fun d => mate d ∈ allPorts G) (allPorts G)).symm.trans (add_comm ..)⟩

structure Framed where
  P : CountedTileSet
  (h w n k : ℕ)
  fits : P.Fits (numLegs h w) h n
  n_le : n ≤ h
  two_le : 2 ≤ n
  k_le : 69 * (k + 2) + 2 ≤ h
  legs : numLegs h w ≤ 2 ^ h

namespace Framed

variable (F : Framed)

abbrev Tile := {t : F.P.Tile // ∀ k y s, (.inl (k, y), s) ∈ F.P.ports t → k < numLegs F.h F.w ∧ y < 2}
def size : ℕ := Fintype.card F.Tile
def tile : Fin F.size ≃ F.Tile := (Fintype.equivFin _).symm
def raw (i : ℕ) : List (Port ((ℕ × ℕ) ⊕ F.P.Edge)) := if h : i < F.size then F.P.ports (F.tile ⟨i, h⟩).1 else []
def count (i : ℕ) : Counter := if h : i < F.size then F.P.count (F.tile ⟨i, h⟩).1 else 0

def words : List ((ℕ × ℕ) ⊕ F.P.Edge) := (List.range F.size).flatMap fun i => (F.raw i).map Prod.fst
def edge (e : F.P.Edge) : ℕ := @List.idxOf _ instBEqOfDecidableEq (.inr e) F.words
def place (i j : ℕ) : ℕ := ((F.raw i)[j]?).elim 0 fun d => d.1.elim Prod.fst F.edge
def kind (i j : ℕ) : ℕ := ((F.raw i)[j]?).elim 0 fun d => d.1.elim Prod.snd fun _ => 2 + d.2.toNat

abbrev Edge := (ℕ × ℕ × ℕ) ⊕ ℕ × F.P.Edge
def ports (v : ℕ) : List (Port ((ℕ × ℕ × ℕ) ⊕ F.Edge)) := globalPorts F.h F.w (v % 2 ^ F.h) (F.raw (v / 2 ^ F.h))
def par : Par := ⟨F.k, F.h + F.h⟩

def code : (ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ → ℕ
  | .inl (i, k, y) => quad 0 i k y
  | .inr (.inl (i, k, y), a, b) => quad (2 * Nat.pair a b + 1) i k y
  | .inr (.inr (i, e), a, b) => quad (2 * Nat.pair a b + 2) i (F.edge e) 0

def idx (y : ℕ) : ℕ := F.par.vert y / 2 ^ F.h
def len (y : ℕ) : ℕ := (F.raw (F.idx y)).length
def port (y j : ℕ) : ℕ :=
  codeOf F.h F.w (F.par.vert y % 2 ^ F.h) (F.place (F.idx y) j) (F.kind (F.idx y) j)
    (fld F.par.hb y 3) (fld F.par.hb y j)

def net (Y : Multiset ℕ) : Net ℕ := Y.map fun y => (F.par.labelledPorts F.ports y).map (recode F.code)
def graphs (x : ℕ → ℕ) : Set (Multiset ℕ) :=
  {G | (∀ v ∈ G, v / 2 ^ F.h < F.size) ∧ Paired (outerVertex (inputLegs F.h x) ::ₘ G.map F.ports)}
def graphCounter (G : Multiset ℕ) : Counter := 2 ^ F.h • F.P.start + (G.map fun v => F.count (v / 2 ^ F.h)).sum

def elt (a i : ℕ) : ℕ := fld (F.h ^ 4) a (i + 1)
def piece (a : ℕ) : Finset ℕ := decode (F.h ^ 4) F.par.Q a
def graph (R : Finset ℕ) : Multiset ℕ := ((R.val.map F.piece).bind Finset.val).map F.par.vert

def Sound (X : Finset ℕ) : Prop :=
  F.par.Passes F.ports X ∧ X.card ≤ F.par.Q ∧ (∀ y ∈ X, F.idx y < F.size) ∧ (allPorts (F.net X.val)).Nodup
def Valid (a : ℕ) : Prop := IsCode (F.h ^ 4) F.par.Q a ∧ F.Sound (F.piece a)

def slotPort (a m : ℕ) : ℕ := F.port (F.elt a (m / 3)) (m % 3)
def isActive (a m : ℕ) : Prop := m / 3 < fld (F.h ^ 4) a 0 ∧ m % 3 < F.len (F.elt a (m / 3))
def isLoose (a m : ℕ) : Prop :=
  F.isActive a m ∧ ¬ ∃ m' < 3 * F.par.Q, F.isActive a m' ∧
    F.slotPort a m' = F.slotPort a m + 1 - 2 * (F.slotPort a m % 2)
def reportCode (a r : ℕ) : ℕ :=
  ∑ m ∈ range (3 * F.par.Q),
    if F.isLoose a m ∧ ((range m).filter (F.isLoose a)).card = r then F.slotPort a m else 0

def item : Report where
  deg a := ((range (3 * F.par.Q)).filter (F.isLoose a)).card
  word a r := F.reportCode a r / 2
  side a r := F.reportCode a r % 2 = 1
  plus a j := ∑ y ∈ F.piece a, (F.count (F.idx y) j).toNat
  minus a j := ∑ y ∈ F.piece a, (-F.count (F.idx y) j).toNat

def node : Report where
  deg _ := F.h ^ 3
  word u k := quad 0 (u % 2 ^ F.h) k (u.testBit k).toNat
  side _ _ := false
  plus _ j := (F.P.start j).toNat
  minus _ j := (-F.P.start j).toNat

def system : System := ⟨fun a => F.Valid a, fun a => F.reportCode a 0, F.item, F.node⟩

/-! ### Basic size and arithmetic bounds -/

lemma size_le : F.size ≤ 2 ^ F.n := (Fintype.card_subtype_le _).trans F.fits.card

lemma length_raw_le_three (i : ℕ) : (F.raw i).length ≤ 3 := by
  by_cases h : i < F.size <;> simp [raw, h, F.fits.deg]

lemma count_le (i j : ℕ) : |F.count i j| ≤ 2 ^ F.h := by
  by_cases h : i < F.size <;> simp [count, h, F.fits.count_le]

lemma count_ne {i j : ℕ} (h : F.count i j ≠ 0) : i < 2 ^ F.n ∧ j < F.h := by
  by_cases c : i < F.size
  · exact ⟨c.trans_le F.size_le, not_le.1 fun hj => h (by simp [count, c, F.fits.count_zero _ _ hj])⟩
  · simp [count, c] at h

lemma sq_le : F.h * 2 + 3 ≤ F.h ^ 2 ∧ F.h ^ 2 * 20 ≤ F.h ^ 4 := by
  have : 20 ≤ F.h := by linarith [F.k_le]
  rw [show F.h ^ 4 = F.h ^ 2 * F.h ^ 2 by ring]
  exact ⟨by nlinarith, Nat.mul_le_mul_left _ (by nlinarith)⟩

private lemma hb_le : F.par.hb ≤ F.h ^ 2 := by
  have := F.k_le
  exact (Nat.mul_le_mul_right _ (show F.par.d ≤ F.h * 3 by dsimp [Par.d, par]; omega)).trans
    ((sq F.h).symm ▸ (mul_assoc F.h 3 _).symm ▸ Nat.mul_le_mul_left F.h (by dsimp [Par.s, par]; omega))

lemma lt_numLegs_of_mem_raw {i k y s} (h : (.inl (k, y), s) ∈ F.raw i) : k < numLegs F.h F.w ∧ y < 2 := by
  by_cases hi : i < F.size
  · exact (F.tile ⟨i, hi⟩).2 k y s (by simpa [raw, hi] using h)
  · simp [raw, hi] at h

lemma place_le (i j : ℕ) : F.place i j ≤ numLegs F.h F.w + 2 ^ F.h * 3 ∧ F.kind i j < 4 := by
  unfold place kind
  rcases hget : (F.raw i)[j]? with _ | ⟨⟨k, y⟩ | e, s⟩
  · simp
  · have ⟨hk, hy⟩ := F.lt_numLegs_of_mem_raw (List.mem_of_getElem? hget)
    exact ⟨by simpa using hk.le.trans (Nat.le_add_right ..), by simpa using by omega⟩
  · have hwords : F.words.length ≤ 2 ^ F.h * 3 := by
      simp only [words, List.length_flatMap, List.length_map]
      refine (List.sum_le_length_nsmul _ 3 (List.forall_mem_map.2 fun m _ => F.length_raw_le_three m)).trans ?_
      rw [List.length_map, List.length_range, smul_eq_mul]
      exact Nat.mul_le_mul_right 3 (F.size_le.trans (Nat.pow_le_pow_right two_pos F.n_le))
    let _ : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
    exact ⟨by simpa [edge] using (List.idxOf_le_length.trans hwords).trans (Nat.le_add_left ..),
      by simpa using by linarith [s.toNat_le]⟩

lemma port_lt (y j : ℕ) : F.port y j < 2 ^ F.h ^ 4 := by
  have hb (m) : fld F.par.hb y m < 2 ^ F.h ^ 2 := (fld_lt ..).trans_le (Nat.pow_le_pow_right two_pos F.hb_le)
  obtain ⟨h1, h2⟩ := F.sq_le
  let k := F.place (F.idx y) j
  let c := F.kind (F.idx y) j
  let A := if sideOf F.h F.w k c = 1 then Nat.pair (fld F.par.hb y 3) (fld F.par.hb y j)
    else Nat.pair (fld F.par.hb y j) (fld F.par.hb y 3)
  have : 1 ≤ F.h := by linarith [F.k_le]
  have : 2 ^ F.h ≤ 2 ^ (F.h ^ 2 * 2) := Nat.pow_le_pow_right two_pos (by omega)
  have := F.legs
  have : F.h ^ 3 + 2 * F.w ≤ numLegs F.h F.w := by unfold numLegs; nlinarith
  have ⟨hk, hc⟩ := F.place_le (F.idx y) j
  have := Nat.mod_lt (F.par.vert y) (Nat.two_pow_pos F.h)
  have := Nat.mul_div_le (k - F.h ^ 3) (2 * F.w)
  have := Nat.mod_lt (F.par.vert y % 2 ^ F.h + 2 ^ min ((k - F.h ^ 3) / (2 * F.w)) F.h) (Nat.two_pow_pos F.h)
  have hA : A < 2 ^ (F.h ^ 2 * 2) := by dsimp [A]; split_ifs <;> exact pair_lt (hb _) (hb _)
  have hw : wordOf F.h F.w (F.par.vert y % 2 ^ F.h) k c A < 2 ^ ((F.h ^ 2 * 2 + 3) * 2 * 2) := by
    unfold wordOf
    split_ifs <;> refine pair_lt (pair_lt ?_ ?_) (pair_lt ?_ ?_) <;> rw [pow_add 2] <;> omega
  have hs : sideOf F.h F.w k c ≤ 1 := by unfold sideOf; split_ifs <;> omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos (show (F.h ^ 2 * 2 + 3) * 2 * 2 + 1 ≤ _ by omega))
  rw [pow_succ]
  change 2 * wordOf F.h F.w (F.par.vert y % 2 ^ F.h) k c A + sideOf F.h F.w k c < _
  omega

/-! ### Ribbon-cutting correspondence and size bound -/

lemma net_eq (Y : Multiset ℕ) :
    F.net Y = Y.map fun y => (List.range (F.len y)).map fun j => toPort (F.port y j) := by
  have hmin (i r) : (i + 2 ^ min r F.h) % 2 ^ F.h = (i + 2 ^ r) % 2 ^ F.h := by
    rcases le_total r F.h with c | c
    · rw [min_eq_left c]
    · obtain ⟨d, e⟩ := pow_dvd_pow 2 c
      simp [c, e]
  refine Multiset.map_congr rfl fun y _ =>
    List.ext_getElem (by simp [Par.labelledPorts, ports, globalPorts, len, idx]) fun j _ hj => ?_
  rw [List.length_map, List.length_range] at hj
  have hd := List.getElem_mem hj
  simp only [List.getElem_map, List.getElem_range, port, place, kind, List.getElem?_eq_getElem hj, Option.elim]
  simp only [Par.labelledPorts, ports, globalPorts, List.getElem_mapIdx, List.getElem_map, idx] at hd ⊢
  generalize (F.raw (F.par.vert y / 2 ^ F.h))[j]'hj = d at hd ⊢
  generalize F.par.vert y % 2 ^ F.h = i
  obtain ⟨⟨k, c⟩ | e, s⟩ := d
  · have hc : ¬ 2 ≤ c := not_le.2 (F.lt_numLegs_of_mem_raw hd).2
    by_cases hk : k < F.h ^ 3
    · simpa [codeOf, wordOf, sideOf, recode, code, hc, hk] using (toPort_mk _ true).symm
    by_cases hp : (k - F.h ^ 3) % (2 * F.w) < F.w
    · simpa [codeOf, wordOf, sideOf, recode, code, hc, hk, hp] using (toPort_mk _ true).symm
    · simpa [codeOf, wordOf, sideOf, recode, code, hc, hk, hp, hmin] using (toPort_mk _ false).symm
  · cases s <;> simp [codeOf, wordOf, sideOf, recode, code, ← toPort_mk]

lemma item_ports_eq {a : ℕ} (h : IsCode (F.h ^ 4) F.par.Q a) :
    (F.item.ports a : Multiset _) = loose (F.net (F.piece a).val) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (range (fld (F.h ^ 4) a 0)).sigma fun i => range (F.len (F.elt a i))
  let A : Finset ℕ := (range (3 * F.par.Q)).filter (F.isActive a)
  have hSA : S.val.map (fun p => 3 * p.1 + p.2) = A.val := by
    refine ((S.nodup.map_on fun p hp q hq e => ?_).ext A.nodup).2 fun m => ?_
    · simp only [S, mem_val, mem_sigma, mem_range] at hp hq
      have := hp.2.trans_le (F.length_raw_le_three _)
      have := hq.2.trans_le (F.length_raw_le_three _)
      exact Sigma.ext (by omega) (heq_of_eq (by omega))
    · simp only [S, A, Multiset.mem_map, mem_val, mem_sigma, mem_filter, mem_range, isActive, Sigma.exists]
      refine ⟨fun ⟨i, j, ⟨hi, hj⟩, e⟩ => ?_, fun ⟨_, h1, h2⟩ => ⟨m / 3, m % 3, ⟨h1, h2⟩, by omega⟩⟩
      have := hj.trans_le (F.length_raw_le_three _)
      have := h.2.1
      have hd : (3 * i + j) / 3 = i := by omega
      have hm : (3 * i + j) % 3 = j := by omega
      subst e
      exact ⟨by omega, hd.symm ▸ hi, by rwa [hd, hm]⟩
  have hflat : allPorts (F.net (F.piece a).val) = S.val.map fun p => toPort (F.port (F.elt a p.1) p.2) := by
    rw [F.net_eq, allPorts, Multiset.bind_map, piece, h.val, ← Multiset.map_coe, Multiset.bind_map]
    simp only [S, Finset.sigma, Multiset.sigma, Multiset.map_bind, Multiset.map_map,
      Finset.range_val, Function.comp_def, elt]
    rfl
  have hall : allPorts (F.net (F.piece a).val) = A.val.map fun m => toPort (F.slotPort a m) := by
    rw [hflat, ← hSA, Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    simp only [S, mem_val, mem_sigma, mem_range] at hp
    have := hp.2.trans_le (F.length_raw_le_three _)
    simp [slotPort, show (3 * p.1 + p.2) / 3 = p.1 by omega, show (3 * p.1 + p.2) % 3 = p.2 by omega]
  have hrank : (List.range (F.item.deg a)).map (F.reportCode a) =
      ((List.range (3 * F.par.Q)).filter fun m => decide (F.isLoose a m)).map (F.slotPort a) := by
    dsimp only [item, reportCode]
    exact (sum_rank_filter (3 * F.par.Q) (F.isLoose a) (F.slotPort a)).1
  have h1 : F.item.ports a = ((List.range (3 * F.par.Q)).filter fun m => decide (F.isLoose a m)).map
      fun m => toPort (F.slotPort a m) := by
    rw [Report.ports, List.map_congr_left (g := toPort ∘ F.reportCode a) fun _ _ => by simp [item, toPort],
      ← List.map_map, hrank, List.map_map]
    rfl
  rw [h1, loose, hall, Multiset.filter_map, ← Multiset.map_coe]
  refine congrArg (Multiset.map fun m => toPort (F.slotPort a m)) (Multiset.ext.2 fun m => ?_)
  rw [← Multiset.filter_coe]
  simp only [Multiset.count_filter, Function.comp_apply, ← toPort_mate, Multiset.mem_map,
    toPort_inj.eq_iff, A, Finset.filter_val, Finset.range_val, Multiset.mem_filter,
    Multiset.mem_range, isLoose, Multiset.range]
  by_cases h1 : F.isActive a m <;> by_cases h2 : ∃ m' < 3 * F.par.Q, F.isActive a m' ∧
      F.slotPort a m' = F.slotPort a m + 1 - 2 * (F.slotPort a m % 2) <;> simp [h1, h2]

private lemma surface_pieces (hS : SurfaceClaim) (hP : PiecesClaim) (x : ℕ → ℕ) :
    F.P.value F.h F.w x = ∑ᶠ G ∈ F.graphs x, weight (F.graphCounter G) ∧
      ∀ G ∈ F.graphs x, (allPorts (G.map F.ports)).Nodup ∧
        (∀ G' ≤ G, Paired (G'.map F.ports) → G' = 0) ∧
        (∀ V, F.P.Size F.h F.w V → 0 ≤ F.graphCounter G → G.card ≤ 2 ^ F.h * V) ∧
        ∃ H₀ : Finset (Finset ℕ),
          (∀ H : Multiset (Finset ℕ),
            ((∀ X ∈ H, F.par.Passes F.ports X) ∧ (H.bind Finset.val).map F.par.vert = G ∧
              Paired (outerVertex (inputLegs F.h x) ::ₘ
                (H.bind Finset.val).map (F.par.labelledPorts F.ports))) ↔ H = H₀.val) ∧
          (∀ X ∈ H₀, X.card ≤ F.par.Q) ∧
          2 ^ F.par.k * ∑ X ∈ H₀, (loose (X.val.map (F.par.labelledPorts F.ports))).card ≤
            2 * G.card + 2 ^ F.h * F.h * F.par.Q + 2 ^ F.par.k * (inputLegs F.h x).length := by
  obtain ⟨hval, hsurf⟩ := hS F.P F.h F.w (2 ^ F.h) x (by linarith [F.k_le]) F.fits.good F.fits.tight
  let enc (t : F.P.Placed F.h F.w) : ℕ := t.1 + 2 ^ F.h * F.tile.symm t.2
  have hdiv (t) : enc t / 2 ^ F.h = F.tile.symm t.2 := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt t.1.2, zero_add]
  have hmod (t) : enc t % 2 ^ F.h = t.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.1.2]
  have hinj : Function.Injective enc := fun t u h =>
    Prod.ext (Fin.ext (by rw [← hmod t, h, hmod u]))
      (F.tile.symm.injective (Fin.ext (by rw [← hdiv t, h, hdiv u])))
  have hports : F.ports ∘ enc = CountedTileSet.Placed.ports :=
    funext fun t => by simp [ports, hdiv, hmod, raw, CountedTileSet.Placed.ports]
  have hcnt (R : Multiset (F.P.Placed F.h F.w)) : F.graphCounter (R.map enc) = F.P.frameTotalCount R := by
    simp [graphCounter, CountedTileSet.frameTotalCount, Multiset.map_map, Function.comp_def, count, hdiv]
  have hpull (H : Multiset ℕ) (hH : ∀ v ∈ H, v / 2 ^ F.h < F.size) :
      ∃ R : Multiset (F.P.Placed F.h F.w), R.map enc = H :=
    ⟨H.pmap (fun v hv => (⟨v % 2 ^ F.h, Nat.mod_lt _ (by positivity)⟩, F.tile ⟨_, hv⟩)) hH,
      (Multiset.map_pmap ..).trans <| by
        simpa [enc, Nat.mod_add_div] using (Multiset.pmap_eq_map _ id _ _).trans H.map_id⟩
  have hbij : Set.BijOn (Multiset.map enc) (F.P.surfaces F.h F.w x) (F.graphs x) := by
    refine ⟨fun R hR => ⟨Multiset.forall_mem_map_iff.2 fun t _ => (hdiv t).symm ▸ Fin.is_lt _,
      by rwa [Multiset.map_map, hports]⟩, (Multiset.map_injective hinj).injOn, ?_⟩
    rintro G ⟨h1, h2⟩
    obtain ⟨R, rfl⟩ := hpull G h1
    exact ⟨R, by rwa [Multiset.map_map, hports] at h2, rfl⟩
  refine ⟨hval.trans (finsum_mem_eq_of_bijOn _ hbij fun R _ => by rw [hcnt]), fun G hG => ?_⟩
  obtain ⟨R, hR, rfl⟩ := hbij.surjOn hG
  obtain ⟨hnd, hhan, hclosed, hsize⟩ := hsurf R hR
  rw [← hports, ← Multiset.map_map] at hnd hhan
  have hclosed' (G' : Multiset ℕ) (hle : G' ≤ R.map enc) (hP : Paired (G'.map F.ports)) : G' = 0 := by
    obtain ⟨R', rfl⟩ := hpull G' fun v hv => hG.1 v (Multiset.mem_of_le hle hv)
    have hR' : R' ≤ R := Multiset.le_iff_count.2 fun t => by
      simpa [Multiset.count_map_eq_count' enc _ hinj] using Multiset.le_iff_count.1 hle (enc t)
    rw [Multiset.map_map, hports] at hP
    exact (congrArg (Multiset.map enc) (hclosed R' hR' hP)).trans (Multiset.map_zero enc)
  have hG_nodup : (R.map enc).Nodup := Multiset.nodup_iff_ne_cons_cons.2 fun v G₀ hEq => by
    rw [hEq] at hnd
    cases he : F.ports v with
    | nil => simpa using hclosed' {v} (by rw [hEq]; simp) (by simp [Paired, allPorts, he])
    | cons d _ =>
      simp only [Multiset.map_cons, allPorts_cons, Multiset.nodup_add, Multiset.disjoint_left] at hnd
      exact @hnd.2.2 d (by simp [he]) (by simp [he])
  have hOS : OnSurface F.ports ⟨R.map enc, hG_nodup⟩ (inputLegs F.h x) (2 ^ F.h * F.h) := by
    refine ⟨fun v _ => by simpa [ports, globalPorts] using F.length_raw_le_three (v / 2 ^ F.h),
      fun v _ l hmem => ?_, hnd, hG.2, hhan⟩
    obtain ⟨⟨⟨k, y⟩ | e, s⟩, -, hd⟩ := List.mem_map.1 hmem
    · dsimp only at hd
      split_ifs at hd <;> simp at hd
    · simp at hd
  have hlt : ∀ v ∈ (⟨R.map enc, hG_nodup⟩ : Finset ℕ), v < 2 ^ F.par.a := fun v hv => by
    simpa [par, pow_add, Nat.div_lt_iff_lt_mul] using
      (hG.1 v hv).trans_le (F.size_le.trans (Nat.pow_le_pow_right two_pos F.n_le))
  obtain ⟨H₀, huniq, hcard, hbound⟩ := hP _ _ F.par F.ports ⟨R.map enc, hG_nodup⟩ (inputLegs F.h x) _ hOS hlt
  exact ⟨hnd, hclosed', fun V hV hpos => by simpa using hsize V hV (hcnt R ▸ hpos),
    H₀, huniq, fun X hX => (hcard X hX).1, hbound⟩

lemma net_props {Y : Multiset ℕ} (hY : ∀ y ∈ Y, F.idx y < F.size) :
    (∀ ls, ((Multiset.ofList (outerVertex ls)).map (recode F.code) + allPorts (F.net Y)).map mate =
        (Multiset.ofList (outerVertex ls)).map (recode F.code) + allPorts (F.net Y) ↔
      Paired (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports))) ∧
    (∀ ls, Paired (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports)) →
      Paired (outerVertex ls ::ₘ (Y.map F.par.vert).map F.ports)) ∧
    ((allPorts ((Y.map F.par.vert).map F.ports)).Nodup → (allPorts (F.net Y)).Nodup) := by
  let used : Set ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ) :=
    {x | ∀ i e c, x = .inr (.inr (i, e), c) → (.inr e : (ℕ × ℕ) ⊕ F.P.Edge) ∈ F.words}
  have hcode_inj : Set.InjOn F.code used := by
    rintro (⟨i, k, y⟩ | ⟨⟨i, k, y⟩ | ⟨i, e⟩, a, b⟩) hx (⟨i', k', y'⟩ | ⟨⟨i', k', y'⟩ | ⟨i', e'⟩, a', b'⟩) - h <;>
      simp only [code, quad_inj] at h <;> first | omega | (solve | simp_all) | skip
    let _ : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
    have := (List.idxOf_inj (hx _ _ _ rfl)).1 h.2.2.1
    simp_all
  let g := Function.invFunOn F.code used
  have hinv {D : Multiset (Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ))} (hD : ∀ d ∈ D, d.1 ∈ used) :
      (D.map (recode F.code)).map (recode g) = D :=
    (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun d hd => by
      simp [recode, g, hcode_inj.leftInvOn_invFunOn (hD d hd)]).trans (Multiset.map_id D))
  have hmem_used : ∀ d ∈ allPorts (Y.map (F.par.labelledPorts F.ports)), d.1 ∈ used := by
    intro d hd i e c hEq
    obtain ⟨_, hv, hdv⟩ := mem_allPorts.1 hd
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hdv
    obtain ⟨⟨⟨k, y'⟩ | e', s⟩, hd₁, E⟩ := List.mem_map.1 (List.getElem_mem hj) <;> rw [← E] at hEq
    · dsimp only at hEq
      split_ifs at hEq <;> simp at hEq
    · simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hEq
      exact List.mem_flatMap.2 ⟨F.idx y, List.mem_range.2 (hY y hy),
        List.mem_map.2 ⟨(.inr e', s), hd₁, hEq.1.2 ▸ rfl⟩⟩
  have hnet : allPorts (F.net Y) = (allPorts (Y.map (F.par.labelledPorts F.ports))).map (recode F.code) :=
    allPorts_recode Y _ F.code
  have herase : allPorts ((Y.map F.par.vert).map F.ports) =
      (allPorts (Y.map (F.par.labelledPorts F.ports))).map (recode (Sum.map id Prod.fst)) := by
    rw [← allPorts_recode, Multiset.map_map]
    refine congrArg allPorts (Multiset.map_congr rfl fun y _ =>
      List.ext_getElem (by simp [Par.labelledPorts]) fun j _ _ => by
        simp [Par.labelledPorts, recode]
        exact Prod.ext (by cases ((F.ports (F.par.vert y))[j]).1 <;> rfl) rfl)
  have hmate {W W' : Type} (f : W → W') (D : Multiset (Port W)) :
      (D.map (recode f)).map mate = (D.map mate).map (recode f) :=
    (Multiset.map_map mate (recode f) D).trans (Multiset.map_map (recode f) mate D).symm
  refine ⟨fun ls => ?_, fun ls hP => ?_, fun hnd => ?_⟩
  · rw [hnet, ← Multiset.map_add, ← allPorts_cons, Paired, hmate]
    have hused : ∀ d ∈ allPorts (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports)), d.1 ∈ used := by
      intro d hd
      rcases Multiset.mem_add.1 (allPorts_cons .. ▸ hd) with hd | hd
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hd
        simp [used]
      · exact hmem_used d hd
    refine ⟨fun h => ?_, fun h => congrArg (Multiset.map (recode F.code)) h⟩
    have h' := congrArg (Multiset.map (recode g)) h
    rwa [hinv (D := (allPorts _).map mate) fun d hd =>
      (Multiset.mem_map.1 hd).elim fun d' ⟨hd', e⟩ => e ▸ hused d' hd', hinv hused] at h'
  · rw [Paired, allPorts_cons, herase]
    have h' := congrArg (Multiset.map (recode (Sum.map id Prod.fst))) hP
    rw [← hmate, allPorts_cons, Multiset.map_add] at h'
    simpa [outerVertex, Function.comp_def, recode] using h'
  · rw [herase] at hnd
    exact hnet.symm ▸ Multiset.Nodup.of_map (recode g) ((hinv hmem_used).symm ▸ Multiset.Nodup.of_map _ hnd)

lemma runs_char (x : ℕ → ℕ) (R : Finset ℕ) :
    F.system.systemCounterSum F.h x R = F.graphCounter (F.graph R) ∧
      (R ∈ F.system.runs F.h x ↔
        (∀ a ∈ R, F.Valid a) ∧ 0 ≤ F.graphCounter (F.graph R) ∧
        Paired (outerVertex (inputLegs F.h x) ::ₘ
          ((R.val.map F.piece).bind Finset.val).map (F.par.labelledPorts F.ports))) := by
  have hnode (u) : F.node.count F.h u = F.P.start := funext fun j => by
    simp only [Report.count, node]
    split_ifs with c
    · omega
    · exact (F.fits.start_zero j (not_lt.1 c)).symm
  have hitem (a) : F.item.count F.h a = ∑ y ∈ F.piece a, F.count (F.idx y) := funext fun j => by
    simp only [Report.count, item, Finset.sum_apply, Nat.cast_sum, ← sum_sub_distrib]
    split_ifs with c
    · exact sum_congr rfl fun _ _ => by omega
    · exact (sum_eq_zero fun y _ => by_contra fun h => c (F.count_ne h).2).symm
  have hsum : F.system.systemCounterSum F.h x R = F.graphCounter (F.graph R) := by
    simp only [System.systemCounterSum, system, hnode, hitem, graphCounter, graph, sum_const, card_range]
    congr 1
    simp only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def, idx,
      Multiset.map_bind, Multiset.bind_map, Multiset.sum_bind]
  refine ⟨hsum, ?_⟩
  rw [System.runs, Set.mem_setOf_eq, hsum]
  simp only [system, decide_eq_true_eq]
  refine and_congr_right fun hV => and_congr_right fun _ => ?_
  have hY : ∀ y ∈ (R.val.map F.piece).bind Finset.val, F.idx y < F.size := fun y hy => by
    obtain ⟨a, ha, hy⟩ : ∃ a ∈ R, y ∈ F.piece a := by simpa using hy
    exact (hV a ha).2.2.2.1 y hy
  have houter : allPorts ((Multiset.range (2 ^ F.h)).map fun i => F.node.ports (input F.h x i)) =
      (Multiset.ofList (outerVertex (inputLegs F.h x))).map (recode F.code) := by
    simp only [outerVertex, inputLegs, ← Multiset.map_coe, Multiset.coe_reverse, ← Multiset.coe_bind,
      Multiset.map_bind, Multiset.map_map, allPorts, Multiset.bind_map, Report.ports]
    refine Multiset.bind_congr fun i hi => Multiset.map_congr rfl fun k _ => ?_
    have hmod : input F.h x i % 2 ^ F.h = i := by
      rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by simp) _)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Multiset.mem_range.1 hi)]
    simp [node, hmod, recode, code]
  have hinner : ∀ R' : Finset ℕ, (∀ a ∈ R', F.Valid a) → ∃ B, B.map mate = B ∧
      allPorts (F.net ((R'.val.map F.piece).bind Finset.val)) =
        allPorts (R'.val.map F.item.ports) + B := fun R' => by
    induction R' using Finset.cons_induction with
    | empty => exact fun _ => ⟨0, rfl, rfl⟩
    | cons a R' ha ih =>
      intro hV'
      rw [Finset.forall_mem_cons] at hV'
      obtain ⟨B, hB, e⟩ := ih hV'.2
      obtain ⟨B', hB', e'⟩ := exists_inner hV'.1.2.2.2.2
      refine ⟨B + B', by rw [Multiset.map_add, hB, hB'], ?_⟩
      simp only [Finset.cons_val, Multiset.map_cons, Multiset.cons_bind, net, Multiset.map_add,
        allPorts_add, allPorts_cons]
      rw [← net, ← net, e, e', F.item_ports_eq hV'.1.1]
      abel
  obtain ⟨B, hB, hsplit⟩ := hinner R hV
  rw [← (F.net_props hY).1 (inputLegs F.h x), Paired, allPorts_add, houter, hsplit, ← add_assoc]
  conv_rhs => rw [Multiset.map_add, hB]
  exact (add_left_inj B).symm

private lemma graph_mem_of_run {x : ℕ → ℕ} {R : Finset ℕ} (hR : R ∈ F.system.runs F.h x) :
    F.graph R ∈ F.graphs x ∧ ∀ y ∈ (R.val.map F.piece).bind Finset.val, F.idx y < F.size := by
  obtain ⟨hValid, _, hPaired⟩ := (F.runs_char x R).2.1 hR
  have hY : ∀ y ∈ (R.val.map F.piece).bind Finset.val, F.idx y < F.size := fun y hy => by
    obtain ⟨a, ha, hy⟩ : ∃ a ∈ R, y ∈ F.piece a := by simpa using hy
    exact (hValid a ha).2.2.2.1 y hy
  exact ⟨⟨Multiset.forall_mem_map_iff.2 hY, (F.net_props hY).2.1 _ hPaired⟩, hY⟩

theorem system_value_eq (hS : SurfaceClaim) (hP : PiecesClaim) (x : ℕ → ℕ) :
    F.system.value F.h x = F.P.value F.h F.w x := by
  obtain ⟨hval, hsp⟩ := F.surface_pieces hS hP x
  let S : Set (Multiset ℕ) := {G ∈ F.graphs x | 0 ≤ F.graphCounter G}
  have hbij : Set.BijOn F.graph (F.system.runs F.h x) S := by
    refine ⟨fun R hR => ⟨(F.graph_mem_of_run hR).1, ((F.runs_char x R).2.1 hR).2.1⟩, ?_, ?_⟩
    · suffices ∀ R₁ ∈ F.system.runs F.h x, ∀ R₂ ∈ F.system.runs F.h x, F.graph R₁ = F.graph R₂ → R₁ ⊆ R₂ from
        fun R₁ h₁ R₂ h₂ e => (this R₁ h₁ R₂ h₂ e).antisymm (this R₂ h₂ R₁ h₁ e.symm)
      intro R₁ hR₁ R₂ hR₂ hEq a ha
      obtain ⟨_, _, _, H₀, huniq, _⟩ := hsp _ (F.graph_mem_of_run hR₁).1
      obtain ⟨hV₁, _, hP₁⟩ := (F.runs_char x R₁).2.1 hR₁
      obtain ⟨hV₂, _, hP₂⟩ := (F.runs_char x R₂).2.1 hR₂
      have hm₁ := (huniq _).1 ⟨Multiset.forall_mem_map_iff.2 fun b hb => (hV₁ b hb).2.1, rfl, hP₁⟩
      have hm₂ := (huniq _).1 ⟨Multiset.forall_mem_map_iff.2 fun b hb => (hV₂ b hb).2.1, hEq.symm, hP₂⟩
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 (hm₂.symm ▸ hm₁ ▸ Multiset.mem_map_of_mem _ ha)
      exact (hV₂ b hb).1.inj (hV₁ a ha).1 e ▸ hb
    · intro G ⟨hG, hpos⟩
      obtain ⟨hnd, _, _, H₀, huniq, hcard, _⟩ := hsp G hG
      obtain ⟨hPasses, hVert, hPaired⟩ := (huniq H₀.val).2 rfl
      have hQ_lt : F.par.Q < 2 ^ F.h ^ 4 := Nat.pow_lt_pow_right one_lt_two
        ((show 69 * (F.k + 2) < F.h by linarith [F.k_le]).trans_le (Nat.le_self_pow (by decide) F.h))
      have hmem_im : (H₀ : Set (Finset ℕ)) ⊆ F.piece '' {a | F.Valid a} := fun X hX => by
        obtain ⟨a, hc, hp⟩ := exists_code hQ_lt (hcard X hX) fun y hy => ((hPasses X hX).lt y hy).trans_le
          (Nat.pow_le_pow_right two_pos (by linarith [F.hb_le, F.sq_le.2]))
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hX
        have hG_split : G = X.val.map F.par.vert + (s.bind Finset.val).map F.par.vert := by
          rw [← hVert, hs, Multiset.cons_bind, Multiset.map_add]
        have hX_idx : ∀ y ∈ X, F.idx y < F.size := fun y hy =>
          hG.1 _ (hG_split ▸ Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hy)))
        have hX_nd : (allPorts ((X.val.map F.par.vert).map F.ports)).Nodup := Multiset.nodup_of_le
          (hG_split ▸ by rw [Multiset.map_add, allPorts_add]; exact Multiset.le_add_right _ _) hnd
        exact ⟨a, ⟨hc, show F.Sound (decode _ _ a) from hp.symm ▸
          ⟨hPasses X hX, hcard X hX, hX_idx, (F.net_props hX_idx).2.2 hX_nd⟩⟩, hp⟩
      obtain ⟨R, hR, rfl⟩ := Finset.subset_set_image_iff.1 hmem_im
      rw [Finset.image_val_of_injOn (f := F.piece) fun a ha b hb e => (hR ha).1.inj (hR hb).1 e]
        at hVert hPaired
      change F.graph R = G at hVert
      exact ⟨R, (F.runs_char x R).2.2 ⟨fun a ha => hR ha, hVert ▸ hpos, hPaired⟩, hVert⟩
  rw [System.value, hval, finsum_mem_eq_of_bijOn (g := fun G => weight (F.graphCounter G)) F.graph hbij
    fun R _ => by rw [(F.runs_char x R).1]]
  refine finsum_congr fun G => ?_
  by_cases hG : G ∈ F.graphs x <;> by_cases hpos : 0 ≤ F.graphCounter G <;> simp [S, hG, hpos, weight]

theorem system_small (hS : SurfaceClaim) (hP : PiecesClaim) {V V' : ℕ}
    (hV : F.P.Size F.h F.w (2 ^ F.k * V)) (h : 2 * (2 * V + F.h * F.par.Q + F.h ^ 3) ≤ V')
    (x : ℕ → ℕ) : F.system.Small F.h V' x := by
  intro R hR
  obtain ⟨hvalid, hpos, hpairedY⟩ := (F.runs_char x R).2.1 hR
  obtain ⟨hG_mem, hY⟩ := F.graph_mem_of_run hR
  obtain ⟨hGnd, hClosed, hGsize, H₀, hH₀_char, _, hH₀_bound⟩ := (F.surface_pieces hS hP x).2 _ hG_mem
  have hdeg_eq (a) (ha : a ∈ R) : F.item.deg a = (loose (F.net (F.piece a).val)).card := by
    simpa [Report.ports] using congrArg Multiset.card (F.item_ports_eq (hvalid a ha).1)
  have hdeg_pos (a) (ha : a ∈ R) : 0 < F.item.deg a := by
    by_contra h0
    have hsound := (hvalid a ha).2
    obtain ⟨B, hB, eB⟩ := exists_inner hsound.2.2.2
    have h0' : loose (F.net (F.piece a).val) = 0 :=
      Multiset.card_eq_zero.1 (hdeg_eq a ha ▸ Nat.eq_zero_of_not_pos h0)
    rw [h0', zero_add] at eB
    have hp := (F.net_props hsound.2.2.1).2.1 []
      (((F.net_props hsound.2.2.1).1 []).1 (by simpa [outerVertex, eB] using hB))
    exact hsound.1.nonempty.ne_empty (by
      simpa using hClosed _ (Multiset.map_le_map (Multiset.le_bind _ (Multiset.mem_map_of_mem _ ha)))
        (by simpa [Paired, outerVertex] using hp))
  constructor
  · intro a₁ ha₁ a₂ ha₂ hkey
    by_contra hne
    have hkey_mem (a) (ha : a ∈ R) : toPort (F.reportCode a 0) ∈ allPorts (F.net (F.piece a).val) := by
      have h : toPort (F.reportCode a 0) ∈ loose (F.net (F.piece a).val) := by
        rw [← F.item_ports_eq (hvalid a ha).1, Multiset.mem_coe, Report.ports, List.mem_map]
        exact ⟨0, List.mem_range.2 (hdeg_pos a ha), by simp [item, toPort]⟩
      exact (by simpa [loose] using h : _ ∧ _).1
    obtain ⟨t₁, ht₁⟩ := Multiset.exists_cons_of_mem (show a₁ ∈ R.val from ha₁)
    obtain ⟨t₂, ht₂⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.1 (ht₁ ▸ show a₂ ∈ R.val from ha₂)).resolve_left (Ne.symm hne))
    have hall_le : allPorts (F.net (F.piece a₁).val) + allPorts (F.net (F.piece a₂).val) ≤
        allPorts (F.net ((R.val.map F.piece).bind Finset.val)) := by
      rw [ht₁, ht₂]
      simp only [Multiset.map_cons, Multiset.cons_bind, net, Multiset.map_add, allPorts_add, ← add_assoc]
      exact Multiset.le_add_right _ _
    dsimp only [system] at hkey
    exact Multiset.disjoint_left.1
      (Multiset.nodup_add.1 (Multiset.nodup_of_le hall_le ((F.net_props hY).2.2 hGnd))).2.2
      (hkey_mem a₁ ha₁) (hkey.symm ▸ hkey_mem a₂ ha₂)
  · have hH_eq : R.val.map F.piece = H₀.val :=
      (hH₀_char _).1 ⟨Multiset.forall_mem_map_iff.2 fun a ha => (hvalid a ha).2.1, rfl, hpairedY⟩
    have hloose_le (X : Finset ℕ) :
        (loose (F.net X.val)).card ≤ (loose (X.val.map (F.par.labelledPorts F.ports))).card := by
      let P := allPorts (X.val.map (F.par.labelledPorts F.ports))
      simp only [loose, net, allPorts_recode X.val _ F.code, Multiset.filter_map, Multiset.card_map]
      convert Multiset.card_le_card (Multiset.monotone_filter_right P
        (show ∀ d, mate (recode F.code d) ∉ P.map (recode F.code) → mate d ∉ P from
          fun d hd hmem => hd (Multiset.mem_map_of_mem (recode F.code) hmem)))
    have hsum_le : ∑ a ∈ R, F.item.deg a ≤ ∑ X ∈ H₀, (loose (X.val.map (F.par.labelledPorts F.ports))).card := by
      refine (sum_le_sum fun a ha => hdeg_eq a ha ▸ hloose_le _).trans_eq ?_
      simp only [Finset.sum_eq_multiset_sum, ← hH_eq, Multiset.map_map]
      rfl
    have h1 : 2 ^ F.k * ∑ a ∈ R, F.item.deg a ≤
        2 * (F.graph R).card + 2 ^ F.h * F.h * F.par.Q + 2 ^ F.k * (2 ^ F.h * F.h ^ 3) := by
      simpa [inputLegs, List.length_flatMap, par] using (Nat.mul_le_mul_left (2 ^ F.k) hsum_le).trans hH₀_bound
    have h2 := hGsize (2 ^ F.k * V) hV hpos
    have h3 : ∑ a ∈ R, F.item.deg a ≤ 2 ^ F.h * (2 * V + F.h * F.par.Q + F.h ^ 3) :=
      Nat.le_of_mul_le_mul_left
        (by linarith [Nat.le_mul_of_pos_left (2 ^ F.h * F.h * F.par.Q) (Nat.two_pow_pos F.k)])
        (Nat.two_pow_pos F.k)
    calc ∑ a ∈ R, (F.item.deg a + 1) ≤ ∑ a ∈ R, 2 * F.item.deg a :=
          sum_le_sum fun a ha => by linarith [hdeg_pos a ha]
      _ = 2 * ∑ a ∈ R, F.item.deg a := (mul_sum ..).symm
      _ ≤ 2 ^ F.h * V' := by linarith [Nat.mul_le_mul_left (2 ^ F.h) h]

end Framed

end GaussianFoundations.Seed.Narrow
