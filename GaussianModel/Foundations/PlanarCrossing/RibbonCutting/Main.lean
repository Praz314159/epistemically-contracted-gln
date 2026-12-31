import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.System
import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division Circ Framed

/-! ### First-order characterization of `Framed.Sound` -/

lemma Framed.sound_iff (F : Framed) (X : Finset ℕ) :
    F.Sound X ↔ 0 < ∑ _y ∈ X, 1 ∧ ∑ _y ∈ X, 1 ≤ F.par.Q ∧
      (∀ y ∈ X, ∀ j < F.len y, ∀ y' ∈ X, ∀ j' < F.len y', F.port y j = F.port y' j' → y = y' ∧ j = j') ∧
      (∀ y ∈ X, F.idx y < F.size) ∧ (∀ y ∈ X, y < 2 ^ (F.par.hb * 5)) ∧
      (∀ y ∈ X, ∀ j < 3, F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 →
        fld F.par.hb y j = fld F.par.hb y 3) ∧
      (∀ y ∈ X, F.par.own y 0 % 2 ^ F.par.a = F.par.vert y) ∧
      (∀ y ∈ X, ∀ t < F.par.s, Step (2 ^ F.par.k) (2 ^ F.par.a) X F.par.own F.par.nb t y) ∧
      (∀ y ∈ X, ∀ t ≤ F.par.s, ∃ y' ∈ X, F.par.vert y' = F.par.own y t % 2 ^ F.par.a) ∧
      (∀ y ∈ X, F.par.own y F.par.s < 2 ^ F.par.a) ∧
      ∀ y ∈ X, ∀ y' ∈ X, F.par.own y' F.par.s = F.par.own y F.par.s := by
  have hnodup : (allPorts (F.net X.val)).Nodup ↔
      ∀ y ∈ X, ∀ j < F.len y, ∀ y' ∈ X, ∀ j' < F.len y', F.port y j = F.port y' j' → y = y' ∧ j = j' := by
    have hall : allPorts (F.net X.val) =
        (X.sigma fun y => range (F.len y)).val.map fun p => toPort (F.port p.1 p.2) := by
      simp only [F.net_eq, allPorts, Multiset.bind_map, Finset.sigma, Multiset.sigma,
        Multiset.map_bind, Multiset.map_map, Finset.range_val]
      rfl
    rw [hall, Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
    simp only [mem_val, mem_sigma, mem_range, toPort_inj.eq_iff, Sigma.forall, Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨fun h y a j b y' a' j' b' => h y j ⟨a, b⟩ y' j' ⟨a', b'⟩,
      fun h y j a y' j' b => h y a.1 j a.2 y' b.1 j' b.2⟩
  have hidle (y j : ℕ) : (∀ e b, (F.ports (F.par.vert y))[j]? ≠ some (.inr e, b)) ↔
      F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 := by
    simp only [Framed.ports, globalPorts, List.getElem?_map, Framed.kind, Framed.place, Framed.idx]
    rcases e : (F.raw (F.par.vert y / 2 ^ F.h))[j]? with _ | ⟨⟨k, c⟩ | e', s⟩
    · exact by simpa using Nat.pow_pos (by linarith [F.k_le] : 0 < F.h)
    · have hc := (F.lt_numLegs_of_mem_raw (List.mem_of_getElem? e)).2
      simp only [Option.map_some, Option.elim, Sum.elim_inl, hc, true_and]
      split_ifs with hk _
      · simp [hk]
      all_goals exact iff_of_false (fun h => h _ _ rfl) hk
    · simp only [Option.map_some, Option.elim, Sum.elim_inr]
      exact iff_of_false (fun h => h _ _ rfl) (by omega)
  simp only [Framed.Sound, ← card_eq_sum_ones, card_pos, hnodup, ← hidle]
  exact ⟨fun ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k⟩ => ⟨a, i, k, j, b, c, d, e, f, g, h⟩,
    fun ⟨a, i, k, j, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k⟩⟩

private lemma step_iff {g N X own nb s} : (∀ x ∈ X, ∀ t < s, Step g N X own nb t x) ↔
    ∀ x ∈ X, ∀ t < s,
      own x t / N = mass g N X own nb t (own x t % N) ∧ ∃ y ∈ X, ∃ j < 4,
        Choice g N X own nb t x (if j < 3 then nb y j t else own x t) ∧
        own x (t + 1) % N = (if j < 3 then nb y j t else own x t) % N ∧ ∀ y' ∈ X, ∀ j' < 4,
          Choice g N X own nb t x (if j' < 3 then nb y' j' t else own x t) →
          (if j' < 3 then nb y' j' t else own x t) ≤ if j < 3 then nb y j t else own x t := by
  refine forall₂_congr fun x hx => forall₂_congr fun t _ => and_congr_right' ?_
  have key (B) (h : Choice g N X own nb t x B) : ∃ y ∈ X, ∃ j < 4, (if j < 3 then nb y j t else own x t) = B := by
    rcases h with rfl | h
    · exact ⟨x, hx, 3, by simp⟩
    by_contra! c
    rw [show pull N X own nb t (own x t % N) B = 0 from sum_eq_zero fun y hy =>
      ite_eq_right_iff.2 fun _ => sum_eq_zero fun j hj => by grind] at h
    simpa using sum_eq_zero_iff.1 (Nat.le_zero.1 h) x hx
  refine ⟨fun ⟨B, a, b, c⟩ => ?_, fun ⟨y, _, j, _, a, b, c⟩ => ⟨_, a, b, fun B h => ?_⟩⟩
  · obtain ⟨y, hy, j, hj, rfl⟩ := key B a
    exact ⟨y, hy, j, hj, a, b, fun _ _ _ _ => c _⟩
  · obtain ⟨y, hy, j, hj, rfl⟩ := key B h
    exact c y hy j hj h

/-! ### Polynomial-size circuit computability -/

private lemma toNat_le {z : ℤ} {h : ℕ} (H : |z| ≤ 2 ^ h) : z.toNat ≤ 2 ^ h ∧ (-z).toNat ≤ 2 ^ h := by
  simpa using abs_le'.1 H

section Circuits

variable {D : ℕ} {S : ℕ → Framed}
variable (hw : ∀ i, (S i).w ≤ (S i).h ^ D) (hQ : ∀ i, (S i).par.Q ≤ (S i).h ^ D)
variable {Ω : Type} [Ctx Ω] {P : Ω → ℕ} {a b c d : Ω → ℕ}

lemma easy_fld (hc : Easy c) (ha : Easy a) (hb : Easy b) : Easy fun ω => fld (c ω) (a ω) (b ω) :=
  (ha.div_two_pow (hc.mul hb)).mod_two_pow hc

lemma easy_pair (ha : Easy a) (hb : Easy b) : Easy fun ω => Nat.pair (a ω) (b ω) := by
  unfold Nat.pair
  easy

lemma easy_quad (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Easy fun ω => quad (a ω) (b ω) (c ω) (d ω) := easy_pair (easy_pair ha hb) (easy_pair hc hd)

variable (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P)
include hP

private lemma short_k : Short fun ω => (S (P ω)).par.k :=
  hP.short (fun i => (S i).par.k) 1 fun i => (show (S i).k ≤ (S i).h by linarith [(S i).k_le]).trans (pow_one _).ge
private lemma short_a : Short fun ω => (S (P ω)).par.a := hP.short_h.add hP.short_h
private lemma short_s : Short fun ω => (S (P ω)).par.s := (Short.const 17).mul ((short_k hP).add (.const 2))
private lemma short_d : Short fun ω => (S (P ω)).par.d :=
  ((short_a hP).add ((Short.const 69).mul ((short_k hP).add (.const 2)))).add (.const 1)
private lemma short_hb : Short fun ω => (S (P ω)).par.hb := (short_d hP).mul ((short_s hP).add (.const 1))

private lemma easy_vert (ha : Easy a) : Easy fun ω => (S (P ω)).par.vert (a ω) :=
  easy_fld (short_hb hP).easy ha (.const 4)
private lemma easy_nb (ha : Easy a) (hb : Easy b) (hc : Easy c) :
    Easy fun ω => (S (P ω)).par.nb (a ω) (b ω) (c ω) :=
  easy_fld (short_d hP).easy (easy_fld (short_hb hP).easy ha hb) hc
private lemma easy_own (ha : Easy a) (hb : Easy b) : Easy fun ω => (S (P ω)).par.own (a ω) (b ω) :=
  easy_nb hP ha (.const 3) hb
lemma easy_idx (ha : Easy a) : Easy fun ω => (S (P ω)).idx (a ω) :=
  (easy_vert hP ha).div_two_pow hP.short_h.easy
private lemma easy_elt (ha : Easy a) (hb : Easy b) : Easy fun ω => (S (P ω)).elt (a ω) (b ω) :=
  easy_fld (hP.short_h.pow 4).easy ha (hb.add (.const 1))
private lemma easy_size : Easy fun ω => (S (P ω)).size :=
  hP.easy (fun i => (S i).size) 1 fun i =>
    (S i).size_le.trans (by simpa using Nat.pow_le_pow_right two_pos (S i).n_le)

lemma easy_table (T : Framed → ℕ → ℕ → ℕ) (h1 : ∀ F : Framed, ∀ i j, T F i j ≤ 2 ^ F.h * 4)
    (h0 : ∀ (F : Framed) i j, (F.raw i).length ≤ j → T F i j = 0) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => T (S (P ω)) (a ω) (b ω) := by
  refine hP.table (fun i => T (S i)) 2 (fun i x j => (h1 _ x j).trans ?_) (fun i x j h => ?_) ha hb <;>
    have := (S i).sq_le
  · exact (pow_add 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  · have h := not_le.1 (mt (h0 _ x j) h)
    refine ⟨lt_of_lt_of_le ?_ (S i).size_le, by linarith [(S i).length_raw_le_three x]⟩
    by_contra c
    simp [Framed.raw, c] at h

lemma easy_place (ha : Easy a) (hb : Easy b) : Easy fun ω => (S (P ω)).place (a ω) (b ω) :=
  easy_table hP Framed.place (fun F i j => by linarith [(F.place_le i j).1, F.legs])
    (fun F i j h => by simp [Framed.place, h]) ha hb

lemma easy_kind (ha : Easy a) (hb : Easy b) : Easy fun ω => (S (P ω)).kind (a ω) (b ω) :=
  easy_table hP Framed.kind (fun F i j => by linarith [(F.place_le i j).2, F.h.two_pow_pos])
    (fun F i j h => by simp [Framed.kind, h]) ha hb

lemma short_len (ha : Easy a) : Short fun ω => (S (P ω)).len (a ω) := by
  have : Easy fun ω => (S (P ω)).len (a ω) := easy_table hP (fun F i j => (F.raw i).length - j)
    (fun F i j => (Nat.sub_le ..).trans (by linarith [F.length_raw_le_three i, F.h.two_pow_pos]))
    (fun _ _ _ h => Nat.sub_eq_zero_of_le h) (easy_idx hP ha) (.const 0)
  have : Short fun ω => min ((S (P ω)).len (a ω)) 3 := by easy
  simpa [Framed.len, Framed.length_raw_le_three] using this

include hw in
lemma easy_port (ha : Easy a) (hb : Easy b) : Easy fun ω => (S (P ω)).port (a ω) (b ω) := by
  have hsw : Short fun ω => (S (P ω)).w := hP.short (fun i => (S i).w) D hw
  unfold Framed.port codeOf wordOf sideOf
  easy [hsw, short_hb, easy_fld, easy_place, easy_kind, easy_idx, easy_vert, easy_pair, easy_quad]

private lemma easy_start {s : ℤ} (hs : |s| = 1) (hb : Easy b) :
    Easy fun ω => (s * (S (P ω)).P.start (b ω)).toNat := by
  refine hP.table (fun i x j => if x = 0 then (s * (S i).P.start j).toNat else 0) 1
    (fun i x j => ?_) (fun i x j h => ?_) (.const 0) hb <;> rw [pow_one]
  · split_ifs
    · exact (toNat_le (by simpa [hs] using (S i).fits.start_le j)).1
    · simp
  · obtain ⟨rfl, h⟩ := ite_ne_right_iff.1 h
    exact ⟨by positivity, le_of_not_ge fun c => h (by simp [(S i).fits.start_zero j c])⟩

section WithQ

include hQ

private lemma short_Q : Short fun ω => (S (P ω)).par.Q := hP.short (fun i => (S i).par.Q) D hQ

private lemma test_isCode (ha : Easy a) : Test fun ω => IsCode ((S (P ω)).h ^ 4) (S (P ω)).par.Q (a ω) := by
  unfold IsCode
  easy [short_Q hQ, easy_fld]

private lemma forall_piece {R : Ω → ℕ → Prop} (ha : Easy a)
    (H : Test fun x : Ω × ℕ => R x.1 ((S (P x.1)).elt (a x.1) x.2)) :
    Test fun ω => ∀ y, y ∈ (S (P ω)).piece (a ω) → R ω y := by
  simp only [Framed.piece, forall_decode]
  unfold Framed.elt at H
  easy [easy_fld, short_Q hQ, test_isCode hQ]

private lemma exists_piece {R : Ω → ℕ → Prop} (ha : Easy a)
    (H : Test fun x : Ω × ℕ => R x.1 ((S (P x.1)).elt (a x.1) x.2)) :
    Test fun ω => ∃ y, y ∈ (S (P ω)).piece (a ω) ∧ R ω y :=
  (forall_piece (R := fun ω y => ¬ R ω y) hQ hP ha H.not).not.congr (by simp)

private lemma sum_piece {f : Ω → ℕ → ℕ} (ha : Easy a)
    (H : Easy fun x : Ω × ℕ => f x.1 ((S (P x.1)).elt (a x.1) x.2)) :
    Easy fun ω => ∑ y ∈ (S (P ω)).piece (a ω), f ω y := by
  simp only [Framed.piece, sum_decode]
  unfold Framed.elt at H
  easy [easy_fld, short_Q hQ, test_isCode hQ]

private lemma easy_item_count {s : ℤ} (hs : |s| = 1) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => ∑ y ∈ (S (P ω)).piece (a ω), (s * (S (P ω)).count ((S (P ω)).idx y) (b ω)).toNat := by
  refine sum_piece hQ hP ha ?_
  have hi : Easy fun x : Ω × ℕ => (S (P x.1)).idx ((S (P x.1)).elt (a x.1) x.2) := by
    easy [easy_idx, easy_elt]
  refine (hP.weaken Proj.fst).table (fun i x j => (s * (S i).count x j).toNat) 1
    (fun i x j => ?_) (fun i x j h => ?_) hi (hb.weaken .fst) <;> rw [pow_one]
  · exact (toNat_le (by simpa [hs] using (S i).count_le x j)).1
  · have ⟨hx, hj⟩ := (S i).count_ne (i := x) (j := j) (fun c => h (by simp [c]))
    exact ⟨hx, hj.le⟩

attribute [local irreducible] Framed.port Framed.len Framed.elt Framed.piece Framed.idx
  Framed.place Framed.kind fld Par.own Par.nb Par.vert mass pull Choice IsCode

include hw in
lemma test_isLoose (ha : Easy a) (hb : Easy b) : Test fun ω => (S (P ω)).isLoose (a ω) (b ω) := by
  unfold Framed.isLoose Framed.isActive Framed.slotPort
  easy [short_Q hQ, easy_fld, easy_elt, short_len, easy_port hw]

attribute [local irreducible] Framed.isLoose

include hw in
lemma easy_reportCode (ha : Easy a) (hb : Easy b) : Easy fun ω => (S (P ω)).reportCode (a ω) (b ω) := by
  unfold Framed.reportCode Framed.slotPort
  easy [short_Q hQ, easy_fld, easy_elt, test_isLoose hw hQ, easy_port hw]

private lemma easy_mass (ha : Easy a) (hb : Easy b) (hc : Easy c) :
    Easy fun ω => mass (2 ^ (S (P ω)).par.k) (2 ^ (S (P ω)).par.a) ((S (P ω)).piece (a ω))
      (S (P ω)).par.own (S (P ω)).par.nb (b ω) (c ω) := by
  unfold mass
  easy [sum_piece hQ, easy_elt, easy_own, easy_nb, short_k, short_a]

private lemma test_choice (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Test fun ω => Choice (2 ^ (S (P ω)).par.k) (2 ^ (S (P ω)).par.a) ((S (P ω)).piece (a ω))
      (S (P ω)).par.own (S (P ω)).par.nb (b ω) (c ω) (d ω) := by
  unfold Choice pull
  easy [easy_mass hQ, sum_piece hQ, easy_elt, easy_own, easy_nb, short_k, short_a]

set_option maxHeartbeats 1000000 in
private lemma test_step (ha : Easy a) :
    Test fun ω => ∀ y ∈ (S (P ω)).piece (a ω), ∀ t < (S (P ω)).par.s,
      Step (2 ^ (S (P ω)).par.k) (2 ^ (S (P ω)).par.a) ((S (P ω)).piece (a ω))
        (S (P ω)).par.own (S (P ω)).par.nb t y := by
  simp only [step_iff]
  easy [forall_piece hQ, exists_piece hQ, easy_elt, easy_mass hQ, test_choice hQ,
    easy_own, easy_nb, short_s, short_a]

include hw in
set_option maxHeartbeats 1000000 in
lemma test_valid (ha : Easy a) : Test fun ω => (S (P ω)).Valid (a ω) := by
  unfold Framed.Valid
  simp only [Framed.sound_iff]
  easy [test_isCode hQ, test_step hQ, forall_piece hQ, exists_piece hQ, sum_piece hQ, easy_elt, easy_own,
    easy_vert, easy_idx, easy_size, easy_kind, easy_place, easy_port hw, short_len, easy_fld,
    short_s, short_a, short_Q hQ, short_hb]

end WithQ

end Circuits

private lemma reportCode_lt (F : Framed) (a r : ℕ) : F.reportCode a r < 2 ^ F.h ^ 4 := by
  obtain ⟨hmap, hzero⟩ := sum_rank_filter (3 * F.par.Q) (F.isLoose a) (F.slotPort a)
  by_cases hr : r < ((range (3 * F.par.Q)).filter (F.isLoose a)).card
  · have hmem : F.reportCode a r ∈ ((List.range (3 * F.par.Q)).filter fun m =>
        decide (F.isLoose a m)).map (F.slotPort a) :=
      hmap ▸ List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩
    obtain ⟨m, -, hm⟩ := List.mem_map.1 hmem
    exact hm ▸ F.port_lt _ _
  · rw [Framed.reportCode, hzero r (not_lt.1 hr)]
    exact Nat.two_pow_pos _

private lemma fits_seq {D : ℕ} (S : ℕ → Framed) (V : ℕ → ℕ)
    (hw : ∀ i, (S i).w ≤ (S i).h ^ D) (hQ : ∀ i, (S i).par.Q ≤ (S i).h ^ D)
    (hV1 : ∀ i, 3 * (S i).par.Q ≤ V i) (hV2 : ∀ i, (S i).h ^ 3 ≤ V i) :
    ∀ᶠ K in atTop, ∀ i, (S i).system.Fits (S i).h (S i).n K (V i) := by
  have E := eventually_fast (fun i => (S i).h) (fun i => (S i).n) fun i => (S i).two_le
  filter_upwards [eventually_ge_atTop (D + 5),
    E (fun i a _ _ => ((S i).system.valid a).toNat) fun Ω _ P a _ _ hP ha _ _ => by
      dsimp only [Framed.system]
      exact (Short.toNat (Test.decide (test_valid hw hQ hP ha))).easy,
    E (fun i a _ _ => (S i).system.key a) fun Ω _ P a _ _ hP ha _ _ => by
      dsimp only [Framed.system]
      exact easy_reportCode hw hQ hP ha (.const 0),
    E (fun i a _ _ => (S i).item.deg a) fun Ω _ P a _ _ hP ha _ _ => by
      dsimp only [Framed.item]
      easy [short_Q hQ, test_isLoose hw hQ],
    E (fun i a j _ => (S i).item.word a j) fun Ω _ P a b _ hP ha hb _ =>
      (easy_reportCode hw hQ hP ha hb).div (.const 2),
    E (fun i a j _ => ((S i).item.side a j).toNat) fun Ω _ P a b _ hP ha hb _ => by
      dsimp only [Framed.item]
      exact (Short.toNat (Test.eq ((easy_reportCode hw hQ hP ha hb).mod (.const 2)) (.const 1)).decide).easy,
    E (fun i a j _ => (S i).item.plus a j) fun Ω _ P a b _ hP ha hb _ =>
      (easy_item_count hQ hP (s := 1) (by norm_num) ha hb).congr fun _ => by simp [Framed.item],
    E (fun i a j _ => (S i).item.minus a j) fun Ω _ P a b _ hP ha hb _ =>
      (easy_item_count hQ hP (s := -1) (by norm_num) ha hb).congr fun _ => by simp [Framed.item],
    E (fun i a _ _ => (S i).node.deg a) fun Ω _ P _ _ _ hP _ _ _ => ((hP.short_h).pow 3).easy,
    E (fun i a j _ => (S i).node.word a j) fun Ω _ P a b _ hP ha hb _ =>
      easy_quad (.const 0) (ha.mod_two_pow hP.short_h.easy) hb (Short.toNat (Test.testBit ha hb)).easy,
    E (fun i a j _ => ((S i).node.side a j).toNat) fun Ω _ P _ _ _ _ _ _ _ => .const 0,
    E (fun i a j _ => (S i).node.plus a j) fun Ω _ P _ b _ hP _ hb _ =>
      (easy_start (S := S) hP (s := 1) (by norm_num) hb).congr fun _ => by simp [Framed.node],
    E (fun i a j _ => (S i).node.minus a j) fun Ω _ P _ b _ hP _ hb _ =>
      (easy_start (S := S) hP (s := -1) (by norm_num) hb).congr fun _ => by simp [Framed.node]]
    with K hK v k i1 i2 i3 i4 i5 n1 n2 n3 n4 n5 i
  set F := S i
  obtain ⟨h1, h2⟩ := F.sq_le
  have h8 : 20 ≤ F.h := by linarith [F.k_le]
  have hsum_lt {a : ℕ} (ha : F.Valid a) {f : ℕ → ℕ} (hf : ∀ y, f y ≤ 2 ^ F.h) :
      ∑ y ∈ F.piece a, f y < 2 ^ F.h ^ 2 :=
    calc ∑ y ∈ F.piece a, f y ≤ (F.piece a).card * 2 ^ F.h := sum_le_card_nsmul _ _ _ fun y _ => hf y
      _ ≤ F.par.Q * 2 ^ F.h := Nat.mul_le_mul_right _ ha.2.2.1
      _ = 2 ^ (69 * (F.k + 2) + F.h) := (pow_add ..).symm
      _ < 2 ^ F.h ^ 2 := Nat.pow_lt_pow_right one_lt_two (by linarith [F.k_le])
  refine ⟨v i, k i,
    ⟨i1 i, i2 i, i3 i, i4 i, i5 i, fun a _ => by
        dsimp only [Framed.system, Framed.item]
        exact (card_filter_le _ _).trans ((card_range _).symm ▸ hV1 i),
      fun a _ j _ => (Nat.div_le_self _ 2).trans_lt (reportCode_lt F a j), fun a ha j _ =>
        ⟨hsum_lt (of_decide_eq_true ha) fun _ => (toNat_le (F.count_le ..)).1,
          hsum_lt (of_decide_eq_true ha) fun _ => (toNat_le (F.count_le ..)).2⟩⟩,
    ⟨n1 i, n2 i, n3 i, n4 i, n5 i, fun _ _ => hV2 i, fun u _ j (hj : j < F.h ^ 3) => ?_,
      fun _ _ j _ => ⟨(toNat_le (F.fits.start_le j)).1.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)),
        (toNat_le (F.fits.start_le j)).2.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))⟩⟩,
    fun a ha => ?_⟩
  · have : 2 ^ F.h ≤ 2 ^ (F.h * 3) := Nat.pow_le_pow_right two_pos (by omega)
    have : F.h ^ 3 ≤ 2 ^ (F.h * 3) := (pow_mul 2 F.h 3).symm ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
    have : 2 ≤ 2 ^ F.h := Nat.le_self_pow (by omega) 2
    have := Nat.mod_lt u F.h.two_pow_pos
    have := (u.testBit j).toNat_le
    refine (pair_lt (m := F.h * 3 * 2) (pair_lt ?_ ?_) (pair_lt ?_ ?_)).trans_le
      (Nat.pow_le_pow_right two_pos ?_) <;> omega
  · dsimp only [Framed.system]
    refine ⟨(of_decide_eq_true ha).1.1.trans_le
        (Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right (by omega) hK))),
      reportCode_lt F a 0⟩
    rw [show F.h ^ (D + 5) = F.h ^ 4 * (F.h ^ D * F.h) by ring]
    exact Nat.mul_le_mul_left _ (by nlinarith [hQ i, Nat.one_le_pow D F.h (by omega)])

theorem fits (D : ℕ) : ∃ K, ∀ (F : Framed) (V : ℕ),
    F.w ≤ F.h ^ D → F.par.Q ≤ F.h ^ D → 3 * F.par.Q ≤ V → F.h ^ 3 ≤ V → F.system.Fits F.h F.n K V := by
  by_contra! h
  choose S V hw hQ hV1 hV2 hbad using h
  obtain ⟨K, hK⟩ := (fits_seq S V hw hQ hV1 hV2).exists
  exact hbad K (hK K)

theorem narrow (hS : SurfaceClaim) (hP : PiecesClaim) : NarrowClaim := by
  intro C
  let M : ℕ := 69 * (C + 1)
  let B : ℕ := M + 3
  obtain ⟨K, hK⟩ := fits (B + C)
  refine ⟨B, K, Filter.eventually_atTop.2 ⟨max 35 (4 * (B + C + 2)), ?_⟩⟩
  intro t ht h n w P hh hn_lo hn_hi hw hfits hsize
  obtain ⟨ht35, htA⟩ := max_le_iff.1 ht
  have hh2 : h = 2 ^ (4 * t) := hh.trans (by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul])
  have hh1 : 1 ≤ h := hh ▸ Nat.one_le_pow _ _ (by decide)
  have hle {i j} (c : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right hh1 c
  have h16 : 16 ≤ h := hh ▸ Nat.le_self_pow (by omega) 16
  have hlin : 4 * t * (B + C + 2) ≤ h := calc
    4 * t * (B + C + 2) ≤ 2 ^ t * 2 ^ t :=
      le_trans (by nlinarith) (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ ≤ 16 ^ t := (mul_pow 2 2 t).symm ▸ Nat.pow_le_pow_left (by decide) t
    _ = h := hh.symm
  let k : ℕ := 4 * t * (C + 1)
  have hlegs : numLegs h w ≤ 2 ^ h := by
    have h1 := hle (show 3 ≤ B + C + 1 by omega)
    have h2 : 2 * h * w ≤ 2 * h ^ (B + C + 1) := (Nat.mul_le_mul_left (2 * h) hw).trans_eq (by ring)
    have h3 : 3 * h ^ (B + C + 1) ≤ h ^ (B + C + 2) :=
      (Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' ..).symm
    exact (show numLegs h w ≤ h ^ (B + C + 2) by unfold numLegs; omega).trans
      (by calc h ^ (B + C + 2) = 2 ^ (4 * t * (B + C + 2)) := by rw [hh2, ← pow_mul]
        _ ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hlin)
  let F : Framed := ⟨P, h, w, n, k, hfits, hn_hi, (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ t)).trans hn_lo,
    (by dsimp only [k, B, M]; nlinarith : 69 * (k + 2) + 2 ≤ _).trans hlin, hlegs⟩
  have hQ : F.par.Q ≤ h ^ (M + 1) := calc
    F.par.Q = 2 ^ (4 * t * M) * 2 ^ 138 := by
      change 2 ^ (69 * (4 * t * (C + 1) + 2)) = 2 ^ (4 * t * (69 * (C + 1))) * 2 ^ 138
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by ring)
    _ ≤ h ^ M * h :=
      (by rw [hh2, ← pow_mul] : 2 ^ (4 * t * M) = h ^ M) ▸
        Nat.mul_le_mul_left _ (hh2 ▸ Nat.pow_le_pow_right two_pos (by omega))
    _ = h ^ (M + 1) := (pow_succ ..).symm
  refine ⟨F.system, hK F (h ^ B) hw (hQ.trans (hle (by omega)))
    (le_trans (Nat.mul_le_mul (show 3 ≤ h by omega) hQ) ((pow_succ' h (M + 1)).symm ▸ hle (by omega)))
    (hle (by omega)), fun x => ⟨F.system_small hS hP (V := h ^ (M + 2)) ?_ ?_ x, F.system_value_eq hS hP x⟩⟩
  · have : 2 ^ F.k * h ^ (M + 2) = h ^ (B + C) := by
      rw [show F.k = 4 * t * (C + 1) from rfl, pow_mul, ← hh2, ← pow_add, show C + 1 + (M + 2) = B + C by omega]
    rwa [this]
  · have h1 : F.h * F.par.Q ≤ h ^ (M + 2) := (Nat.mul_le_mul_left h hQ).trans_eq (by ring)
    have h2 : F.h ^ 3 ≤ h ^ (M + 2) := hle (by omega)
    have h8 : 8 * h ^ (M + 2) ≤ h ^ B := (Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' ..).symm
    omega

end GaussianFoundations.Seed.Narrow
