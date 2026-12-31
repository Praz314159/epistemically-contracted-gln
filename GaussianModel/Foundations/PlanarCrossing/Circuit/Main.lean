import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements
import GaussianModel.Foundations.PlanarCrossing.Compression.FrameSums

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Circ

/-! ### Circuits to plane networks and counted tile sets -/

private lemma circuit_scopes {Ω : Type} {n : ℕ} {inp : Set (Ω → Bool)} {l : List (Ω → Bool)}
    (h : Circuit n inp l) : ∃ Ss : Finset (Finset (Ω → Bool)), Ss.card ≤ l.length ∧
    (∀ S ∈ Ss, S.card ≤ n + 1 ∧ ∀ g ∈ S, g ∈ l) ∧ ∀ (z : (Ω → Bool) → Bool) ω,
      (∀ S ∈ Ss, ∃ ω', ∀ g ∈ S, z g = g ω') →
      (∀ g ∈ inp, ∀ ω', z g = g ω' → z g = g ω) → ∀ g ∈ l, z g = g ω := by
  induction h with
  | nil => exact ⟨∅, by simp⟩
  | @input f l hf _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    refine ⟨insert {f} Ss, (Finset.card_insert_le _ _).trans (by simpa), ?_, fun z ω hS hi => ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨by simp, fun S hS =>
        ⟨(h2 S hS).1, fun g hg => .tail _ ((h2 S hS).2 g hg)⟩⟩
    · obtain ⟨⟨ω', e⟩, hS⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      exact List.forall_mem_cons.2 ⟨hi f hf ω' (e f (by simp)), h3 z ω hS hi⟩
  | @gate f l args ha hn hf _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    refine ⟨insert (f :: args).toFinset Ss, (Finset.card_insert_le _ _).trans (by simpa), ?_,
      fun z ω hS hi => ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨⟨(List.toFinset_card_le _).trans (by simpa),
        fun g hg => List.cons_subset_cons f ha (List.mem_toFinset.1 hg)⟩,
        fun S hS => ⟨(h2 S hS).1, fun g hg => .tail _ ((h2 S hS).2 g hg)⟩⟩
    · obtain ⟨⟨ω', e⟩, hS⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      exact List.forall_mem_cons.2 ⟨(e f (by simp)).trans (hf _ _ fun g hg =>
        (e g (by simp [hg])).symm.trans (h3 z ω hS hi g (ha hg))), h3 z ω hS hi⟩

lemma fast_plane {h n K L b : ℕ} {ok : ℕ → ℕ → ℕ → Prop}
    (H : Fast h n K fun X a f => if ok X a f then 1 else 0)
    (hh : h ≤ L) (h2 : 2 ≤ L) (hb : 1 ≤ b) (hL : b ≤ L) (hX : ∀ X a f, ok X a f → X < 2 ^ b) :
    ∃ F, Plane (2 ^ (n + 3)) (4 * (4 * L + L ^ K + 2) ^ 2) b F ∧ ∀ x : ℕ → Bool,
      F ((List.range b).map fun k => (x k).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if ok (Nat.ofBits fun k : Fin b => x k) a f then 1 else 0 := by
  obtain ⟨l, hl, hl', hm⟩ := (H L hh h2).2 0
  have hp {a j k : ℕ} (ha : a < 2 ^ j) (hk : j ≤ k) : a < 2 ^ k :=
    ha.trans_le (Nat.pow_le_pow_right two_pos hk)
  let bt (i : Fin 3 × Fin L) (v : Fin 3 → Fin (2 ^ L)) : Bool := (v i.1 : ℕ).testBit i.2
  have hbij : Function.Bijective fun v i => bt i v := Function.bijective_iff_has_inverse.2
    ⟨fun z i => ⟨Nat.ofBits fun k => z (i, k), Nat.ofBits_lt_two_pow _⟩,
      fun v => funext fun i => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v i).2)),
      fun z => by simp [bt]⟩
  obtain ⟨Ss, h1, h2', h3⟩ := circuit_scopes hl
  let f₀ : (Fin 3 → Fin (2 ^ L)) → Bool := fun v => (if ok (v 0) (v 1) (v 2) then 1 else 0 : ℕ).testBit 0
  let V := Finset.univ.image bt ∪ l.toFinset
  have hV : V.card ≤ 3 * L + l.length :=
    (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp)) (List.toFinset_card_le _))
  have mem (g) : g ∈ V ↔ (∃ i, bt i = g) ∨ g ∈ l := by simp [V]
  let nm (i : Fin V.card) := (V.equivFin.symm i).1
  let idx (g) := V.equivFin (if h : g ∈ V then ⟨g, h⟩ else ⟨f₀, (mem f₀).2 (.inr hm)⟩)
  have n1 (i) : nm i ∈ V := (V.equivFin.symm i).2
  have n2 (i) : idx (nm i) = i := by simp [idx, nm, n1]
  have n3 (g) (hg : g ∈ V) : nm (idx g) = g := by simp [idx, nm, hg]
  let test (c : Option (Ss ⊕ Fin b)) (a : Fin b ⊕ Fin V.card → ℕ) : Prop := match c with
    | none => a (.inr (idx f₀)) = 1
    | some (.inl S) => ∃ v, ∀ g ∈ S.1, a (.inr (idx g)) = (g v).toNat
    | some (.inr k) => a (.inr (idx (bt (0, k.castLE hL)))) = a (.inl k)
  have dep : ∀ c, ∃ S : Finset (Fin b ⊕ Fin V.card), S.card ≤ n + 2 ∧ DependsOn (test c) S := by
    rintro (_ | S | k)
    · exact ⟨{.inr (idx f₀)}, by simp, fun a b e => by simp only [test, e (.inr (idx f₀)) (by simp)]⟩
    · refine ⟨S.1.image fun g => .inr (idx g),
        Finset.card_image_le.trans ((h2' _ S.2).1.trans (by simp)), fun a b e =>
        propext (exists_congr fun v => forall₂_congr fun g hg => by rw [e _ (Finset.mem_image_of_mem _ hg)])⟩
    · exact ⟨{.inr (idx (bt (0, k.castLE hL))), .inl k}, by simp, fun a b e => by
        simp only [test, e (.inl k) (by simp), e (.inr (idx (bt (0, k.castLE hL)))) (by simp)]⟩
  obtain ⟨F, hF, e⟩ := gridClaim 2 b V.card _ (n + 2)
    (fun c => test ((Fintype.equivFin _).symm c)) (by simp) hb fun c => dep _
  refine ⟨F, hF.mono (by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by simp; omega)), fun x => ?_⟩
  have hcount : F ((List.range b).map fun k => (x k).toNat) =
      Nat.card {v : Fin 3 → Fin (2 ^ L) // f₀ v = true ∧ ∀ k : Fin b, bt (0, k.castLE hL) v = x k} := by
    rw [e _ ⟨by simp, List.forall_mem_map.2 fun k _ => Bool.toNat_lt _⟩]
    simp only [(Fintype.equivFin (Option (Ss ⊕ Fin b))).symm.forall_congr_left,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    symm
    refine Nat.card_eq_of_bijective (fun v => ⟨fun i => ⟨(nm i v.1).toNat, Bool.toNat_lt _⟩, ?_⟩) ⟨?_, ?_⟩
    · rintro (_ | S | k)
      · simp [test, assign, n3 f₀ ((mem f₀).2 (.inr hm)), v.2.1]
      · exact ⟨v.1, fun g hg => by simp [assign, n3 _ ((mem _).2 (.inr ((h2' _ S.2).2 g hg)))]⟩
      · simp [test, assign, n3 _ ((mem _).2 (.inl ⟨_, rfl⟩)), v.2.2]
    · refine fun v v' e => Subtype.ext (hbij.1 (funext fun i => ?_))
      simpa [n3 _ ((mem _).2 (.inl ⟨i, rfl⟩))] using congrArg (fun z => decide ((z.1 (idx (bt i))).1 = 1)) e
    · rintro ⟨z, hz⟩
      obtain ⟨Z, hZ⟩ : ∃ Z : ((Fin 3 → Fin (2 ^ L)) → Bool) → Bool,
          ∀ g c, (z (idx g)).1 = Bool.toNat c ↔ Z g = c :=
        ⟨fun g => z (idx g) = 1, fun g => by
          dsimp only
          generalize z (idx g) = u
          revert u
          decide⟩
      obtain ⟨v, hv⟩ := hbij.2 fun i => Z (bt i)
      have hv (i) : Z (bt i) = bt i v := (congrFun hv i).symm
      have key := h3 Z v
        (fun S hS => (hz (some (.inl ⟨S, hS⟩))).imp fun v' e g hg => (hZ _ _).1 (e g hg))
        fun g hg v' e => by
          rcases hg with ⟨i, k, rfl⟩
          rcases lt_or_ge k L with hk | hk
          · exact hv (i, ⟨k, hk⟩)
          · have h0 (w : Fin 3 → Fin (2 ^ L)) : (w i : ℕ).testBit k = false :=
              Nat.testBit_lt_two_pow (hp (w i).2 hk)
            rw [e]
            exact (h0 v').trans (h0 v).symm
      refine ⟨⟨v, (key f₀ hm).symm.trans ((hZ f₀ true).1 (hz none)),
          fun k => (hv _).symm.trans ((hZ _ _).1 (by simpa [test, assign] using hz (some (.inr k))))⟩,
        Subtype.ext (funext fun i => Fin.ext ?_)⟩
      have : Z (nm i) = nm i v := by
        rcases (mem _).1 (n1 i) with ⟨j, e⟩ | h
        · rw [← e, hv]
        · exact key _ h
      simpa only [n2] using ((hZ _ _).2 this).symm
  have key (v : Fin 3 → Fin (2 ^ L)) : (f₀ v = true ∧ ∀ k : Fin b, (v 0 : ℕ).testBit k = x k) ↔
      ok (v 0) (v 1) (v 2) ∧ (v 0 : ℕ) = Nat.ofBits fun k : Fin b => x k := by
    dsimp only [f₀]
    split <;> rename_i hv <;>
      simp only [hv, true_and, false_and, Nat.zero_testBit, Nat.testBit_one_zero, reduceCtorEq]
    exact ⟨fun e => by simp only [← e, Nat.ofBits_testBit, Nat.mod_eq_of_lt (hX _ _ _ hv)],
      fun e => by simp [e]⟩
  rw [hcount, ← sum_product', ← card_filter]
  simp only [bt, Fin.val_castLE, key]
  have hlt := hp (Nat.ofBits_lt_two_pow fun k : Fin b => x k) hL
  generalize (Nat.ofBits fun k : Fin b => x k) = X at hlt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun v _ => ((v 2).1, (v 1).1)) ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_range, Fin.is_lt]
  · exact fun v hv => hv.2 ▸ hv.1
  · intro v hv v' hv' e
    ext i
    fin_cases i
    exacts [hv.2.trans hv'.2.symm, congrArg Prod.snd e, congrArg Prod.fst e]
  · exact fun p hp => ⟨![⟨X, hlt⟩, ⟨p.2, hp.1.2⟩, ⟨p.1, hp.1.1⟩], ⟨hp.2, rfl⟩, rfl⟩

def single (b : ℕ) : Box ℕ where
  Edge := Empty
  Tile := Unit
  ports _ := (List.range b).map fun l => (.inl l, true)
  legs := by simp

private lemma paired_leg_ports {L E : Type} {ls ls' : List L} {n : ℕ} :
    Paired (outerVertex (E := E) ls' ::ₘ .replicate n (ls.map fun l => (.inl l, true))) ↔
      (ls' : Multiset L) = n • (ls : Multiset L) := by
  have e : allPorts (.replicate n (ls.map fun l => ((.inl l, true) : Port (L ⊕ E)))) =
      (n • (ls : Multiset L)).map fun l => (.inl l, true) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Multiset.replicate_succ, allPorts_cons, ih, succ_nsmul', Multiset.map_add]
      rfl
  have e' : (outerVertex (E := E) ls' : Multiset (Port (L ⊕ E))) =
      (ls' : Multiset L).map fun l => (.inl l, false) := by simp [outerVertex]
  rw [Paired, allPorts_cons, e, e']
  generalize n • (ls : Multiset L) = A
  generalize (ls' : Multiset L) = B
  refine ⟨fun h => ?_, by rintro rfl; simp [add_comm, Function.comp_def]⟩
  have := congrArg (Multiset.filter fun d => d.2 = true) h
  refine Multiset.map_injective (f := fun l => ((.inl l, true) : Port (L ⊕ E)))
    (fun _ _ h => by simpa using h) ?_
  simpa [Multiset.filter_map, Function.comp_def] using this

lemma single_props {b : ℕ} (hb : 1 ≤ b) :
    (single b).Good (List.range b) 1 ∧ (single b).Tight id b ∧
    ∀ {A : Type} [CommSemiring A] (F : (single b).Tile → List ℕ → A) (x : ℕ → Bool),
      (single b).contraction 2 F b x = F () ((List.range b).map fun k => (x k).toNat) := by
  have hmap (R : Multiset (single b).Tile) :
      R.map (single b).ports = .replicate R.card ((List.range b).map fun l => (.inl l, true)) :=
    Multiset.map_const' ..
  have eq_one {L E : Type} {ls : List L} {n : ℕ}
      (h : Paired (outerVertex (E := E) ls ::ₘ .replicate n (ls.map fun l => (.inl l, true))))
      (hl : ls ≠ []) : n = 1 := by simpa [hl] using congrArg Multiset.card (paired_leg_ports.1 h)
  refine ⟨fun R hR => ?_, fun ls R hR h => ?_, fun {A} _ F x => ?_⟩
  · have h1 : R.card = 1 := eq_one (hmap R ▸ show Paired _ from hR) (by simp; omega)
    rw [hmap, h1]
    refine ⟨le_rfl, paired_leg_ports.2 (by simp), ?_, by simp [mem_allPorts],
      ⟨by simp; omega, fun c h => ?_⟩, fun f hf => ?_⟩
    · simpa [allPorts] using List.nodup_range.map
        (f := fun l : ℕ => ((.inl l, true) : Port (ℕ ⊕ (single b).Edge))) fun _ _ h => by simpa using h
    · simpa only [mem_allPorts, Multiset.replicate_one, Multiset.mem_singleton, exists_eq_left, forall_eq] using h
    · have tapp {φ : Port (ℕ ⊕ (single b).Edge) → ZMod 2} {u v : List _} {a c d}
          (hu : Turns φ a u c) (hv : Turns φ c v d) : Turns φ a (u ++ v) d := by
        induction u generalizing a with
        | nil =>
          cases hu
          exact hv
        | cons _ _ ih => exact ⟨hu.1, ih hu.2⟩
      let S (k : ℕ) := ∑ j ∈ range k, f (.inl j)
      let φ (d : Port (ℕ ⊕ (single b).Edge)) := d.1.elim (fun k => if d.2 then S k else S (k + 1)) 0
      have h0 : S b = 0 := by
        rw [← hf.even ((List.range b).map fun l => (.inl l, true)) (by simp), List.map_map]
        rfl
      have key (k) : Turns φ 0 ((List.range k).map fun l => (.inl l, true)) (S k) ∧
          Turns φ (S k) (outerVertex (List.range k)) 0 := by
        induction k with
        | zero => exact ⟨rfl, rfl⟩
        | succ k ih =>
          simp only [List.range_succ, outerVertex, List.map_append, List.reverse_append]
          exact ⟨tapp ih.1 ⟨rfl, rfl⟩, rfl, ih.2⟩
      refine ⟨φ, fun d hd => ?_, fun v hv => ⟨0, ?_⟩⟩
      · obtain ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ : (∃ k < b, (Sum.inl k, false) = d) ∨ ∃ k < b, (Sum.inl k, true) = d := by
          simpa [mem_allPorts, outerVertex] using hd
        all_goals simp [φ, S, sum_range_succ]; grind
      · have := h0 ▸ key b
        rcases (by simpa using hv : v = _ ∨ v = _) with rfl | rfl <;> tauto
  · have e := paired_leg_ports.1 (hmap R ▸ show Paired _ from hR)
    rw [List.map_id] at h ⊢
    have := congrArg (Multiset.count 0) e
    rw [Multiset.count_nsmul, Multiset.coe_count, h] at this
    rw [Nat.eq_one_of_mul_eq_one_right this.symm] at e
    simpa using e
  · have len (s) : ((single b).ports s).length = b := (List.length_map _).trans List.length_range
    let t₀ : ((single b).expand 2).Tile :=
      ⟨(), (List.range b).map fun k => ⟨(x k).toNat, Bool.toNat_lt _⟩,
        (List.length_map _).trans (List.length_range.trans (len _).symm)⟩
    have hp (t : ((single b).expand 2).Tile) : ((single b).expand 2).ports t =
        ((List.range b).zip (t.2.1.map Fin.val)).map fun l => (.inl l, true) := by
      change List.zipWith addIndex ((List.range b).map fun l => (.inl l, true)) _ = _
      rw [List.zipWith_map_left, List.zip, List.map_zipWith]
      rfl
    have h0 : ((single b).expand 2).ports t₀ = (legWords b x).map fun l => (.inl l, true) :=
      (hp t₀).trans (congrArg
        (List.map fun l : ℕ × ℕ => ((.inl l, true) : Port ((ℕ × ℕ) ⊕ ((single b).expand 2).Edge)))
        (List.ext_getElem (by simp [t₀, legWords]) (by simp [t₀, legWords])))
    have hdiag : ((single b).expand 2).diagrams (legWords b x) = {.replicate 1 t₀} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun R (hR : Paired _) => ?_⟩
      · change Paired _
        rw [Multiset.map_replicate, h0, paired_leg_ports, one_smul]
      have e : R = .replicate R.card t₀ := Multiset.eq_replicate_card.2 fun t ht => by
        have key (l) (hl : l ∈ (List.range b).zip (t.2.1.map Fin.val)) : l ∈ legWords b x := by
          have : (.inl l, false) ∈
              allPorts (outerVertex (legWords b x) ::ₘ R.map ((single b).expand 2).ports) := by
            rw [← hR]
            exact Multiset.mem_map.2 ⟨(.inl l, true), mem_allPorts.2 ⟨_, Multiset.mem_cons_of_mem
              (Multiset.mem_map_of_mem _ ht), hp t ▸ List.mem_map_of_mem hl⟩, rfl⟩
          simpa [mem_allPorts, outerVertex, Box.legs] using this
        obtain ⟨⟨⟩, v, hv⟩ := t
        have hv' := hv.trans (len _)
        refine congrArg (Sigma.mk _)
          (Subtype.ext (List.ext_getElem (by simpa using hv') fun k h1 _ => Fin.ext ?_))
        have hk : k < b := hv' ▸ h1
        have := key (k, (v[k]'h1).1) (List.mem_iff_getElem.2 ⟨k, by simp [hv', hk], by simp⟩)
        simpa [legWords, hk, eq_comm] using this
      generalize R.card = m at e
      rw [e, Multiset.map_replicate, h0] at hR
      rw [e, eq_one hR (by simp [legWords]; omega)]
    rw [Box.contraction, Box.total, hdiag, finsum_mem_singleton, Multiset.replicate_one,
      Multiset.map_singleton, Multiset.prod_singleton]
    exact congrArg (F ()) (List.map_map ..)

lemma kit_of_planes (hD : DrawClaim) {Tag : Type} [Fintype Tag] (cnt : Tag → Counter)
    {N : Tag → List ℕ → ℕ} {h w r n m k : ℕ} (hb : 1 ≤ numLegs h w) (hm : 2 ≤ m)
    (hN : ∀ τ, Plane m k (numLegs h w) (N τ)) (hk : k ≤ 2 ^ r)
    (hn : Fintype.card Tag * k * m ^ 3 ≤ 2 ^ n) (h0 : ∀ τ, 0 ≤ cnt τ) (h1 : ∀ τ j, cnt τ j ≤ 2 ^ r)
    (h2 : ∀ τ j, r ≤ j → cnt τ j = 0) : ∃ P : CountedTileSet, P.Fits (numLegs h w) r n ∧ ∀ x,
      P.value h w x = ∑ y : Setting h w, ∏ i, ∑ τ,
        N τ ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) * weight (cnt τ) := by
  obtain ⟨hSg, hSt, hSc⟩ := single_props hb
  obtain ⟨P, c, hg, ht, hc, hd, -, hv⟩ := hD (single (numLegs h w)) _ 1 2 m k Tag (fun _ => ()) cnt
    (fun _ => k) N hb le_rfl hm hSg hSt fun τ => ⟨le_rfl, by simpa [single] using hN τ⟩
  have hwt {ι : Type} (s : Finset ι) {f : ι → Counter} (hf : ∀ i, 0 ≤ f i) :
      weight (∑ i ∈ s, f i) = ∏ i ∈ s, weight (f i) := by
    induction s using Finset.cons_induction with
    | empty => simp [weight]
    | cons a s ha ih =>
      have hs := sum_nonneg (s := s) fun i _ => hf i
      rw [sum_cons, prod_cons, ← ih, weight, weight, weight, ite_eq_left (hf a), ite_eq_left hs,
        ite_eq_left (add_nonneg (hf a) hs), Pi.add_apply, Pi.add_apply, neg_add,
        zpow_add₀ (by simp), zpow_add₀ (by simp)]
      ring
  refine ⟨⟨P, c, 0⟩, ⟨fun x R hR => ⟨(hg x R hR).1.trans (by simpa), (hg x R hR).2⟩, ht,
    fun t => (hd t).1, hc.trans hn, fun t j => ?_, by simp, fun t j hj => ?_, by simp⟩, fun x => ?_⟩
  · rcases (hd t).2 with e | ⟨τ, e⟩
    · simp [e]
    · simpa only [e, abs_of_nonneg (h0 τ j)] using h1 τ j
  · rcases (hd t).2 with e | ⟨τ, e⟩ <;> simp [e, h2 _ j hj]
  rw [Round.value_eq (P := ⟨P, c, 0⟩) hg, Round.frameSum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  have hv (z) : P.total (legWords (numLegs h w) z) (fun t => mono (c t)) =
      ∑ τ, N τ ((List.range (numLegs h w)).map fun k => (z k).toNat) • mono (cnt τ) :=
    (hv z).trans ((hSc _ z).trans (sum_congr rfl fun _ _ => ite_eq_left rfl))
  simp only [hv, Fintype.prod_sum, map_sum, prod_smul, Round.prod_mono, map_nsmul,
    Round.eval_mono, smul_zero, zero_add, hwt _ fun _ => h0 _]
  simp [prod_mul_distrib]

/-! ### Frame encoding of a `Machine` -/

def NodeOk (M : Machine) (h w w' : ℕ) (half : Bool) (X a f : ℕ) : Prop :=
  (∀ r < h, ∀ p < w', (X.testBit (h ^ 3 + 2 * w' * r + p) = true ↔
    if p < w then a.testBit p = true else f = 1)) ∧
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
  let X (y : Setting h w') (i : Fin (2 ^ h)) : ℕ :=
    Nat.ofBits fun k : Fin (numLegs h w') => nodeBits x y i k
  have hmod (y : Setting h w') (i : Fin (2 ^ h)) : X y i % 2 ^ h ^ 3 = input h x i := by
    rw [show input h x i = input h x i % 2 ^ h ^ 3 by simp [input]]
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < h ^ 3
    · simp [X, nodeBits, hk, show k < numLegs h w' from hk.trans_le (Nat.le_add_right _ _)]
    · simp [hk]
  have hplace {r p : ℕ} (hr : r < h) (hp : p < 2 * w') : h ^ 3 + 2 * w' * r + p < numLegs h w' ∧
      ¬ h ^ 3 + 2 * w' * r + p < h ^ 3 ∧ (h ^ 3 + 2 * w' * r + p - h ^ 3) / (2 * w') = r ∧
      (h ^ 3 + 2 * w' * r + p - h ^ 3) % (2 * w') = p :=
    ⟨by unfold numLegs; nlinarith [Nat.mul_le_mul_left w' (Nat.succ_le_of_lt hr)], by omega,
      (Nat.div_mod_unique (by omega)).2 ⟨by omega, hp⟩⟩
  have hout (y : Setting h w') (i) {r p : ℕ} (hr : r < h) (hp : p < w') :
      (X y i).testBit (h ^ 3 + 2 * w' * r + p) = y i ⟨r, hr⟩ ⟨p, hp⟩ := by
    obtain ⟨h1, h2, h3, h4⟩ := hplace (p := p) hr (by omega)
    rw [show (X y i).testBit _ = _ from Nat.testBit_ofBits_lt _ _ h1]
    simp only [nodeBits, h2, h3, h4, hr, hp, ite_false, dite_true]
  have hin (y : Setting h w') (i) {r p : ℕ} (hr : r < h) (hp : p < w') :
      (X y i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p)) = y (neighbour i r) ⟨r, hr⟩ ⟨p, hp⟩ := by
    obtain ⟨h1, h2, h3, h4⟩ := hplace (p := 2 * w' - 1 - p) hr (by omega)
    rw [show (X y i).testBit _ = _ from Nat.testBit_ofBits_lt _ _ h1]
    simp only [nodeBits, h2, h3, h4, hr, hp, ite_false, dite_true, dite_false,
      show ¬ 2 * w' - 1 - p < w' by omega, show 2 * w' - 1 - (2 * w' - 1 - p) = p by omega]
  have hbits (a k : ℕ) : ∑ p ∈ range k, 2 ^ p * (a.testBit p).toNat = a % 2 ^ k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]
  have hsum_y (a f : Fin (2 ^ h) → ℕ) :
      ∑ y : Setting h w', ∏ i, nodeWeight M h w w' half (X y i) (a i) (f i) =
      ∏ i : Fin (2 ^ h), if (f (neighbour i 0) = 1 ↔ f i = 1) then
        if f i = 1 then if half ∧ a i = 0 then if i = 0 then 2⁻¹ else 1 else 0 else
        if M.ok (input h x i) (a i) (∑ r ∈ range h, a (neighbour i r) % 2 ^ w * 2 ^ (w * r)) then
          M.wt (a i) else 0
      else 0 := by
    let y₀ : Setting h w' := fun i _ p => if p.1 < w then (a i).testBit p else decide (f i = 1)
    have hsays (y : Setting h w') (i) :
        (∀ r < h, ∀ p < w', ((X y i).testBit (h ^ 3 + 2 * w' * r + p) = true ↔
          if p < w then (a i).testBit p = true else f i = 1)) ↔ y i = y₀ i := by
      simp only [funext_iff, Fin.forall_iff]
      refine forall₄_congr fun r hr p hp => ?_
      rw [hout y i hr hp, Bool.eq_iff_iff (b := y₀ i ⟨r, hr⟩ ⟨p, hp⟩)]
      simp only [y₀]; split <;> simp
    rw [Fintype.sum_eq_single y₀]
    · refine prod_congr rfl fun i _ => ?_
      have e1 : ∑ r ∈ range h, (∑ p ∈ range w, 2 ^ p *
          ((X y₀ i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r) =
          ∑ r ∈ range h, a (neighbour i r) % 2 ^ w * 2 ^ (w * r) := sum_congr rfl fun r hr => by
        rw [← hbits]
        congr 1
        refine sum_congr rfl fun p hp => ?_
        rw [hin y₀ i (mem_range.1 hr) ((mem_range.1 hp).trans hw)]
        simp [y₀, mem_range.1 hp]
      have e2 : input h x i % 2 ^ h = i := by
        rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by simp) h)),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      simp only [nodeWeight, NodeOk, hsays, expo, parity, e1, hmod, e2, hin y₀ i hh hw, true_and]
      by_cases h1 : f i = 1 <;> by_cases h2 : f (neighbour i 0) = 1 <;>
        simp [y₀, h1, h2, Guess.wt, ← neg_one_pow_eq_pow_mod_two]
    · intro y hy
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      exact prod_eq_zero (mem_univ i) (ite_eq_right fun e => hi ((hsays y i).1 e.1))
  change ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len),
    nodeWeight M h w w' half (X y i) a f = _
  simp only [Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Setting h w'))), hsum_y]
  rw [Fintype.sum_eq_add 0 1 fun e => by simpa using congrFun e 0]
  · congr 1
    · simp [Machine.value, Fintype.prod_ite_zero]
      congr!
    · rw [Fintype.sum_eq_single 0]
      · cases half <;> simp
      · intro a ha
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
        exact prod_eq_zero (mem_univ i) (by simp [show a i ≠ 0 from hi])
  · intro f hf
    refine sum_eq_zero fun a _ => ?_
    obtain ⟨i, hi⟩ : ∃ i, f (neighbour i 0) ≠ f i := by
      by_contra! H
      have (k) (hk : k < 2 ^ h) : f ⟨k, hk⟩ = f 0 := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← ih (by omega), ← H ⟨k, _⟩]
          simp [neighbour, Nat.mod_eq_of_lt hk]
      rcases (by omega : f 0 = 0 ∨ f 0 = 1) with e | e
      exacts [hf.1 (funext fun i => (this i i.2).trans e), hf.2 (funext fun i => (this i i.2).trans e)]
    exact prod_eq_zero (mem_univ i) (ite_eq_right (by omega))

/-! ### Main machine-to-tile-set theorem -/

def Accepts (M : Machine) (h w w' : ℕ) (half : Bool) (e s X a f : ℕ) : Prop :=
  X < 2 ^ numLegs h w' ∧ expo M h X a f = e ∧ parity M a f = s ∧ f ∈ range 2 ∧
    a ∈ range (2 ^ M.len) ∧ NodeOk M h w w' half X a f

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
    have ok {u z : Ω → ℕ} (hu : Easy u) (hz : Easy z) :
        Test fun ω => (P ω).1.2.1.ok (u ω) (a ω) (z ω) = true := .of_toNat (hP.call _ (·.2.2.1.ok) hu ha hz)
    refine .ite ?_ (.const 1) (.const 0)
    simp only [Accepts, numLegs, expo, parity, NodeOk, mem_range]
    easy [ok]

def tagCounter (e s : ℕ) : Counter := fun j => if j = 0 then e else if j = 1 then s else 0

lemma sum_accepts {M : Machine} {h w w' T L X : ℕ} {half} (hT : 1 ≤ T) (hs : ∀ a, M.share a ≤ T)
    (h1 : 1 ≤ L) (hL : M.len ≤ L) (hX : X < 2 ^ numLegs h w') : ∑ τ : Fin (T + 1) × Fin 2,
      (∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L),
        if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 : ℕ) * weight (tagCounter τ.1 τ.2) =
      ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f := by
  have h0 (e s : ℕ) : 0 ≤ tagCounter e s := fun j => by simp only [tagCounter, Pi.zero_apply]; omega
  have ext {A : ℕ} (hA : A ≤ 2 ^ L) (g : ℕ → ℝ) :
      ∑ a : Fin A, g a = ∑ a ∈ range (2 ^ L), if a ∈ range A then g a else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 (range_mono hA), sum_range]
  rw [ext (A := 2) (Nat.pow_le_pow_right two_pos h1)
    fun f => ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f]
  simp only [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  split <;> rename_i hf
  · rw [ext (Nat.pow_le_pow_right two_pos hL) fun a => nodeWeight M h w w' half X a f, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single ((⟨expo M h X a f, by have := hs a; unfold expo; split_ifs <;> omega⟩,
      ⟨parity M a f, by unfold parity; split <;> omega⟩) : Fin (T + 1) × Fin 2)]
    · rw [weight, ite_eq_left (h0 _ _), nodeWeight, ← ite_and]
      simp [Accepts, hX, -mem_range, hf, tagCounter]
    · intro τ hτ
      rw [ite_eq_right fun e => hτ (Prod.ext (Fin.ext e.2.1.symm) (Fin.ext e.2.2.1.symm))]
      simp
  · simp [Accepts, -mem_range, hf]

theorem machineClaim (hD : DrawClaim) : MachineClaim := fun K => by
  obtain ⟨A, hA, hA1⟩ := ((fast_accepts K).and (eventually_ge_atTop 1)).exists
  refine ⟨8 * (K + 4) * A + 4 * K + 22, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht h n w w' M half eh hn _ hw hw' hM
  have h2 : 2 ≤ h := eh ▸ le_trans (by simp) (Nat.le_self_pow (by omega) 16)
  have htn : t < n := Nat.lt_two_pow_self.trans_le hn
  have hp {i j : ℕ} (e : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right (by omega) e
  have hT : 1 ≤ h ^ K := hp K.zero_le
  have hL : h ≤ h ^ (K + 4) := Nat.le_self_pow (by omega) _
  have hb : 1 ≤ numLegs h w' := (hp (Nat.zero_le 3)).trans (Nat.le_add_right _ _)
  have hbL : numLegs h w' ≤ h ^ (K + 4) := calc
    _ ≤ h ^ 3 + h * h * h ^ K := by
        unfold numLegs
        gcongr
    _ ≤ h ^ (K + 3) + h ^ (K + 3) :=
        add_le_add (hp (by omega)) (le_of_eq_of_le (by ring) (hp (K + 2).le_succ))
    _ ≤ _ := by
        rw [← mul_two, pow_succ h (K + 3)]
        gcongr
  choose N hN e using fun τ : Fin (h ^ K + 1) × Fin 2 =>
    fast_plane (ok := Accepts M h w w' half τ.1 τ.2)
      (by
        let p : Node K := ⟨(![h, n, w, w', τ.1, τ.2], M, half), by dsimp; omega, hM, fun i => by
          fin_cases i <;> simp <;> omega⟩
        convert hA p <;> rfl)
      hL (h2.trans hL) hb hbL fun _ _ _ e => e.1
  have eh : h = 2 ^ (4 * t) := by
    rw [eh, pow_mul]
    rfl
  have hk : 4 * (4 * h ^ (K + 4) + (h ^ (K + 4)) ^ A + 2) ^ 2 ≤ 2 ^ (8 * (K + 4) * A * t + 8) := calc
    _ ≤ 4 * (8 * (h ^ (K + 4)) ^ A) ^ 2 := by
        have := Nat.le_self_pow (n := A) (by omega) (h ^ (K + 4))
        gcongr
        omega
    _ = _ := by
        rw [eh]
        ring
  have hK : h ^ K = 2 ^ (4 * K * t) := by
    rw [eh]
    ring
  generalize 8 * (K + 4) * A = C at hk ⊢
  obtain ⟨P, hP, hv⟩ := kit_of_planes (r := (C + 4 * K + 22) * t) (n := (C + 4 * K + 22) * n) hD
    (fun τ : Fin (h ^ K + 1) × Fin 2 => tagCounter τ.1 τ.2) hb (Nat.le_self_pow (by omega) 2) hN
    (hk.trans (Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (K * t)])))
    (calc _ ≤ 4 * 2 ^ (4 * K * t) * 2 ^ (C * t + 8) * (2 ^ (n + 3)) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by simp; omega) hk)
      _ = 2 ^ ((C + 4 * K) * t + 3 * n + 19) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (C + 4 * K) htn.le]))
    (fun _ j => by simp only [tagCounter, Pi.zero_apply]; omega) (fun τ j => by
      have : h ^ K ≤ 2 ^ ((C + 4 * K + 22) * t) :=
        hK.trans_le (Nat.pow_le_pow_right two_pos (by gcongr; omega))
      refine le_trans (b := ((h ^ K : ℕ) : ℤ)) ?_ (by exact_mod_cast this)
      unfold tagCounter; split_ifs <;> omega)
    fun τ j hj => by
      have : 2 ≤ j := by nlinarith [Nat.zero_le ((C + 4 * K) * t)]
      unfold tagCounter; split_ifs <;> omega
  refine ⟨P, hP, fun x => ?_⟩
  rw [hv, ← sum_nodeWeight (by omega) hw]
  simp only [e]
  exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => sum_accepts hT hM.guess.share_le (by omega)
    (hM.guess.len_le.trans (hp (by omega))) (Nat.ofBits_lt_two_pow _)

end GaussianFoundations.Seed.Circ
