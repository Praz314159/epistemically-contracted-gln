import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements
import GaussianModel.Foundations.PlanarCrossing.Compression.FrameSums

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Circ

/-! ### Circuits to plane networks and counted tile sets -/

private lemma circuit_local {Ω : Type} {n : ℕ} {inp : Set (Ω → Bool)} {l : List (Ω → Bool)}
    (hl : Circuit n inp l) :
    ∀ r : Fin l.length,
      l[r] ∈ inp ∨
      ∃ S : Finset (Fin l.length), S.card ≤ n ∧ (∀ j ∈ S, r.1 < j.1) ∧
        ∀ ω ω', (∀ j ∈ S, l[j] ω = l[j] ω') → l[r] ω = l[r] ω' := by
  have shift : ∀ {f : Ω → Bool} {l : List (Ω → Bool)} {j : Fin l.length},
      (l[j] ∈ inp ∨ ∃ S : Finset (Fin l.length), S.card ≤ n ∧ (∀ k ∈ S, j.1 < k.1) ∧
        ∀ ω ω', (∀ k ∈ S, l[k] ω = l[k] ω') → l[j] ω = l[j] ω') →
      (f :: l)[j.succ] ∈ inp ∨ ∃ S : Finset (Fin (l.length + 1)), S.card ≤ n ∧ (∀ k ∈ S, j.succ.1 < k.1) ∧
        ∀ ω ω', (∀ k ∈ S, (f :: l)[k] ω = (f :: l)[k] ω') → (f :: l)[j.succ] ω = (f :: l)[j.succ] ω' := by
    rintro f l j (h | ⟨S, hcard, hgt, hdep⟩)
    · exact Or.inl h
    · refine Or.inr ⟨S.map ⟨Fin.succ, Fin.succ_injective _⟩, by simpa using hcard, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_map.1 hk with ⟨k', hk', rfl⟩
        exact Nat.succ_lt_succ (hgt k' hk')
      · intro ω ω' h
        exact hdep ω ω' fun k hk => h k.succ (Finset.mem_map.2 ⟨k, hk, rfl⟩)
  induction hl with
  | nil => intro r; exact Fin.elim0 r
  | @input f l hf _ ih =>
    intro r
    exact Fin.cases (Or.inl hf) (fun j => shift (ih j)) r
  | @gate f l args hsub hlen hdep _ ih =>
    intro r
    refine Fin.cases ?_ (fun j => shift (ih j)) r
    let idx : {g // g ∈ args} → Fin (l.length + 1) := fun g =>
      Fin.succ (Classical.choose (List.mem_iff_get.1 (hsub g.2)))
    have hidx : ∀ g : {g // g ∈ args}, (f :: l)[idx g] = g.1 := fun g =>
      Classical.choose_spec (List.mem_iff_get.1 (hsub g.2))
    let S : Finset (Fin (l.length + 1)) := (args.attach.map idx).toFinset
    refine Or.inr ⟨S, ?_, ?_, ?_⟩
    · calc S.card ≤ (args.attach.map idx).length := List.toFinset_card_le _
        _ = args.length := by simp
        _ ≤ n := hlen
    · intro k hk
      rcases List.mem_map.1 (List.mem_toFinset.1 hk) with ⟨g, _, rfl⟩
      exact Nat.succ_pos _
    · intro ω ω' h
      apply hdep
      intro g hg
      have hm : idx ⟨g, hg⟩ ∈ S :=
        List.mem_toFinset.2 (List.mem_map.2 ⟨⟨g, hg⟩, List.mem_attach _ _, rfl⟩)
      simpa only [hidx ⟨g, hg⟩] using h (idx ⟨g, hg⟩) hm

private lemma circuit_wire_step {n L b : ℕ} {l : List ((Fin 3 → Fin (2 ^ L)) → Bool)}
    (hl : Circuit n {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k} l)
    (r : Fin l.length) :
    ∃ P : (Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length) → ℕ) → Prop,
      (∃ S : Finset (Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length)), S.card ≤ n + 2 ∧ DependsOn P S) ∧
      ∃ D : Finset (Fin l.length), (∀ j ∈ D, r.1 < j.1) ∧
        ∀ (ρ : Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length) → ℕ) (v : Fin 3 → Fin (2 ^ L)),
          (∀ k : Fin b, ρ (.inl k) = ((v 0 : ℕ).testBit k).toNat) →
          (∀ k, b ≤ k → (v 0 : ℕ).testBit k = false) →
          (∀ k : Fin L, ρ (.inr (.inl k)) = ((v 1 : ℕ).testBit k).toNat) →
          (∀ k : Fin L, ρ (.inr (.inr (.inl k))) = ((v 2 : ℕ).testBit k).toNat) →
          (∀ j ∈ D, ρ (.inr (.inr (.inr j))) = (l[j] v).toNat) →
          (P ρ ↔ ρ (.inr (.inr (.inr r))) = (l[r] v).toNat) := by
  let wPos : Fin l.length → Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length) := fun j => .inr (.inr (.inr j))
  rcases circuit_local hl r with ⟨i, k, hr⟩ | ⟨S, hcard, hgt, hdep⟩
  · let pos : Option (Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length)) :=
      match i with
      | ⟨0, _⟩ => if hk : k < b then some (.inl ⟨k, hk⟩) else none
      | ⟨1, _⟩ => if hk : k < L then some (.inr (.inl ⟨k, hk⟩)) else none
      | ⟨2, _⟩ => if hk : k < L then some (.inr (.inr (.inl ⟨k, hk⟩))) else none
    let val (ρ : Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length) → ℕ) : ℕ :=
      match pos with
      | some p => ρ p
      | none => 0
    refine ⟨fun ρ => ρ (wPos r) = val ρ, ?_, ∅, by simp, ?_⟩
    · cases hpos : pos with
      | none =>
        refine ⟨{wPos r}, by rw [Finset.card_singleton]; omega, fun ρ₁ ρ₂ h => ?_⟩
        simp only [val, hpos, h (wPos r) (by simp)]
      | some p =>
        refine ⟨{wPos r, p}, Finset.card_le_two.trans (by omega), fun ρ₁ ρ₂ h => ?_⟩
        simp only [val, hpos, h (wPos r) (by simp), h p (by simp)]
    · intro ρ v hx₁ hx₂ ha hf _
      have hval : val ρ = (l[r] v).toNat := by
        rw [hr]
        fin_cases i
        · dsimp only [val, pos]
          split_ifs with hk
          · exact hx₁ ⟨k, hk⟩
          · simp [hx₂ k (by omega)]
        · dsimp only [val, pos]
          split_ifs with hk
          · exact ha ⟨k, hk⟩
          · simp [Nat.testBit_eq_false_of_lt ((v 1).2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))]
        · dsimp only [val, pos]
          split_ifs with hk
          · exact hf ⟨k, hk⟩
          · simp [Nat.testBit_eq_false_of_lt ((v 2).2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))]
      dsimp only
      rw [hval]
  · refine ⟨fun ρ => ∃ ω : Fin 3 → Fin (2 ^ L),
        (∀ j ∈ S, (l[j] ω).toNat = ρ (wPos j)) ∧ (l[r] ω).toNat = ρ (wPos r),
      ?_, S, hgt, ?_⟩
    · refine ⟨insert (wPos r) (S.image wPos), ?_, fun ρ₁ ρ₂ h => ?_⟩
      · calc (insert (wPos r) (S.image wPos)).card
            ≤ (S.image wPos).card + 1 := Finset.card_insert_le _ _
          _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ n + 2 := by omega
      · have hw : ρ₁ (wPos r) = ρ₂ (wPos r) := h (wPos r) (Finset.mem_insert_self _ _)
        have hS : ∀ j ∈ S, ρ₁ (wPos j) = ρ₂ (wPos j) := fun j hj =>
          h (wPos j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem wPos hj))
        exact propext ⟨fun ⟨ω, h1, h2⟩ => ⟨ω, fun j hj => (h1 j hj).trans (hS j hj), h2.trans hw⟩,
          fun ⟨ω, h1, h2⟩ => ⟨ω, fun j hj => (h1 j hj).trans (hS j hj).symm, h2.trans hw.symm⟩⟩
    · intro ρ v _ _ _ _ hS
      constructor
      · rintro ⟨ω, h1, h2⟩
        have heq : ∀ j ∈ S, l[j] ω = l[j] v := fun j hj => by
          have := (h1 j hj).trans (hS j hj)
          cases hω : l[j] ω <;> cases hv : l[j] v <;> simp_all
        rw [← h2, hdep ω v heq]
      · intro hr'
        exact ⟨v, fun j hj => (hS j hj).symm, hr'.symm⟩

private lemma circuit_tests {n L b : ℕ} {l : List ((Fin 3 → Fin (2 ^ L)) → Bool)}
    (hl : Circuit n {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k} l) :
    ∃ wireTest : Fin l.length → (Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length) → ℕ) → Prop,
      (∀ r, ∃ S : Finset (Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length)),
        S.card ≤ n + 2 ∧ DependsOn (wireTest r) S) ∧
      ∀ (ρ : Fin b ⊕ (Fin L ⊕ Fin L ⊕ Fin l.length) → ℕ) (v : Fin 3 → Fin (2 ^ L)),
        (∀ k : Fin b, ρ (.inl k) = ((v 0 : ℕ).testBit k).toNat) →
        (∀ k, b ≤ k → (v 0 : ℕ).testBit k = false) →
        (∀ k : Fin L, ρ (.inr (.inl k)) = ((v 1 : ℕ).testBit k).toNat) →
        (∀ k : Fin L, ρ (.inr (.inr (.inl k))) = ((v 2 : ℕ).testBit k).toNat) →
        ((∀ r, wireTest r ρ) ↔ ∀ r, ρ (.inr (.inr (.inr r))) = (l[r] v).toNat) := by
  refine ⟨fun r => Classical.choose (circuit_wire_step (b := b) hl r),
    fun r => (Classical.choose_spec (circuit_wire_step (b := b) hl r)).1, ?_⟩
  intro ρ v hx₁ hx₂ ha hf
  have hspec : ∀ r, ∃ D : Finset (Fin l.length), (∀ j ∈ D, r.1 < j.1) ∧
      ((∀ j ∈ D, ρ (.inr (.inr (.inr j))) = (l[j] v).toNat) →
        (Classical.choose (circuit_wire_step (b := b) hl r) ρ ↔ ρ (.inr (.inr (.inr r))) = (l[r] v).toNat)) := fun r => by
    obtain ⟨D, hgt, hiff⟩ := (Classical.choose_spec (circuit_wire_step (b := b) hl r)).2
    exact ⟨D, hgt, hiff ρ v hx₁ hx₂ ha hf⟩
  constructor
  · intro hw
    have aux : ∀ d (r : Fin l.length), l.length - r.1 = d → ρ (.inr (.inr (.inr r))) = (l[r] v).toNat := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hr
        obtain ⟨D, hgt, hiff⟩ := hspec r
        exact (hiff fun j hj => ih (l.length - j.1) (by have := hgt j hj; omega) j rfl).1 (hw r)
    exact fun r => aux (l.length - r.1) r rfl
  · intro hw r
    obtain ⟨D, _, hiff⟩ := hspec r
    exact (hiff fun j _ => hw j).2 (hw r)

lemma fast_plane {h n K L b : ℕ} {ok : ℕ → ℕ → ℕ → Prop} (H : Fast h n K fun X a f => if ok X a f then 1 else 0)
    (hh : h ≤ L) (h2 : 2 ≤ L) (hb : 1 ≤ b) (hL : b ≤ L) (hX : ∀ X a f, ok X a f → X < 2 ^ b) :
    ∃ F, Plane (2 ^ (n + 3)) (4 * (4 * L + L ^ K + 2) ^ 2) b F ∧ ∀ x : ℕ → Bool,
      F ((List.range b).map fun k => (x k).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if ok (Nat.ofBits fun k : Fin b => x k) a f then 1 else 0 := by
  obtain ⟨l, hl, hlen, hout⟩ := (H L hh h2).2 0
  obtain ⟨r₀, hr₀⟩ := List.mem_iff_get.1 hout
  obtain ⟨wireTest, hwireDep, hwireEq⟩ := circuit_tests (b := b) hl
  let Q := Fin L ⊕ Fin L ⊕ Fin l.length
  let q := Fintype.card Q
  have hq : q = 2 * L + l.length := by simp [q, Q]; omega
  let e : Q ≃ Fin q := Fintype.equivFin Q
  let eV : Fin b ⊕ Q ≃ Fin b ⊕ Fin q := Equiv.sumCongr (.refl _) e
  let test : Fin (l.length + 1) → (Fin b ⊕ Fin q → ℕ) → Prop :=
    Fin.lastCases (fun α => (α ∘ eV) (.inr (.inr (.inr r₀))) = 1)
      (fun r α => wireTest r (α ∘ eV))
  have htestDep : ∀ c, ∃ S : Finset (Fin b ⊕ Fin q), S.card ≤ n + 2 ∧ DependsOn (test c) S := by
    intro c
    refine Fin.lastCases ?_ (fun r => ?_) c
    · refine ⟨{eV (.inr (.inr (.inr r₀)))}, by rw [Finset.card_singleton]; omega, fun α₁ α₂ h => ?_⟩
      simp only [test, Fin.lastCases_last, Function.comp_apply]
      rw [h _ (by simp)]
    · obtain ⟨S, hcard, hdep⟩ := hwireDep r
      refine ⟨S.map eV.toEmbedding, by simpa using hcard, fun α₁ α₂ h => ?_⟩
      simp only [test, Fin.lastCases_castSucc]
      exact hdep fun u hu => h (eV u) (Finset.mem_map.2 ⟨u, hu, rfl⟩)
  obtain ⟨F, hFplane, hFval⟩ := gridClaim 2 b q (l.length + 1) (n + 2) test (by omega) hb htestDep
  have hk : 4 * (b + q + 1) * (l.length + 1 + 1) ≤ 4 * (4 * L + L ^ K + 2) ^ 2 := by
    have h1 : b + q + 1 ≤ 4 * L + L ^ K + 2 := by omega
    have h2' : l.length + 1 + 1 ≤ 4 * L + L ^ K + 2 := by omega
    calc 4 * (b + q + 1) * (l.length + 1 + 1)
        ≤ 4 * (4 * L + L ^ K + 2) * (4 * L + L ^ K + 2) := by gcongr
      _ = 4 * (4 * L + L ^ K + 2) ^ 2 := by ring
  refine ⟨F, hFplane.mono hk, fun x => ?_⟩
  let ys : List ℕ := (List.range b).map fun k => (x k).toNat
  have hys : Below 2 b ys :=
    ⟨by simp [ys], fun y hy => by rcases List.mem_map.1 hy with ⟨k, _, rfl⟩; cases x k <;> simp⟩
  rw [hFval ys hys]
  let X : ℕ := Nat.ofBits fun k : Fin b => x k
  let Xfin : Fin (2 ^ L) := ⟨X, (Nat.ofBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by omega) hL)⟩
  let decode : (Fin L → Fin 2) ≃ Fin (2 ^ L) :=
    { toFun := fun g => ⟨Nat.ofBits fun k => decide ((g k).1 = 1), Nat.ofBits_lt_two_pow _⟩
      invFun := fun a k => ⟨(a.1.testBit k.1).toNat, by cases a.1.testBit k.1 <;> simp⟩
      left_inv := fun g => by
        funext k
        apply Fin.ext
        simp only [Nat.testBit_ofBits, k.2, ↓reduceDIte, Fin.eta]
        generalize g k = y
        fin_cases y <;> rfl
      right_inv := fun a => by
        apply Fin.ext
        have hdec : (fun k : Fin L => decide ((a.1.testBit k.1).toNat = 1)) =
            (fun k : Fin L => a.1.testBit k.1) := by
          funext k; cases a.1.testBit k.1 <;> rfl
        simp only [hdec, Nat.ofBits_testBit, Nat.mod_eq_of_lt a.2] }
  let vOf : Fin (2 ^ L) → Fin (2 ^ L) → Fin 3 → Fin (2 ^ L) := fun a f => ![Xfin, a, f]
  have hassign_x : ∀ (z : Fin q → Fin 2) (k : Fin b),
      (assign ys z ∘ eV) (.inl k) = ((Xfin : ℕ).testBit k).toNat := by
    intro z k
    have hlt : k.1 < ys.length := by simpa [ys] using k.2
    simp only [Function.comp_apply, eV, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
      assign, Sum.elim_inl, List.getD_eq_getElem _ _ hlt, ys, List.getElem_map, List.getElem_range,
      Xfin, X, Nat.testBit_ofBits, k.2, ↓reduceDIte]
  have hX_hi : ∀ k, b ≤ k → (Xfin : ℕ).testBit k = false := fun k hk => by
    simp [Xfin, X, Nat.testBit_ofBits, Nat.not_lt.2 hk]
  have hok_iff : ∀ a f : Fin (2 ^ L), (l[r₀] (vOf a f)).toNat = 1 ↔ ok X a.1 f.1 := by
    intro a f
    have hget : l[r₀] = l.get r₀ := rfl
    rw [hget, hr₀]
    dsimp only [vOf, Xfin]
    by_cases h : ok X a.1 f.1 <;> simp [h]
  have hwire_of : ∀ (z : Fin q → Fin 2),
      let a := decode fun k => z (e (.inl k))
      let f := decode fun k => z (e (.inr (.inl k)))
      (∀ c, test c (assign ys z)) ↔
        (∀ r, (z (e (.inr (.inr r)))).1 = (l[r] (vOf a f)).toNat) ∧ ok X a.1 f.1 := by
    intro z a f
    have ha : ∀ k : Fin L, (assign ys z ∘ eV) (.inr (.inl k)) = ((vOf a f 1 : ℕ).testBit k).toNat := by
      intro k
      have := congrArg (fun g => (g k).1) (decode.left_inv fun k => z (e (.inl k)))
      simpa [assign, eV, decode, a, vOf] using this.symm
    have hf : ∀ k : Fin L, (assign ys z ∘ eV) (.inr (.inr (.inl k))) = ((vOf a f 2 : ℕ).testBit k).toNat := by
      intro k
      have := congrArg (fun g => (g k).1) (decode.left_inv fun k => z (e (.inr (.inl k))))
      simpa [assign, eV, decode, f, vOf] using this.symm
    have hwe := hwireEq (assign ys z ∘ eV) (vOf a f) (hassign_x z) hX_hi ha hf
    constructor
    · intro hz
      have hw : ∀ r, (z (e (.inr (.inr r)))).1 = (l[r] (vOf a f)).toNat := by
        simpa [assign, eV] using hwe.1 fun r => by simpa [test] using hz r.castSucc
      refine ⟨hw, (hok_iff a f).1 ?_⟩
      have hlast : (z (e (.inr (.inr r₀)))).1 = 1 := by simpa [test, assign, eV] using hz (Fin.last l.length)
      rw [← hw r₀, hlast]
    · rintro ⟨hw, hok⟩ c
      refine Fin.lastCases ?_ (fun r => ?_) c
      · simp only [test, Fin.lastCases_last, Function.comp_apply, eV, Equiv.sumCongr_apply,
          Sum.map_inr, assign, Sum.elim_inr]
        rw [hw r₀, (hok_iff a f).2 hok]
      · simp only [test, Fin.lastCases_castSucc]
        exact hwe.2 (by simpa [assign, eV] using hw) r
  let φ : {z : Fin q → Fin 2 // ∀ c, test c (assign ys z)} ≃
      {p : Fin (2 ^ L) × Fin (2 ^ L) // ok X p.2.1 p.1.1} :=
    { toFun := fun ⟨z, hz⟩ =>
        ⟨(decode fun k => z (e (.inr (.inl k))), decode fun k => z (e (.inl k))),
          ((hwire_of z).1 hz).2⟩
      invFun := fun ⟨⟨f, a⟩, hok⟩ =>
        let z0 : Q → Fin 2 := fun u =>
          match u with
          | .inl k => decode.symm a k
          | .inr (.inl k) => decode.symm f k
          | .inr (.inr r) => ⟨(l[r] (vOf a f)).toNat, by cases l[r] (vOf a f) <;> simp⟩
        ⟨z0 ∘ e.symm, by
          refine (hwire_of (z0 ∘ e.symm)).2 ?_
          have ha' : decode (fun k => (z0 ∘ e.symm) (e (.inl k))) = a := by
            simpa [z0] using decode.apply_symm_apply a
          have hf' : decode (fun k => (z0 ∘ e.symm) (e (.inr (.inl k)))) = f := by
            simpa [z0] using decode.apply_symm_apply f
          rw [ha', hf']
          exact ⟨fun r => by simp [z0], hok⟩⟩
      left_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext
        funext j
        obtain ⟨u, rfl⟩ := e.surjective j
        rcases u with k | k | r
        · simpa using congrFun (decode.left_inv fun k => z (e (.inl k))) k
        · simpa using congrFun (decode.left_inv fun k => z (e (.inr (.inl k)))) k
        · apply Fin.ext
          simpa using (((hwire_of z).1 hz).1 r).symm
      right_inv := fun ⟨⟨f, a⟩, hok⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · simpa using decode.apply_symm_apply f
        · simpa using decode.apply_symm_apply a }
  rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun f => ∑ a : Fin (2 ^ L), if ok X a.1 f then 1 else 0)]
  exact Finset.sum_congr rfl fun f _ => Fin.sum_univ_eq_sum_range (fun a => if ok X a f then 1 else 0) (2 ^ L)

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
  let X (y : Setting h w') (i : Fin (2 ^ h)) : ℕ :=
    Nat.ofBits fun k : Fin (numLegs h w') => nodeBits x y i k
  have hX_mod (y : Setting h w') (i : Fin (2 ^ h)) : X y i % 2 ^ h ^ 3 = input h x i := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < h ^ 3
    · have hk' : k < numLegs h w' := by unfold numLegs; omega
      simp [X, Nat.testBit_ofBits, hk, hk', nodeBits]
    · have hlt : input h x i < 2 ^ h ^ 3 := Nat.mod_lt _ (by positivity)
      have hle : 2 ^ h ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      simp [hk, Nat.testBit_eq_false_of_lt (hlt.trans_le hle)]
  have hX_mod_h (y : Setting h w') (i : Fin (2 ^ h)) : X y i % 2 ^ h ^ 3 % 2 ^ h = i.1 := by
    rw [hX_mod, input]
    have hdvd : 2 ^ h ∣ 2 ^ h ^ 3 := Nat.pow_dvd_pow 2 (Nat.le_self_pow (by omega) h)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  have hX_leg (y : Setting h w') (i : Fin (2 ^ h)) {r q : ℕ} (hr : r < h) (hq : q < 2 * w') :
      (X y i).testBit (h ^ 3 + 2 * w' * r + q) =
        if hp : q < w' then y i ⟨r, hr⟩ ⟨q, hp⟩
        else if hp' : 2 * w' - 1 - q < w' then y (neighbour i r) ⟨r, hr⟩ ⟨2 * w' - 1 - q, hp'⟩
        else false := by
    have hk : h ^ 3 + 2 * w' * r + q < numLegs h w' := by unfold numLegs; nlinarith
    have hnot : ¬ (h ^ 3 + 2 * w' * r + q < h ^ 3) := by omega
    have hsub : h ^ 3 + 2 * w' * r + q - h ^ 3 = 2 * w' * r + q := by omega
    have hdiv : (2 * w' * r + q) / (2 * w') = r := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, add_zero]
    have hmod : (2 * w' * r + q) % (2 * w') = q := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    simp [X, Nat.testBit_ofBits, hk, nodeBits, hnot, hsub, hdiv, hmod, hr]
  have hX_out (y : Setting h w') (i : Fin (2 ^ h)) {r p : ℕ} (hr : r < h) (hp : p < w') :
      (X y i).testBit (h ^ 3 + 2 * w' * r + p) = y i ⟨r, hr⟩ ⟨p, hp⟩ := by
    rw [hX_leg y i hr (by omega), dif_pos hp]
  have hX_in (y : Setting h w') (i : Fin (2 ^ h)) {r p : ℕ} (hr : r < h) (hp : p < w') :
      (X y i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p)) = y (neighbour i r) ⟨r, hr⟩ ⟨p, hp⟩ := by
    have hge : ¬ (2 * w' - 1 - p < w') := by omega
    have hrev : 2 * w' - 1 - (2 * w' - 1 - p) = p := by omega
    rw [hX_leg y i hr (by omega), dif_neg hge]
    simp [hrev, hp]
  have hbit_sum (n k : ℕ) : ∑ p ∈ range k, 2 ^ p * (n.testBit p).toNat = n % 2 ^ k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ m ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]
  have hneg_mod (n : ℕ) : (-1 : ℝ) ^ (n % 2) = (-1 : ℝ) ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    simp
  have hconst_f (f : Fin (2 ^ h) → Fin 2)
      (hf : ∀ i : Fin (2 ^ h), ((f (neighbour i 0)).1 = 1 ↔ (f i).1 = 1)) :
      f = (fun _ => 0) ∨ f = (fun _ => 1) := by
    have hstep (i : Fin (2 ^ h)) : f (neighbour i 0) = f i := by
      ext
      have hi := hf i
      have h1 := (f (neighbour i 0)).2
      have h2 := (f i).2
      omega
    have hval : ∀ k (hk : k < 2 ^ h), f ⟨k, hk⟩ = f 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < 2 ^ h := by omega
        have hnb : neighbour ⟨k, hk'⟩ 0 = ⟨k + 1, hk⟩ := by
          ext; simp [neighbour, Nat.mod_eq_of_lt hk]
        rw [← hnb, hstep, ih hk']
    by_cases h0 : (f 0).1 = 0
    · left; exact funext fun i => (hval i.1 i.2).trans (Fin.ext h0)
    · right; exact funext fun i => (hval i.1 i.2).trans (Fin.ext (by have := (f 0).2; omega))
  let y₀ (f : Fin (2 ^ h) → Fin 2) (a : Fin (2 ^ h) → Fin (2 ^ M.len)) : Setting h w' :=
    fun i _ p => if p.1 < w then (a i).1.testBit p.1 else decide ((f i).1 = 1)
  have hy₀_cond1 (f : Fin (2 ^ h) → Fin 2) (a : Fin (2 ^ h) → Fin (2 ^ M.len)) (i : Fin (2 ^ h)) :
      ∀ r < h, ∀ p < w',
        ((X (y₀ f a) i).testBit (h ^ 3 + 2 * w' * r + p) = true ↔
          if p < w then (a i).1.testBit p = true else (f i).1 = 1) := by
    intro r hr p hp
    rw [hX_out (y₀ f a) i hr hp]
    by_cases hpw : p < w <;> simp [y₀, hpw]
  have hy₀_cond2 (f : Fin (2 ^ h) → Fin 2) (a : Fin (2 ^ h) → Fin (2 ^ M.len)) (i : Fin (2 ^ h)) :
      ((X (y₀ f a) i).testBit (h ^ 3 + 2 * w' * 0 + (2 * w' - 1 - w)) = true) ↔
        (f (neighbour i 0)).1 = 1 := by
    rw [hX_in (y₀ f a) i (by omega) hw]
    simp [y₀]
  have hrearr :
      ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half (X y i) a f =
      ∑ f : Fin (2 ^ h) → Fin 2, ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
        ∑ y : Setting h w', ∏ i, nodeWeight M h w w' half (X y i) (a i) (f i) := by
    simp_rw [Fintype.prod_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hsum_y (f : Fin (2 ^ h) → Fin 2) (a : Fin (2 ^ h) → Fin (2 ^ M.len)) :
      ∑ y : Setting h w', ∏ i, nodeWeight M h w w' half (X y i) (a i) (f i) =
      ∏ i, nodeWeight M h w w' half (X (y₀ f a) i) (a i) (f i) := by
    refine Finset.sum_eq_single (y₀ f a) (fun y _ hy => ?_) (fun h => absurd (mem_univ _) h)
    have hex : ∃ i r p, y i r p ≠ y₀ f a i r p := by
      by_contra h
      push Not at h
      exact hy (funext fun i => funext fun r => funext fun p => h i r p)
    obtain ⟨i, r, p, hne⟩ := hex
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [nodeWeight, if_neg]
    intro hok
    have hbit := hok.1 r.1 r.2 p.1 p.2
    rw [hX_out y i r.2 p.2] at hbit
    apply hne
    apply Bool.eq_iff_iff.2
    by_cases hp : p.1 < w <;> simp [y₀, hp] at hbit ⊢ <;> exact hbit
  let G (f : Fin (2 ^ h) → Fin 2) : ℝ :=
    ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len), ∏ i, nodeWeight M h w w' half (X (y₀ f a) i) (a i) (f i)
  have hne01 : (fun _ : Fin (2 ^ h) => (0 : Fin 2)) ≠ (fun _ => 1) :=
    fun h => absurd (congrFun h 0) (by decide)
  have hsum_f : ∑ f : Fin (2 ^ h) → Fin 2, G f = G (fun _ => 0) + G (fun _ => 1) := by
    rw [← Finset.sum_pair hne01]
    refine (Finset.sum_subset (subset_univ _) fun f _ hf => ?_).symm
    simp only [mem_insert, mem_singleton, not_or] at hf
    have hnc : ¬ ∀ i : Fin (2 ^ h), ((f (neighbour i 0)).1 = 1 ↔ (f i).1 = 1) :=
      fun h => (hconst_f f h).elim hf.1 hf.2
    rw [not_forall] at hnc
    obtain ⟨i, hi⟩ := hnc
    refine Finset.sum_eq_zero fun a _ => Finset.prod_eq_zero (mem_univ i) ?_
    rw [nodeWeight, if_neg]
    intro hok
    exact hi ((hy₀_cond2 f a i).symm.trans hok.2.1)
  have hG0 : G (fun _ => 0) = M.value h w x := by
    unfold G Machine.value
    refine Finset.sum_congr rfl fun a _ => ?_
    have hok_iff (i : Fin (2 ^ h)) :
        NodeOk M h w w' half (X (y₀ (fun _ => 0) a) i) (a i) 0 ↔
        M.ok (input h x i) (a i) (∑ r ∈ range h, (a (neighbour i r) : ℕ) % 2 ^ w * 2 ^ (w * r)) = true := by
      unfold NodeOk
      have hsum_arg :
          (∑ r ∈ range h, (∑ p ∈ range w, 2 ^ p *
            ((X (y₀ (fun _ => 0) a) i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r)) =
          ∑ r ∈ range h, (a (neighbour i r) : ℕ) % 2 ^ w * 2 ^ (w * r) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        congr 1
        rw [← hbit_sum (a (neighbour i r)).1 w]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mem_range] at hp
        rw [hX_in (y₀ (fun _ => 0) a) i hr (hp.trans hw)]
        simp [y₀, hp]
      have h01 : ¬ ((0 : ℕ) = 1) := by omega
      rw [if_neg h01, hX_mod, hsum_arg]
      exact ⟨fun h => h.2.2, fun h => ⟨hy₀_cond1 (fun _ => 0) a i, (hy₀_cond2 (fun _ => 0) a i).trans Iff.rfl, h⟩⟩
    by_cases hok : ∀ i : Fin (2 ^ h),
        M.ok (input h x i) (a i) (∑ r ∈ range h, (a (neighbour i r) : ℕ) % 2 ^ w * 2 ^ (w * r)) = true
    · rw [if_pos hok]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_zero]
      rw [nodeWeight, if_pos ((hok_iff i).2 (hok i))]
      simp [parity, expo, Guess.wt, hneg_mod]
    · rw [if_neg hok]
      rw [not_forall] at hok
      obtain ⟨i, hi⟩ := hok
      refine Finset.prod_eq_zero (mem_univ i) ?_
      simp only [Fin.val_zero]
      rw [nodeWeight, if_neg]
      exact fun h => hi ((hok_iff i).1 h)
  have hG1 : G (fun _ => 1) = (half.toNat : ℝ) / 2 := by
    unfold G
    cases half with
    | false =>
      simp only [Bool.toNat_false, Nat.cast_zero, zero_div]
      refine Finset.sum_eq_zero fun a _ => Finset.prod_eq_zero (mem_univ 0) ?_
      rw [nodeWeight, if_neg]
      intro hok
      have h3 := hok.2.2
      simp at h3
    | true =>
      let a₀ : Fin (2 ^ h) → Fin (2 ^ M.len) := fun _ => 0
      rw [Finset.sum_eq_single a₀]
      · have hprod :
            ∏ i : Fin (2 ^ h), nodeWeight M h w w' true (X (y₀ (fun _ => 1) a₀) i) (a₀ i) (1 : Fin 2) =
            ∏ i : Fin (2 ^ h), if i = 0 then (2⁻¹ : ℝ) else 1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hok : NodeOk M h w w' true (X (y₀ (fun _ => 1) a₀) i) (a₀ i) (1 : Fin 2) :=
            ⟨hy₀_cond1 (fun _ => 1) a₀ i, (hy₀_cond2 (fun _ => 1) a₀ i).trans Iff.rfl, by simp [a₀]⟩
          rw [nodeWeight, if_pos hok]
          simp only [Fin.val_one, parity, expo, ↓reduceIte, pow_zero, one_mul, hX_mod_h]
          by_cases hi : i = 0
          · subst hi; simp
          · have hi' : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
            simp [hi, hi']
        rw [hprod, Finset.prod_ite_eq']
        simp
      · intro a _ ha
        have hex : ∃ i, a i ≠ 0 := by
          by_contra h
          push Not at h
          exact ha (funext h)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (mem_univ i) ?_
        rw [nodeWeight, if_neg]
        intro hok
        have h3 := hok.2.2
        simp at h3
        exact hi h3
      · intro h; exact absurd (mem_univ _) h
  change ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len),
    nodeWeight M h w w' half (X y i) a f = _
  rw [hrearr]
  simp_rw [hsum_y]
  change ∑ f : Fin (2 ^ h) → Fin 2, G f = _
  rw [hsum_f, hG0, hG1]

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
  intro K
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (fast_accepts K)
  let C₁ : ℕ := 4 * (K + 4) * (2 * K₁ + 7)
  refine ⟨8 * (K + 4) + C₁ + 12,
    eventually_atTop.2 ⟨1, fun t ht h n w w' M half hh hn_lo _ hw hw' hM => ?_⟩⟩
  let K' : ℕ := 8 * (K + 4) + C₁ + 12
  let T : ℕ := h ^ K
  let L : ℕ := h ^ (K + 4)
  let m : ℕ := 2 ^ (n + 3)
  let k : ℕ := 4 * (4 * L + L ^ K₁ + 2) ^ 2
  have hh2 : h = 2 ^ (4 * t) := by
    rw [hh, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have hh16 : 16 ≤ h := by
    rw [hh]
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 16) ht
  have hh1 : 1 ≤ h := by omega
  have hL16 : 16 ≤ L := hh16.trans (by
    simpa using Nat.pow_le_pow_right hh1 (show 1 ≤ K + 4 by omega))
  have hL_pow : L = 2 ^ (4 * (K + 4) * t) := by
    dsimp only [L]
    rw [hh2, ← pow_mul]
    congr 1
    ring
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ hh1
  have hn2 : 2 ≤ n :=
    le_trans (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) ht) hn_lo
  have htn : t ≤ n := Nat.lt_two_pow_self.le.trans hn_lo
  have hb1 : 1 ≤ numLegs h w' := by
    dsimp only [numLegs]
    have : 1 ≤ h ^ 3 := Nat.one_le_pow _ _ hh1
    omega
  have hbL : numLegs h w' ≤ L := by
    have h1 : h ^ 3 ≤ h ^ (K + 3) := Nat.pow_le_pow_right hh1 (by omega)
    have h2 : h ^ (K + 1) ≤ h ^ (K + 3) := Nat.pow_le_pow_right hh1 (by omega)
    have h3 : 2 * h * w' ≤ 2 * h ^ (K + 1) := by
      calc 2 * h * w' ≤ 2 * h * h ^ K := Nat.mul_le_mul_left _ hw'
        _ = 2 * h ^ (K + 1) := by rw [pow_succ]; ring
    have h4 : 3 * h ^ (K + 3) ≤ h ^ (K + 4) := by
      calc 3 * h ^ (K + 3) ≤ h * h ^ (K + 3) := Nat.mul_le_mul_right _ (by omega)
        _ = h ^ (K + 4) := by rw [← pow_succ']
    dsimp only [numLegs, L]
    omega
  have hplane_ex : ∀ τ : Fin (T + 1) × Fin 2, ∃ F, Plane m k (numLegs h w') F ∧ ∀ z : ℕ → Bool,
      F ((List.range (numLegs h w')).map fun j => (z j).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L),
          if Accepts M h w w' half τ.1 τ.2 (Nat.ofBits fun j : Fin (numLegs h w') => z j) a f then 1 else 0 := by
    intro τ
    let p : Node K :=
      ⟨(![h, n, w, w', (τ.1 : ℕ), (τ.2 : ℕ)], M, half), hn2, hM, fun i => by
        fin_cases i
        · exact hw.le.trans hw'
        · exact hw'
        · exact Nat.le_of_lt_succ τ.1.2
        · exact (Nat.le_of_lt_succ τ.2.2).trans hT1⟩
    have hfast : Fast h n K₁ fun X a f => if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 := by
      convert hK₁ K₁ le_rfl p <;> rfl
    exact fast_plane hfast
      (by simpa [L] using Nat.pow_le_pow_right hh1 (show 1 ≤ K + 4 by omega))
      (by omega) hb1 hbL fun _ _ _ hacc => hacc.1
  choose N hN_plane hN_eq using hplane_ex
  have hk_pow : k ≤ 2 ^ (C₁ * t) := by
    have hL1 : 1 ≤ L := by omega
    have h4L : 4 * L ≤ L ^ (K₁ + 2) := by
      have hsq : 4 * L ≤ L ^ 2 := by rw [sq]; nlinarith [hL16]
      exact hsq.trans (Nat.pow_le_pow_right hL1 (by omega))
    have hLK : L ^ K₁ ≤ L ^ (K₁ + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have h2L : 2 ≤ L ^ (K₁ + 2) := (by omega : 2 ≤ L).trans (by
      simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ K₁ + 2 by omega))
    have hsum : 4 * L + L ^ K₁ + 2 ≤ L ^ (K₁ + 3) := by
      have h3 : 3 * L ^ (K₁ + 2) ≤ L ^ (K₁ + 3) := by
        calc 3 * L ^ (K₁ + 2) ≤ L * L ^ (K₁ + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = L ^ (K₁ + 3) := by rw [← pow_succ']
      omega
    have hkL : k ≤ L ^ (2 * K₁ + 7) := by
      calc k = 4 * (4 * L + L ^ K₁ + 2) ^ 2 := rfl
        _ ≤ L * (L ^ (K₁ + 3)) ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hsum 2)
        _ = L ^ (2 * K₁ + 7) := by
            rw [← pow_mul, ← pow_succ']
            congr 1
            ring
    calc k ≤ L ^ (2 * K₁ + 7) := hkL
      _ = 2 ^ (C₁ * t) := by
          rw [hL_pow, ← pow_mul]
          congr 1
          dsimp only [C₁]
          ring
  have hk_le : k ≤ 2 ^ (K' * t) :=
    hk_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right t (by dsimp only [K']; omega)))
  have hcard_le : Fintype.card (Fin (T + 1) × Fin 2) ≤ 2 ^ (8 * (K + 4) * t) := by
    have hTL : T ≤ L := Nat.pow_le_pow_right hh1 (by omega)
    have hL2 : Fintype.card (Fin (T + 1) × Fin 2) ≤ L ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [sq]
      nlinarith [hL16, hTL]
    calc Fintype.card (Fin (T + 1) × Fin 2) ≤ L ^ 2 := hL2
      _ = 2 ^ (8 * (K + 4) * t) := by
          rw [hL_pow, ← pow_mul]
          congr 1
          ring
  have hn_bound : Fintype.card (Fin (T + 1) × Fin 2) * k * m ^ 3 ≤ 2 ^ (K' * n) := by
    have hm3 : m ^ 3 = 2 ^ (3 * n + 9) := by
      dsimp only [m]
      rw [← pow_mul]
      congr 1
      ring
    have hexp : 8 * (K + 4) * t + C₁ * t + (3 * n + 9) ≤ K' * n := by
      have h8 : 8 * (K + 4) * t ≤ 8 * (K + 4) * n := Nat.mul_le_mul_left _ htn
      have hC : C₁ * t ≤ C₁ * n := Nat.mul_le_mul_left _ htn
      dsimp only [K']
      nlinarith [hn2]
    calc Fintype.card (Fin (T + 1) × Fin 2) * k * m ^ 3
        ≤ 2 ^ (8 * (K + 4) * t) * 2 ^ (C₁ * t) * 2 ^ (3 * n + 9) := by
          rw [hm3]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hcard_le hk_pow)
      _ = 2 ^ (8 * (K + 4) * t + C₁ * t + (3 * n + 9)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (K' * n) := Nat.pow_le_pow_right (by norm_num) hexp
  have hcnt0 : ∀ τ : Fin (T + 1) × Fin 2, 0 ≤ tagCounter τ.1 τ.2 := by
    intro τ j
    dsimp [tagCounter]
    split_ifs <;> positivity
  have hcnt1 : ∀ (τ : Fin (T + 1) × Fin 2) (j : ℕ), tagCounter τ.1 τ.2 j ≤ 2 ^ (K' * t) := by
    intro τ j
    have hT_pow : T ≤ 2 ^ (K' * t) := by
      have : T = 2 ^ (4 * K * t) := by
        dsimp only [T]
        rw [hh2, ← pow_mul]
        congr 1
        ring
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right t (by dsimp only [K']; omega))
    have hT_int : (T : ℤ) ≤ 2 ^ (K' * t) := by exact_mod_cast hT_pow
    dsimp [tagCounter]
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_of_lt_succ τ.1.2) hT_int
    · exact le_trans (by exact_mod_cast (Nat.le_of_lt_succ τ.2.2).trans hT1) hT_int
    · positivity
  have hcnt2 : ∀ (τ : Fin (T + 1) × Fin 2) (j : ℕ), K' * t ≤ j → tagCounter τ.1 τ.2 j = 0 := by
    intro τ j hj
    have hj2 : 2 ≤ j := by
      have hK'2 : 2 ≤ K' := by dsimp only [K']; omega
      nlinarith
    dsimp [tagCounter]
    split_ifs <;> omega
  obtain ⟨P, hPfits, hPval⟩ :=
    kit_of_planes hD (fun τ : Fin (T + 1) × Fin 2 => tagCounter τ.1 τ.2)
      hb1 (by simpa [m] using Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ n + 3 by omega))
      hN_plane hk_le hn_bound hcnt0 hcnt1 hcnt2
  refine ⟨P, hPfits, fun x => ?_⟩
  rw [hPval x, ← sum_nodeWeight hh1 hw]
  refine sum_congr rfl fun y _ => prod_congr rfl fun i _ => ?_
  simp_rw [hN_eq]
  exact sum_accepts hT1 hM.guess.share_le (by omega)
    (hM.guess.len_le.trans (Nat.pow_le_pow_right hh1 (by omega)))
    (Nat.ofBits_lt_two_pow _)

end GaussianFoundations.Seed.Circ
