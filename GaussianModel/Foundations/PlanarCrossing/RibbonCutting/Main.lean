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
      (∀ y ∈ X, ∀ j < 3, F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 → fld F.par.hb y j = fld F.par.hb y 3) ∧
      (∀ y ∈ X, F.par.own y 0 % 2 ^ F.par.a = F.par.vert y) ∧
      (∀ y ∈ X, ∀ t < F.par.s, Step (2 ^ F.par.k) (2 ^ F.par.a) X F.par.own F.par.nb t y) ∧
      (∀ y ∈ X, ∀ t ≤ F.par.s, ∃ y' ∈ X, F.par.vert y' = F.par.own y t % 2 ^ F.par.a) ∧
      (∀ y ∈ X, F.par.own y F.par.s < 2 ^ F.par.a) ∧
      ∀ y ∈ X, ∀ y' ∈ X, F.par.own y' F.par.s = F.par.own y F.par.s := by
  have h_nodup : (allPorts (F.net X.val)).Nodup ↔
      ∀ y ∈ X, ∀ j < F.len y, ∀ y' ∈ X, ∀ j' < F.len y', F.port y j = F.port y' j' → y = y' ∧ j = j' := by
    let S : Finset (Σ _ : ℕ, ℕ) := X.sigma fun y => Finset.range (F.len y)
    have hall : allPorts (F.net X.val) = S.val.map fun p => toPort (F.port p.1 p.2) := by
      rw [F.net_eq, allPorts, Multiset.bind_map]
      simp only [S, Finset.sigma, Multiset.sigma, Multiset.map_bind, Multiset.map_map,
        Finset.range_val]
      rfl
    have hto : Function.Injective toPort := fun a b h => by
      have h1 : a / 2 = b / 2 := congrArg Prod.fst h
      have h2 : (a % 2 = 1) ↔ (b % 2 = 1) := by simpa [toPort] using congrArg Prod.snd h
      omega
    rw [hall, Multiset.nodup_map_iff_inj_on S.nodup]
    constructor
    · intro h y hy j hj y' hy' j' hj' heq
      have hp : (⟨y, j⟩ : Σ _ : ℕ, ℕ) = ⟨y', j'⟩ :=
        h ⟨y, j⟩ (by simp [S, hy, hj]) ⟨y', j'⟩ (by simp [S, hy', hj']) (by simp [heq])
      simpa using hp
    · intro h p hp q hq heq
      simp only [S, Finset.mem_val, Finset.mem_sigma, Finset.mem_range] at hp hq
      obtain ⟨h1, h2⟩ := h p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2 (hto heq)
      exact Sigma.ext h1 (heq_of_eq h2)
  have h_idle : ∀ y, F.idx y < F.size → ∀ j,
      (∀ e b, (F.ports (F.par.vert y))[j]? ≠ some (.inr e, b)) ↔
        F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 := by
    intro y hi j
    have hh : 0 < F.h := by
      have := F.k_le
      omega
    rw [Framed.ports, globalPorts, List.getElem?_map, ← Framed.idx]
    cases hr : (F.raw (F.idx y))[j]? with
    | none =>
      simp [Framed.kind, Framed.place, hr, pow_pos hh]
    | some d =>
      have hmem : d ∈ F.P.ports (F.tile ⟨F.idx y, hi⟩).1 := by
        have := List.mem_of_getElem? hr
        simpa [Framed.raw, hi] using this
      rcases d with ⟨⟨k, z⟩ | e, b⟩
      · have hz : z < 2 := ((F.tile ⟨F.idx y, hi⟩).2 k z b hmem).2
        by_cases hk : k < F.h ^ 3
        · simp [Framed.kind, Framed.place, hr, hk, hz]
        · simp only [Option.map_some, hk, ↓reduceIte, Framed.kind, Framed.place, hr,
            Option.elim_some, Sum.elim_inl, and_false, iff_false, not_forall, not_not]
          split_ifs <;> exact ⟨_, _, rfl⟩
      · simp [Framed.kind, hr]
        omega
  simp only [Framed.Sound, Finset.sum_const, smul_eq_mul, mul_one, h_nodup]
  constructor
  · rintro ⟨hp, hcard, hidx, hport⟩
    refine ⟨Finset.card_pos.2 hp.nonempty, hcard, hport, hidx, hp.lt, ?_, hp.first, hp.step,
      hp.inside, hp.last, hp.one⟩
    intro y hy j hj hkp
    exact hp.idle y hy j hj ((h_idle y (hidx y hy) j).2 hkp)
  · rintro ⟨hpos, hcard, hport, hidx, hlt, hidle, hfirst, hstep, hinside, hlast, hone⟩
    refine ⟨⟨Finset.card_pos.1 hpos, hlt, ?_, hfirst, hstep, hinside, hlast, hone⟩,
      hcard, hidx, hport⟩
    intro y hy j hj hne
    exact hidle y hy j hj ((h_idle y (hidx y hy) j).1 hne)

/-! ### Polynomial-size circuit computability -/

section Circuits

variable {D : ℕ} {S : ℕ → Framed}
variable (hw : ∀ i, (S i).w ≤ (S i).h ^ D) (hQ : ∀ i, (S i).par.Q ≤ (S i).h ^ D)
variable {Ω : Type} [Ctx Ω] {P : Ω → ℕ} {a b c d : Ω → ℕ}

lemma easy_fld (hc : Easy c) (ha : Easy a) (hb : Easy b) : Easy fun ω => fld (c ω) (a ω) (b ω) := by
  unfold fld; easy

lemma easy_pair (ha : Easy a) (hb : Easy b) : Easy fun ω => Nat.pair (a ω) (b ω) := by
  unfold Nat.pair; easy

lemma easy_quad (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Easy fun ω => quad (a ω) (b ω) (c ω) (d ω) := easy_pair (easy_pair ha hb) (easy_pair hc hd)

lemma easy_idx (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) :
    Easy fun ω => (S (P ω)).idx (a ω) := by
  have hk : Short fun ω => (S (P ω)).k := hP.short (fun i => (S i).k) 1 fun i => by have := (S i).k_le; simp; omega
  have hb : Short fun ω => (S (P ω)).par.hb := by unfold Par.hb Par.d Par.s Framed.par; easy [hk]
  unfold Framed.idx Par.vert; easy [easy_fld, hb]

lemma easy_table (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P)
    (T : Framed → ℕ → ℕ → ℕ) (h1 : ∀ F : Framed, ∀ i j, T F i j ≤ 2 ^ F.h * 4)
    (h0 : ∀ (F : Framed) i j, (F.raw i).length ≤ j → T F i j = 0) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => T (S (P ω)) (a ω) (b ω) := by
  refine hP.table (fun i => T (S i)) 2 (fun i x j => (h1 _ x j).trans ?_) (fun i x j h => ?_) ha hb <;>
    have := (S i).sq_le
  · exact (pow_add 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  · have h := not_le.1 (mt (h0 _ x j) h)
    refine ⟨lt_of_lt_of_le ?_ (S i).size_le, by have := (S i).length_raw_le_three x; omega⟩
    by_contra c; simp [Framed.raw, c] at h

lemma easy_place (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => (S (P ω)).place (a ω) (b ω) :=
  easy_table hP Framed.place (fun F i j => by have := F.place_le i j; have := F.legs; omega)
    (fun F i j h => by simp [Framed.place, h]) ha hb

lemma easy_kind (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => (S (P ω)).kind (a ω) (b ω) :=
  easy_table hP Framed.kind (fun F i j => by have := F.place_le i j; have := F.h.two_pow_pos; omega)
    (fun F i j h => by simp [Framed.kind, h]) ha hb

lemma short_len (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) :
    Short fun ω => (S (P ω)).len (a ω) := by
  have : Easy fun ω => (S (P ω)).len (a ω) := easy_table hP (fun F i j => (F.raw i).length - j)
    (fun F i j => by have := F.length_raw_le_three i; have := F.h.two_pow_pos; omega) (fun _ _ _ h => by omega)
    (easy_idx hP ha) (.const 0)
  have : Short fun ω => min ((S (P ω)).len (a ω)) 3 := by easy
  simpa [Framed.len, Framed.length_raw_le_three] using this

include hw in
lemma easy_port (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => (S (P ω)).port (a ω) (b ω) := by
  have hsw : Short fun ω => (S (P ω)).w := hP.short (fun i => (S i).w) D hw
  have hk : Short fun ω => (S (P ω)).k := hP.short (fun i => (S i).k) 1 fun i => by have := (S i).k_le; simp; omega
  have hb' : Short fun ω => (S (P ω)).par.hb := by unfold Par.hb Par.d Par.s Framed.par; easy [hk]
  unfold Framed.port codeOf wordOf sideOf Par.vert
  easy [hsw, hb', easy_fld, easy_place, easy_kind, easy_idx, easy_pair, easy_quad]

section AfterPort

attribute [local irreducible] Framed.port Framed.len Framed.elt Framed.piece Framed.idx Framed.place Framed.kind
  fld Par.own Par.nb Par.vert mass pull Choice IsCode

include hw hQ in
lemma test_isLoose (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Test fun ω => (S (P ω)).isLoose (a ω) (b ω) := by
  have hsQ : Short fun ω => (S (P ω)).par.Q := hP.short (fun i => (S i).par.Q) D hQ
  unfold Framed.isLoose Framed.ShowsCode Framed.slotPort Framed.elt
  easy [hsQ, easy_fld, short_len, easy_port hw]

attribute [local irreducible] Framed.isLoose

include hw hQ in
lemma easy_reportCode (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => (S (P ω)).reportCode (a ω) (b ω) := by
  have hsQ : Short fun ω => (S (P ω)).par.Q := hP.short (fun i => (S i).par.Q) D hQ
  unfold Framed.reportCode Framed.slotPort Framed.elt
  easy [hsQ, easy_fld, test_isLoose hw hQ, easy_port hw]

include hw hQ in
set_option maxHeartbeats 1000000 in
lemma test_valid (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) :
    Test fun ω => (S (P ω)).Valid (a ω) := by sorry

end AfterPort

end Circuits

theorem fits (D : ℕ) : ∃ K, ∀ (F : Framed) (V : ℕ),
    F.w ≤ F.h ^ D → F.par.Q ≤ F.h ^ D → 3 * F.par.Q ≤ V → F.h ^ 3 ≤ V →
    F.system.Fits F.h F.n K V := by sorry

theorem narrow (hS : SurfaceClaim) (hP : PiecesClaim) : NarrowClaim := by sorry

end GaussianFoundations.Seed.Narrow
