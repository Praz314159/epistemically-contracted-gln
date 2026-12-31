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
    Test fun ω => (S (P ω)).Valid (a ω) := by
  have hsQ : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Short fun ω => (S (P' ω)).par.Q :=
    fun hP' => hP'.short (fun i => (S i).par.Q) D hQ
  have hsk : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Short fun ω => (S (P' ω)).par.k :=
    fun hP' => hP'.short (fun i => (S i).par.k) 1 fun i => by
      have := (S i).k_le; simp [Framed.par]; omega
  have hsa : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Short fun ω => (S (P' ω)).par.a :=
    fun hP' => hP'.short (fun i => (S i).par.a) 2 fun i => by
      have := (S i).k_le; dsimp [Framed.par]; nlinarith
  have hss : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Short fun ω => (S (P' ω)).par.s :=
    fun hP' => hP'.short (fun i => (S i).par.s) 1 fun i => by
      have := (S i).k_le; simp [Par.s, Framed.par]; omega
  have hsd : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Short fun ω => (S (P' ω)).par.d :=
    fun hP' => hP'.short (fun i => (S i).par.d) 2 fun i => by
      have := (S i).k_le; dsimp [Par.d, Framed.par]; nlinarith
  have hshb : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Short fun ω => (S (P' ω)).par.hb :=
    fun hP' => hP'.short (fun i => (S i).par.hb) 3 fun i => by
      have h1 := (S i).k_le
      have h2 : (S i).par.d ≤ (S i).h ^ 2 := by dsimp [Par.d, Framed.par]; nlinarith
      have h3 : (S i).par.s + 1 ≤ (S i).h := by dsimp [Par.s, Framed.par]; omega
      calc (S i).par.hb = (S i).par.d * ((S i).par.s + 1) := rfl
        _ ≤ (S i).h ^ 2 * (S i).h := Nat.mul_le_mul h2 h3
        _ = (S i).h ^ 3 := by ring
  have hesize : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy fun ω => (S (P' ω)).size :=
    fun hP' => hP'.easy (fun i => (S i).size) 1 fun i =>
      (S i).size_le.trans (by simpa using Nat.pow_le_pow_right two_pos (S i).n_le)
  have easy_elt : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' i' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy i' →
      Easy fun ω => (S (P' ω)).elt (a' ω) (i' ω) := by
    intro Ω' _ P' a' i' hP' ha' hi'
    unfold Framed.elt
    easy [easy_fld]
  have easy_vert : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {y' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy y' →
      Easy fun ω => (S (P' ω)).par.vert (y' ω) := by
    intro Ω' _ P' y' hP' hy'
    unfold Par.vert
    easy [easy_fld, hshb]
  have easy_nb : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {y' j' t' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy y' → Easy j' → Easy t' →
      Easy fun ω => (S (P' ω)).par.nb (y' ω) (j' ω) (t' ω) := by
    intro Ω' _ P' y' j' t' hP' hy' hj' ht'
    unfold Par.nb
    easy [easy_fld, hsd, hshb]
  have easy_own : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {y' t' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy y' → Easy t' →
      Easy fun ω => (S (P' ω)).par.own (y' ω) (t' ω) := by
    intro Ω' _ P' y' t' hP' hy' ht'
    unfold Par.own
    easy [easy_nb]
  have test_isCode : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' →
      Test fun ω => IsCode ((S (P' ω)).h ^ 4) (S (P' ω)).par.Q (a' ω) := by
    intro Ω' _ P' a' hP' ha'
    unfold IsCode
    easy [hsQ, easy_fld]
  have easy_mass : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' t' A' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy t' → Easy A' →
      Easy fun ω => mass (2 ^ (S (P' ω)).par.k) (2 ^ (S (P' ω)).par.a) ((S (P' ω)).piece (a' ω))
        (S (P' ω)).par.own (S (P' ω)).par.nb (t' ω) (A' ω) := by
    intro Ω' _ P' a' t' A' hP' ha' ht' hA'
    have hsum : Easy fun ω => ∑ i ∈ range (S (P' ω)).par.Q,
        if IsCode ((S (P' ω)).h ^ 4) (S (P' ω)).par.Q (a' ω) ∧ i < fld ((S (P' ω)).h ^ 4) (a' ω) 0 then
          if (S (P' ω)).par.own ((S (P' ω)).elt (a' ω) i) (t' ω) % 2 ^ (S (P' ω)).par.a = A' ω then
            1 + 2 ^ (S (P' ω)).par.k * ∑ j ∈ range 3,
              if (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i) j (t' ω) % 2 ^ (S (P' ω)).par.a = A' ω then 0 else 1
          else 0
        else 0 := by
      easy [hsQ, hsk, hsa, test_isCode, easy_fld, easy_elt, easy_own, easy_nb]
    refine hsum.congr fun ω => ?_
    unfold mass Framed.piece Framed.elt
    exact (sum_decode (fun y =>
      if (S (P' ω)).par.own y (t' ω) % 2 ^ (S (P' ω)).par.a = A' ω then
        1 + 2 ^ (S (P' ω)).par.k * ∑ j ∈ range 3,
          if (S (P' ω)).par.nb y j (t' ω) % 2 ^ (S (P' ω)).par.a = A' ω then 0 else 1
      else 0)).symm
  have easy_pull : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' t' A' B' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy t' → Easy A' → Easy B' →
      Easy fun ω => pull (2 ^ (S (P' ω)).par.a) ((S (P' ω)).piece (a' ω))
        (S (P' ω)).par.own (S (P' ω)).par.nb (t' ω) (A' ω) (B' ω) := by
    intro Ω' _ P' a' t' A' B' hP' ha' ht' hA' hB'
    have hsum : Easy fun ω => ∑ i ∈ range (S (P' ω)).par.Q,
        if IsCode ((S (P' ω)).h ^ 4) (S (P' ω)).par.Q (a' ω) ∧ i < fld ((S (P' ω)).h ^ 4) (a' ω) 0 then
          if (S (P' ω)).par.own ((S (P' ω)).elt (a' ω) i) (t' ω) % 2 ^ (S (P' ω)).par.a = A' ω then
            ∑ j ∈ range 3,
              if (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i) j (t' ω) = B' ω ∧
                 (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i) j (t' ω + 1) % 2 ^ (S (P' ω)).par.a =
                   B' ω % 2 ^ (S (P' ω)).par.a
              then 1 else 0
          else 0
        else 0 := by
      easy [hsQ, hsa, test_isCode, easy_fld, easy_elt, easy_own, easy_nb]
    refine hsum.congr fun ω => ?_
    unfold pull Framed.piece Framed.elt
    exact (sum_decode (fun y =>
      if (S (P' ω)).par.own y (t' ω) % 2 ^ (S (P' ω)).par.a = A' ω then
        ∑ j ∈ range 3,
          if (S (P' ω)).par.nb y j (t' ω) = B' ω ∧
             (S (P' ω)).par.nb y j (t' ω + 1) % 2 ^ (S (P' ω)).par.a =
               B' ω % 2 ^ (S (P' ω)).par.a
          then 1 else 0
      else 0)).symm
  have test_choice : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' t' x' B' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy t' → Easy x' → Easy B' →
      Test fun ω => Choice (2 ^ (S (P' ω)).par.k) (2 ^ (S (P' ω)).par.a) ((S (P' ω)).piece (a' ω))
        (S (P' ω)).par.own (S (P' ω)).par.nb (t' ω) (x' ω) (B' ω) := by
    intro Ω' _ P' a' t' x' B' hP' ha' ht' hx' hB'
    unfold Choice
    easy [hsk, hsa, easy_own, easy_mass, easy_pull]
  have test_maxChoice : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' t' x' B' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy t' → Easy x' → Easy B' →
      Test fun ω => ∀ i' < (S (P' ω)).par.Q, i' < fld ((S (P' ω)).h ^ 4) (a' ω) 0 → ∀ j' < 4,
        Choice (2 ^ (S (P' ω)).par.k) (2 ^ (S (P' ω)).par.a) ((S (P' ω)).piece (a' ω))
          (S (P' ω)).par.own (S (P' ω)).par.nb (t' ω) (x' ω)
          ((S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i') j' (t' ω)) →
        (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i') j' (t' ω) ≤ B' ω := by
    intro Ω' _ P' a' t' x' B' hP' ha' ht' hx' hB'
    easy [hsQ, easy_fld, easy_elt, easy_nb, test_choice]
  have test_existsChoice : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' t' x' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy t' → Easy x' →
      Test fun ω => ∃ i₁ < (S (P' ω)).par.Q, i₁ < fld ((S (P' ω)).h ^ 4) (a' ω) 0 ∧ ∃ j₁ < 4,
        Choice (2 ^ (S (P' ω)).par.k) (2 ^ (S (P' ω)).par.a) ((S (P' ω)).piece (a' ω))
          (S (P' ω)).par.own (S (P' ω)).par.nb (t' ω) (x' ω)
          ((S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i₁) j₁ (t' ω)) ∧
        (S (P' ω)).par.own (x' ω) (t' ω + 1) % 2 ^ (S (P' ω)).par.a =
          (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i₁) j₁ (t' ω) % 2 ^ (S (P' ω)).par.a ∧
        ∀ i' < (S (P' ω)).par.Q, i' < fld ((S (P' ω)).h ^ 4) (a' ω) 0 → ∀ j' < 4,
          Choice (2 ^ (S (P' ω)).par.k) (2 ^ (S (P' ω)).par.a) ((S (P' ω)).piece (a' ω))
            (S (P' ω)).par.own (S (P' ω)).par.nb (t' ω) (x' ω)
            ((S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i') j' (t' ω)) →
          (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i') j' (t' ω) ≤
            (S (P' ω)).par.nb ((S (P' ω)).elt (a' ω) i₁) j₁ (t' ω) := by
    intro Ω' _ P' a' t' x' hP' ha' ht' hx'
    easy [hsQ, hsa, easy_fld, easy_elt, easy_own, easy_nb, test_choice, test_maxChoice]
  have test_portUniq : ∀ {Ω' : Type} [Ctx Ω'] {P' : Ω' → ℕ} {a' y' j' : Ω' → ℕ},
      IsPar (fun i => (S i).h) (fun i => (S i).n) P' → Easy a' → Easy y' → Easy j' →
      Test fun ω => ∀ i' < (S (P' ω)).par.Q, i' < fld ((S (P' ω)).h ^ 4) (a' ω) 0 →
        ∀ j₂ < (S (P' ω)).len ((S (P' ω)).elt (a' ω) i'),
          (S (P' ω)).port (y' ω) (j' ω) = (S (P' ω)).port ((S (P' ω)).elt (a' ω) i') j₂ →
          y' ω = (S (P' ω)).elt (a' ω) i' ∧ j' ω = j₂ := by
    intro Ω' _ P' a' y' j' hP' ha' hy' hj'
    easy [hsQ, easy_fld, easy_elt, short_len, easy_port hw]
  have hc := test_isCode hP ha
  have h1 : Test fun ω => 0 < fld ((S (P ω)).h ^ 4) (a ω) 0 := by easy [easy_fld]
  have h3 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      ∀ j < (S (P ω)).len ((S (P ω)).elt (a ω) i),
        ∀ i' < (S (P ω)).par.Q, i' < fld ((S (P ω)).h ^ 4) (a ω) 0 →
          ∀ j' < (S (P ω)).len ((S (P ω)).elt (a ω) i'),
            (S (P ω)).port ((S (P ω)).elt (a ω) i) j = (S (P ω)).port ((S (P ω)).elt (a ω) i') j' →
            (S (P ω)).elt (a ω) i = (S (P ω)).elt (a ω) i' ∧ j = j' := by
    easy [hsQ, easy_fld, easy_elt, short_len, test_portUniq]
  have h4 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      (S (P ω)).idx ((S (P ω)).elt (a ω) i) < (S (P ω)).size := by
    easy [hsQ, easy_fld, easy_elt, easy_idx, hesize]
  have h5 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      (S (P ω)).elt (a ω) i < 2 ^ ((S (P ω)).par.hb * 5) := by
    easy [hsQ, easy_fld, easy_elt, hshb]
  have h6 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      ∀ j < 3, (S (P ω)).kind ((S (P ω)).idx ((S (P ω)).elt (a ω) i)) j < 2 ∧
        (S (P ω)).place ((S (P ω)).idx ((S (P ω)).elt (a ω) i)) j < (S (P ω)).h ^ 3 →
        fld (S (P ω)).par.hb ((S (P ω)).elt (a ω) i) j = fld (S (P ω)).par.hb ((S (P ω)).elt (a ω) i) 3 := by
    easy [hsQ, hshb, easy_fld, easy_elt, easy_idx, easy_kind, easy_place]
  have h7 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      (S (P ω)).par.own ((S (P ω)).elt (a ω) i) 0 % 2 ^ (S (P ω)).par.a =
        (S (P ω)).par.vert ((S (P ω)).elt (a ω) i) := by
    easy [hsQ, hsa, easy_fld, easy_elt, easy_own, easy_vert]
  have h8 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      ∀ t < (S (P ω)).par.s,
        (S (P ω)).par.own ((S (P ω)).elt (a ω) i) t / 2 ^ (S (P ω)).par.a =
          mass (2 ^ (S (P ω)).par.k) (2 ^ (S (P ω)).par.a) ((S (P ω)).piece (a ω))
            (S (P ω)).par.own (S (P ω)).par.nb t
            ((S (P ω)).par.own ((S (P ω)).elt (a ω) i) t % 2 ^ (S (P ω)).par.a) ∧
        ∃ i₁ < (S (P ω)).par.Q, i₁ < fld ((S (P ω)).h ^ 4) (a ω) 0 ∧ ∃ j₁ < 4,
          Choice (2 ^ (S (P ω)).par.k) (2 ^ (S (P ω)).par.a) ((S (P ω)).piece (a ω))
            (S (P ω)).par.own (S (P ω)).par.nb t ((S (P ω)).elt (a ω) i)
            ((S (P ω)).par.nb ((S (P ω)).elt (a ω) i₁) j₁ t) ∧
          (S (P ω)).par.own ((S (P ω)).elt (a ω) i) (t + 1) % 2 ^ (S (P ω)).par.a =
            (S (P ω)).par.nb ((S (P ω)).elt (a ω) i₁) j₁ t % 2 ^ (S (P ω)).par.a ∧
          ∀ i' < (S (P ω)).par.Q, i' < fld ((S (P ω)).h ^ 4) (a ω) 0 → ∀ j' < 4,
            Choice (2 ^ (S (P ω)).par.k) (2 ^ (S (P ω)).par.a) ((S (P ω)).piece (a ω))
              (S (P ω)).par.own (S (P ω)).par.nb t ((S (P ω)).elt (a ω) i)
              ((S (P ω)).par.nb ((S (P ω)).elt (a ω) i') j' t) →
            (S (P ω)).par.nb ((S (P ω)).elt (a ω) i') j' t ≤
              (S (P ω)).par.nb ((S (P ω)).elt (a ω) i₁) j₁ t := by
    easy [hsQ, hss, hsa, easy_fld, easy_elt, easy_own, easy_mass, test_existsChoice]
  have h9 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      ∀ t ≤ (S (P ω)).par.s, ∃ i' < (S (P ω)).par.Q, i' < fld ((S (P ω)).h ^ 4) (a ω) 0 ∧
        (S (P ω)).par.vert ((S (P ω)).elt (a ω) i') =
          (S (P ω)).par.own ((S (P ω)).elt (a ω) i) t % 2 ^ (S (P ω)).par.a := by
    easy [hsQ, hss, hsa, easy_fld, easy_elt, easy_vert, easy_own]
  have h10 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      (S (P ω)).par.own ((S (P ω)).elt (a ω) i) (S (P ω)).par.s < 2 ^ (S (P ω)).par.a := by
    easy [hsQ, hss, hsa, easy_fld, easy_elt, easy_own]
  have h11 : Test fun ω => ∀ i < (S (P ω)).par.Q, i < fld ((S (P ω)).h ^ 4) (a ω) 0 →
      ∀ i' < (S (P ω)).par.Q, i' < fld ((S (P ω)).h ^ 4) (a ω) 0 →
        (S (P ω)).par.own ((S (P ω)).elt (a ω) i') (S (P ω)).par.s =
          (S (P ω)).par.own ((S (P ω)).elt (a ω) i) (S (P ω)).par.s := by
    easy [hsQ, hss, easy_fld, easy_elt, easy_own]
  refine (hc.and (h1.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and (h10.and h11)))))))))).congr fun ω => ?_
  set F := S (P ω)
  set x := a ω
  unfold Framed.Valid
  refine and_congr_right fun hcode => ?_
  have hQle : fld (F.h ^ 4) x 0 ≤ F.par.Q := by
    unfold IsCode at hcode; exact hcode.2.1
  have hmem : ∀ y, y ∈ F.piece x ↔ ∃ i < F.par.Q, i < fld (F.h ^ 4) x 0 ∧ F.elt x i = y := by
    intro y; unfold Framed.piece Framed.elt; rw [mem_decode]; simp [hcode]
  have hsum1 : ∑ _y ∈ F.piece x, 1 = fld (F.h ^ 4) x 0 := by
    unfold Framed.piece
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    change (decode (F.h ^ 4) F.par.Q x).val.card = _
    rw [hcode.val]; simp
  have hall : ∀ (Q : ℕ → Prop),
      (∀ y ∈ F.piece x, Q y) ↔ (∀ i < F.par.Q, i < fld (F.h ^ 4) x 0 → Q (F.elt x i)) := by
    intro Q; simp only [hmem]; constructor
    · intro h i hiQ hil; exact h _ ⟨i, hiQ, hil, rfl⟩
    · rintro h _ ⟨i, hiQ, hil, rfl⟩; exact h i hiQ hil
  have hex : ∀ (Q : ℕ → Prop),
      (∃ y ∈ F.piece x, Q y) ↔ (∃ i < F.par.Q, i < fld (F.h ^ 4) x 0 ∧ Q (F.elt x i)) := by
    intro Q; simp only [hmem]; constructor
    · rintro ⟨_, ⟨i, hiQ, hil, rfl⟩, hQ⟩; exact ⟨i, hiQ, hil, hQ⟩
    · rintro ⟨i, hiQ, hil, hQ⟩; exact ⟨_, ⟨i, hiQ, hil, rfl⟩, hQ⟩
  have hch : ∀ {t y B}, y ∈ F.piece x →
      Choice (2 ^ F.par.k) (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t y B →
      ∃ i < F.par.Q, i < fld (F.h ^ 4) x 0 ∧ ∃ j < 4, B = F.par.nb (F.elt x i) j t := by
    intro t y B hy hB
    unfold Choice at hB
    rcases hB with rfl | hle
    · obtain ⟨i, hiQ, hil, rfl⟩ := (hmem y).1 hy
      refine ⟨i, hiQ, hil, 3, by omega, ?_⟩
      unfold Par.own; rfl
    · have hmass_pos : 0 < mass (2 ^ F.par.k) (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t
          (F.par.own y t % 2 ^ F.par.a) := by
        unfold mass
        have hterm : 1 ≤ if F.par.own y t % 2 ^ F.par.a = F.par.own y t % 2 ^ F.par.a then
            1 + 2 ^ F.par.k * ∑ j ∈ range 3,
              if F.par.nb y j t % 2 ^ F.par.a = F.par.own y t % 2 ^ F.par.a then 0 else 1
          else 0 := by simp
        exact hterm.trans (Finset.single_le_sum
          (f := fun z => if F.par.own z t % 2 ^ F.par.a = F.par.own y t % 2 ^ F.par.a then
            1 + 2 ^ F.par.k * ∑ j ∈ range 3,
              if F.par.nb z j t % 2 ^ F.par.a = F.par.own y t % 2 ^ F.par.a then 0 else 1
          else 0)
          (fun _ _ => Nat.zero_le _) hy)
      have hpull_ne : pull (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t
          (F.par.own y t % 2 ^ F.par.a) B ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hle; omega
      unfold pull at hpull_ne
      obtain ⟨z, hz, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpull_ne
      split_ifs at hz_ne with hown
      · obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz_ne
        split_ifs at hj_ne with hnb
        · obtain ⟨i, hiQ, hil, rfl⟩ := (hmem z).1 hz
          exact ⟨i, hiQ, hil, j, by rw [mem_range] at hj; omega, hnb.1.symm⟩
        · exact absurd rfl hj_ne
      · exact absurd rfl hz_ne
  have hstep : ∀ {t i}, i < F.par.Q → i < fld (F.h ^ 4) x 0 →
      ((F.par.own (F.elt x i) t / 2 ^ F.par.a =
          mass (2 ^ F.par.k) (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t
            (F.par.own (F.elt x i) t % 2 ^ F.par.a) ∧
        ∃ i₁ < F.par.Q, i₁ < fld (F.h ^ 4) x 0 ∧ ∃ j₁ < 4,
          Choice (2 ^ F.par.k) (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t (F.elt x i)
            (F.par.nb (F.elt x i₁) j₁ t) ∧
          F.par.own (F.elt x i) (t + 1) % 2 ^ F.par.a =
            F.par.nb (F.elt x i₁) j₁ t % 2 ^ F.par.a ∧
          ∀ i' < F.par.Q, i' < fld (F.h ^ 4) x 0 → ∀ j' < 4,
            Choice (2 ^ F.par.k) (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t (F.elt x i)
              (F.par.nb (F.elt x i') j' t) →
            F.par.nb (F.elt x i') j' t ≤ F.par.nb (F.elt x i₁) j₁ t) ↔
      Step (2 ^ F.par.k) (2 ^ F.par.a) (F.piece x) F.par.own F.par.nb t (F.elt x i)) := by
    intro t i hiQ hil
    have hy : F.elt x i ∈ F.piece x := (hmem _).2 ⟨i, hiQ, hil, rfl⟩
    unfold Step
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨i₁, _, _, j₁, _, hB, hmod, hmax⟩
      refine ⟨F.par.nb (F.elt x i₁) j₁ t, hB, hmod, fun B' hB' => ?_⟩
      obtain ⟨i', hi'Q, hi'l, j', hj', rfl⟩ := hch hy hB'
      exact hmax i' hi'Q hi'l j' hj' hB'
    · rintro ⟨B, hB, hmod, hmax⟩
      obtain ⟨i₁, hi₁Q, hi₁l, j₁, hj₁, rfl⟩ := hch hy hB
      exact ⟨i₁, hi₁Q, hi₁l, j₁, hj₁, hB, hmod, fun i' _ _ j' _ hB' => hmax _ hB'⟩
  rw [Framed.sound_iff, hsum1]
  simp only [hQle, true_and, hall, hex]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => ?_
  exact forall_congr' fun i => imp_congr_right fun hiQ => imp_congr_right fun hil =>
    forall_congr' fun t => imp_congr_right fun _ => hstep hiQ hil

end AfterPort

end Circuits

private lemma reportCode_lt (F : Framed) (a r : ℕ) : F.reportCode a r < 2 ^ F.h ^ 4 := by
  unfold Framed.reportCode
  rw [← sum_filter]
  set S := (range (3 * F.par.Q)).filter fun m =>
    F.isLoose a m ∧ ((range m).filter (F.isLoose a)).card = r
  have hlt_card : ∀ {m₁ m₂}, m₁ < m₂ → F.isLoose a m₁ →
      ((range m₁).filter (F.isLoose a)).card < ((range m₂).filter (F.isLoose a)).card := fun {m₁ m₂} hlt h1 =>
    card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (range_mono hlt.le))).2
      ⟨m₁, mem_filter.2 ⟨mem_range.2 hlt, h1⟩, by simp⟩)
  have huniq : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂
    rw [mem_filter] at hm₁ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact ((hlt_card hlt hm₁.2.1).ne (hm₁.2.2.trans hm₂.2.2.symm)).elim
    · rfl
    · exact ((hlt_card hgt hm₂.2.1).ne (hm₂.2.2.trans hm₁.2.2.symm)).elim
  rcases S.eq_empty_or_nonempty with hS | ⟨m, hm⟩
  · simp [hS]
  · have hSm : S = {m} := by
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx => huniq x hx m hm, fun hx => hx ▸ hm⟩
    rw [hSm, sum_singleton]
    exact F.port_lt _ _

private lemma easy_count_part {S : ℕ → Framed}
    (f : ℤ → ℕ) (hf : ∀ z, (f z : ℤ) ≤ |z|) (hf0 : ∀ z, f z ≠ 0 → z ≠ 0)
    {Ω : Type} [Ctx Ω] {P : Ω → ℕ} {a b : Ω → ℕ}
    (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => f ((S (P ω)).count (a ω) (b ω)) := by
  refine hP.table (fun i x j => f ((S i).count x j)) 1 (fun i x j => ?_) (fun i x j h => ?_) ha hb
  · have h1 : (f ((S i).count x j) : ℤ) ≤ 2 ^ (S i).h := (hf _).trans ((S i).count_le x j)
    have h2 : f ((S i).count x j) ≤ 2 ^ (S i).h := by exact_mod_cast h1
    simpa using h2
  · have ⟨h1, h2⟩ := (S i).count_ne (hf0 _ h)
    exact ⟨h1, by simpa using h2.le⟩

private lemma easy_start_part {S : ℕ → Framed}
    (f : ℤ → ℕ) (hf : ∀ z, (f z : ℤ) ≤ |z|) (hf0 : ∀ z, f z ≠ 0 → z ≠ 0)
    {Ω : Type} [Ctx Ω] {P : Ω → ℕ} {b : Ω → ℕ}
    (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (hb : Easy b) :
    Easy fun ω => f ((S (P ω)).P.start (b ω)) := by
  have hT := hP.table (fun i x j => if x = 0 then f ((S i).P.start j) else 0) 1
    (fun i x j => by
      split_ifs
      · have h1 : (f ((S i).P.start j) : ℤ) ≤ 2 ^ (S i).h := (hf _).trans ((S i).fits.start_le j)
        have h2 : f ((S i).P.start j) ≤ 2 ^ (S i).h := by exact_mod_cast h1
        simpa using h2
      · exact Nat.zero_le _)
    (fun i x j h => by
      split_ifs at h with hx
      · refine ⟨hx ▸ Nat.two_pow_pos _, ?_⟩
        by_contra hge
        have hle : (S i).h ≤ j := by simp at hge; omega
        exact hf0 _ h ((S i).fits.start_zero j hle)
      · exact absurd rfl h)
    (.const 0) hb
  simpa using hT

private lemma easy_item_count {D : ℕ} {S : ℕ → Framed}
    (hQ : ∀ i, (S i).par.Q ≤ (S i).h ^ D)
    (f : ℤ → ℕ) (hf : ∀ z, (f z : ℤ) ≤ |z|) (hf0 : ∀ z, f z ≠ 0 → z ≠ 0)
    {Ω : Type} [Ctx Ω] {P : Ω → ℕ} {a b : Ω → ℕ}
    (hP : IsPar (fun i => (S i).h) (fun i => (S i).n) P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => ∑ y ∈ (S (P ω)).piece (a ω), f ((S (P ω)).count ((S (P ω)).idx y) (b ω)) := by
  have hsQ : Short fun ω => (S (P ω)).par.Q := hP.short (fun i => (S i).par.Q) D hQ
  have hcode : Test fun ω => IsCode ((S (P ω)).h ^ 4) (S (P ω)).par.Q (a ω) := by
    unfold IsCode
    easy [hsQ, easy_fld]
  have hsum : Easy fun ω => ∑ i ∈ range (S (P ω)).par.Q,
      if IsCode ((S (P ω)).h ^ 4) (S (P ω)).par.Q (a ω) ∧
        i < fld ((S (P ω)).h ^ 4) (a ω) 0
      then f ((S (P ω)).count ((S (P ω)).idx (fld ((S (P ω)).h ^ 4) (a ω) (i + 1))) (b ω))
      else 0 := by
    easy [hsQ, hcode, easy_count_part (S := S) f hf hf0, easy_idx, easy_fld]
  refine hsum.congr fun ω => ?_
  unfold Framed.piece
  exact (sum_decode (fun y => f ((S (P ω)).count ((S (P ω)).idx y) (b ω)))).symm

private lemma fits_of_fast {D K V : ℕ} (F : Framed)
    (hQ : F.par.Q ≤ F.h ^ D) (hV1 : 3 * F.par.Q ≤ V) (hV2 : F.h ^ 3 ≤ V) (hK : D + 5 ≤ K)
    (h0 : Fast F.h F.n K fun a _ _ => (F.system.valid a).toNat)
    (h1 : Fast F.h F.n K fun a _ _ => F.system.key a)
    (h2 : Fast F.h F.n K fun a _ _ => F.item.deg a)
    (h3 : Fast F.h F.n K fun a j _ => F.item.word a j)
    (h4 : Fast F.h F.n K fun a j _ => (F.item.side a j).toNat)
    (h5 : Fast F.h F.n K fun a j _ => F.item.plus a j)
    (h6 : Fast F.h F.n K fun a j _ => F.item.minus a j)
    (h7 : Fast F.h F.n K fun a _ _ => F.node.deg a)
    (h8 : Fast F.h F.n K fun a j _ => F.node.word a j)
    (h9 : Fast F.h F.n K fun a j _ => (F.node.side a j).toNat)
    (h10 : Fast F.h F.n K fun a j _ => F.node.plus a j)
    (h11 : Fast F.h F.n K fun a j _ => F.node.minus a j) :
    F.system.Fits F.h F.n K V := by
  have hItemCount : ∀ a, F.system.valid a → ∀ j < F.h,
      ∀ (f : ℤ → ℕ), (∀ z, (f z : ℤ) ≤ |z|) →
      ∑ y ∈ F.piece a, f (F.count (F.idx y) j) < 2 ^ F.h ^ 2 := by
    intro a ha j _ f hf
    have hcard : (F.piece a).card ≤ F.par.Q := (of_decide_eq_true ha).2.2.1
    have hterm : ∀ y ∈ F.piece a, f (F.count (F.idx y) j) ≤ 2 ^ F.h := fun y _ => by
      have hb : (f (F.count (F.idx y) j) : ℤ) ≤ 2 ^ F.h := (hf _).trans (F.count_le _ _)
      exact_mod_cast hb
    calc ∑ y ∈ F.piece a, f (F.count (F.idx y) j)
        ≤ (F.piece a).card * 2 ^ F.h := by simpa [smul_eq_mul] using sum_le_card_nsmul _ _ _ hterm
      _ ≤ F.par.Q * 2 ^ F.h := Nat.mul_le_mul_right _ hcard
      _ = 2 ^ (69 * (F.k + 2) + F.h) := by rw [pow_add]; rfl
      _ < 2 ^ F.h ^ 2 := Nat.pow_lt_pow_right one_lt_two (by have := F.k_le; have := F.sq_le; omega)
  have hNodeCount : ∀ j, ∀ (f : ℤ → ℕ), (∀ z, (f z : ℤ) ≤ |z|) → f (F.P.start j) < 2 ^ F.h ^ 2 := by
    intro j f hf
    have hb1 : (f (F.P.start j) : ℤ) ≤ 2 ^ F.h := (hf _).trans (F.fits.start_le j)
    have hb2 : f (F.P.start j) ≤ 2 ^ F.h := by exact_mod_cast hb1
    exact hb2.trans_lt (Nat.pow_lt_pow_right one_lt_two (by have := F.sq_le; omega))
  refine ⟨h0, h1,
    ⟨h2, h3, h4, h5, h6, fun a _ => ?_, fun a _ j _ => ?_, fun a ha j hj => ?_⟩,
    ⟨h7, h8, h9, h10, h11, fun _ _ => hV2, fun u _ k hk => ?_, fun _ _ j _ => ?_⟩,
    fun a ha => ?_⟩
  · dsimp only [Framed.system, Framed.item]
    calc ((range (3 * F.par.Q)).filter (F.isLoose a)).card ≤ (range (3 * F.par.Q)).card := card_filter_le _ _
      _ = 3 * F.par.Q := card_range _
      _ ≤ V := hV1
  · exact (Nat.div_le_self _ 2).trans_lt (reportCode_lt F a j)
  · exact ⟨hItemCount a ha j hj Int.toNat (fun z => by rw [le_abs]; omega),
      hItemCount a ha j hj (fun z => (-z).toNat) (fun z => by rw [le_abs]; omega)⟩
  · have hz : 0 < 2 ^ F.h := Nat.two_pow_pos _
    have hu' : u % 2 ^ F.h < 2 ^ F.h := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hk' : k < 2 ^ F.h := hk.trans_le ((Nat.le_add_right _ _).trans F.legs)
    have hb' : (u.testBit k).toNat < 2 ^ F.h := by
      have hlt : 1 < 2 ^ F.h := Nat.one_lt_two_pow (by have := F.k_le; omega)
      have hle := Bool.toNat_le (u.testBit k)
      omega
    exact (pair_lt (pair_lt hz hu') (pair_lt hk' hb')).trans_le
      (Nat.pow_le_pow_right two_pos (by have := F.sq_le; omega))
  · exact ⟨hNodeCount j Int.toNat (fun z => by rw [le_abs]; omega),
      hNodeCount j (fun z => (-z).toNat) (fun z => by rw [le_abs]; omega)⟩
  · dsimp only [Framed.system]
    refine ⟨?_, reportCode_lt F a 0⟩
    have hh2 : 2 ≤ F.h := by have := F.k_le; omega
    have hpow : 1 ≤ F.h ^ D := Nat.one_le_pow D F.h (by omega)
    have hQ1 : F.par.Q + 1 ≤ F.h ^ (D + 1) := calc
      F.par.Q + 1 ≤ F.h ^ D + F.h ^ D := add_le_add hQ hpow
      _ = 2 * F.h ^ D := (two_mul _).symm
      _ ≤ F.h * F.h ^ D := Nat.mul_le_mul_right _ hh2
      _ = F.h ^ (D + 1) := (pow_succ' _ _).symm
    have hexp : F.h ^ 4 * (F.par.Q + 1) ≤ F.h ^ K := calc
      F.h ^ 4 * (F.par.Q + 1) ≤ F.h ^ 4 * F.h ^ (D + 1) := Nat.mul_le_mul_left _ hQ1
      _ = F.h ^ (4 + (D + 1)) := (pow_add _ _ _).symm
      _ ≤ F.h ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    exact ((of_decide_eq_true ha).1.1).trans_le (Nat.pow_le_pow_right two_pos hexp)

private lemma eventually_fits_seq {D : ℕ} (S : ℕ → Framed) (V : ℕ → ℕ)
    (hw : ∀ i, (S i).w ≤ (S i).h ^ D) (hQ : ∀ i, (S i).par.Q ≤ (S i).h ^ D)
    (hV1 : ∀ i, 3 * (S i).par.Q ≤ V i) (hV2 : ∀ i, (S i).h ^ 3 ≤ V i) :
    ∀ᶠ K in atTop, ∀ i, (S i).system.Fits (S i).h (S i).n K (V i) := by
  have fast := eventually_fast (fun i => (S i).h) (fun i => (S i).n) (fun i => (S i).two_le)
  have hf0 := fast (fun i a _ _ => ((S i).system.valid a).toNat) fun Ω _ P a _ _ hP ha _ _ => by
    dsimp only [Framed.system]
    exact (Short.toNat (Test.decide (test_valid hw hQ hP ha))).easy
  have hf1 := fast (fun i a _ _ => (S i).system.key a) fun Ω _ P a _ _ hP ha _ _ => by
    dsimp only [Framed.system]
    exact easy_reportCode hw hQ hP ha (.const 0)
  have hf2 := fast (fun i a _ _ => (S i).item.deg a) fun Ω _ P a _ _ hP ha _ _ => by
    have hsQ : Short fun ω => (S (P ω)).par.Q := hP.short (fun i => (S i).par.Q) D hQ
    dsimp only [Framed.item]
    easy [hsQ, test_isLoose hw hQ]
  have hf3 := fast (fun i a j _ => (S i).item.word a j) fun Ω _ P a b _ hP ha hb _ => by
    dsimp only [Framed.item]
    easy [easy_reportCode hw hQ]
  have hf4 := fast (fun i a j _ => ((S i).item.side a j).toNat) fun Ω _ P a b _ hP ha hb _ => by
    dsimp only [Framed.item]
    easy [easy_reportCode hw hQ]
  have hf5 := fast (fun i a j _ => (S i).item.plus a j) fun Ω _ P a b _ hP ha hb _ =>
    easy_item_count hQ Int.toNat (fun z => by rw [le_abs]; omega) (fun z h => by omega) hP ha hb
  have hf6 := fast (fun i a j _ => (S i).item.minus a j) fun Ω _ P a b _ hP ha hb _ =>
    easy_item_count hQ (fun z => (-z).toNat) (fun z => by rw [le_abs]; omega) (fun z h => by omega) hP ha hb
  have hf7 := fast (fun i a _ _ => (S i).node.deg a) fun Ω _ P _ _ _ hP _ _ _ => by
    dsimp only [Framed.node]
    easy
  have hf8 := fast (fun i a j _ => (S i).node.word a j) fun Ω _ P a b _ hP ha hb _ => by
    dsimp only [Framed.node]
    easy [easy_quad]
  have hf9 := fast (fun i a j _ => ((S i).node.side a j).toNat) fun Ω _ P _ _ _ _ _ _ _ => by
    dsimp only [Framed.node]
    exact .const 0
  have hf10 := fast (fun i a j _ => (S i).node.plus a j) fun Ω _ P _ b _ hP _ hb _ =>
    easy_start_part Int.toNat (fun z => by rw [le_abs]; omega) (fun z h => by omega) hP hb
  have hf11 := fast (fun i a j _ => (S i).node.minus a j) fun Ω _ P _ b _ hP _ hb _ =>
    easy_start_part (fun z => (-z).toNat) (fun z => by rw [le_abs]; omega) (fun z h => by omega) hP hb
  filter_upwards [eventually_ge_atTop (D + 5),
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11] with
    K hK h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 i
  exact fits_of_fast (S i) (hQ i) (hV1 i) (hV2 i) hK
    (h0 i) (h1 i) (h2 i) (h3 i) (h4 i) (h5 i) (h6 i) (h7 i) (h8 i) (h9 i) (h10 i) (h11 i)

theorem fits (D : ℕ) : ∃ K, ∀ (F : Framed) (V : ℕ),
    F.w ≤ F.h ^ D → F.par.Q ≤ F.h ^ D → 3 * F.par.Q ≤ V → F.h ^ 3 ≤ V →
    F.system.Fits F.h F.n K V := by
  by_contra h
  push Not at h
  choose S V hw hQ hV1 hV2 hbad using h
  obtain ⟨K, hK⟩ := (eventually_fits_seq S V hw hQ hV1 hV2).exists
  exact hbad K (hK K)

theorem narrow (hS : SurfaceClaim) (hP : PiecesClaim) : NarrowClaim := by
  intro C
  let M : ℕ := 69 * (C + 1)
  let B : ℕ := M + 3
  obtain ⟨K, hK⟩ := fits (B + C)
  refine ⟨B, K, Filter.eventually_atTop.2 ⟨max 35 (4 * (B + C + 2)), ?_⟩⟩
  intro t ht h n w P hh hn_lo hn_hi hw hfits hsize
  have ht35 : 35 ≤ t := le_trans (le_max_left _ _) ht
  have htA : 4 * (B + C + 2) ≤ t := le_trans (le_max_right _ _) ht
  have hh2 : h = 2 ^ (4 * t) := by
    rw [hh, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have hh1 : 1 ≤ h := by
    rw [hh]
    exact Nat.one_le_pow _ _ (by decide)
  have hh16 : 16 ≤ h := by
    rw [hh]
    exact le_trans (by decide : 16 ≤ 16 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2_138 : 2 ^ 138 ≤ h := by
    rw [hh2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlin : 4 * t * (B + C + 2) ≤ h := by
    have h1 : 4 * t * (B + C + 2) ≤ t * t := by
      calc 4 * t * (B + C + 2) = 4 * (B + C + 2) * t := by ring
      _ ≤ t * t := Nat.mul_le_mul_right t htA
    have h2 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
    calc 4 * t * (B + C + 2) ≤ t * t := h1
    _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul h2 h2
    _ = 4 ^ t := by rw [← mul_pow]; norm_num
    _ ≤ 16 ^ t := Nat.pow_le_pow_left (by decide) t
    _ = h := hh.symm
  let k : ℕ := 4 * t * (C + 1)
  have htwo_le : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := hn_lo
  have hk_le : 69 * (k + 2) + 2 ≤ h := by
    have hstep : 69 * (k + 2) + 2 ≤ 4 * t * (B + C + 2) := by
      dsimp only [k, B, M]
      nlinarith
    exact hstep.trans hlin
  have hlegs : numLegs h w ≤ 2 ^ h := by
    have h1 : h ^ 3 ≤ h ^ (B + C + 1) := Nat.pow_le_pow_right hh1 (by dsimp only [B, M]; omega)
    have h2 : numLegs h w ≤ h ^ (B + C + 2) := by
      calc numLegs h w = h ^ 3 + 2 * h * w := rfl
      _ ≤ h ^ 3 + 2 * h * h ^ (B + C) := by gcongr
      _ = h ^ 3 + 2 * h ^ (B + C + 1) := by rw [pow_succ']; ring
      _ ≤ h ^ (B + C + 1) + 2 * h ^ (B + C + 1) := Nat.add_le_add_right h1 _
      _ = 3 * h ^ (B + C + 1) := by ring
      _ ≤ h * h ^ (B + C + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = h ^ (B + C + 2) := by ring
    calc numLegs h w ≤ h ^ (B + C + 2) := h2
    _ = 2 ^ (4 * t * (B + C + 2)) := by rw [hh2, ← pow_mul]
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hlin
  let F : Framed := ⟨P, h, w, n, k, hfits, hn_hi, htwo_le, hk_le, hlegs⟩
  have hQ : F.par.Q ≤ h ^ (M + 1) := by
    calc F.par.Q = 2 ^ (69 * (k + 2)) := rfl
    _ = 2 ^ (4 * t * M + 138) := by congr 1; dsimp only [k, M]; ring
    _ = 2 ^ (4 * t * M) * 2 ^ 138 := pow_add _ _ _
    _ = h ^ M * 2 ^ 138 := by rw [hh2, ← pow_mul]
    _ ≤ h ^ M * h := Nat.mul_le_mul_left _ h2_138
    _ = h ^ (M + 1) := by rw [pow_succ]
  have hF_fits : F.system.Fits h n K (h ^ B) := by
    refine hK F (h ^ B) hw (hQ.trans (Nat.pow_le_pow_right hh1 (by dsimp only [B, M]; omega))) ?_ ?_
    · calc 3 * F.par.Q ≤ h * h ^ (M + 1) := Nat.mul_le_mul (by omega) hQ
      _ = h ^ (M + 2) := by ring
      _ ≤ h ^ B := Nat.pow_le_pow_right hh1 (by dsimp only [B]; omega)
    · exact Nat.pow_le_pow_right hh1 (by dsimp only [B, M]; omega)
  have hSizeV : F.P.Size F.h F.w (2 ^ F.k * h ^ (M + 2)) := by
    have hpow : 2 ^ F.k * h ^ (M + 2) = h ^ (B + C) := by
      calc 2 ^ F.k * h ^ (M + 2) = (2 ^ (4 * t)) ^ (C + 1) * h ^ (M + 2) := by
            rw [← pow_mul]
      _ = h ^ (C + 1) * h ^ (M + 2) := by rw [← hh2]
      _ = h ^ (B + C) := by rw [← pow_add]; congr 1; dsimp only [B]; omega
    rwa [hpow]
  have hSmallBound : 2 * (2 * h ^ (M + 2) + F.h * F.par.Q + F.h ^ 3) ≤ h ^ B := by
    have h1 : F.h * F.par.Q ≤ h ^ (M + 2) := by
      calc h * F.par.Q ≤ h * h ^ (M + 1) := Nat.mul_le_mul_left _ hQ
      _ = h ^ (M + 2) := by ring
    have h2 : F.h ^ 3 ≤ h ^ (M + 2) := Nat.pow_le_pow_right hh1 (by dsimp only [M]; omega)
    calc 2 * (2 * h ^ (M + 2) + F.h * F.par.Q + F.h ^ 3)
        ≤ 2 * (2 * h ^ (M + 2) + h ^ (M + 2) + h ^ (M + 2)) := by omega
    _ = 8 * h ^ (M + 2) := by ring
    _ ≤ h * h ^ (M + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = h ^ B := by rw [← pow_succ']
  exact ⟨F.system, hF_fits, fun x => ⟨F.system_small hS hP hSizeV hSmallBound x, F.system_value_eq hS hP x⟩⟩

end GaussianFoundations.Seed.Narrow
