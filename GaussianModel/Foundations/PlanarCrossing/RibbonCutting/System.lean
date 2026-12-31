import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Framed

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

namespace Framed

variable (F : Framed)

lemma surface_props (hS : SurfaceClaim) (x : ℕ → ℕ) :
    F.P.value F.h F.w x = ∑ᶠ G ∈ F.graphs x, weight (F.graphCounter G) ∧
      ∀ G ∈ F.graphs x,
        (∃ G' : Finset ℕ, G'.val = G ∧ OnSurface F.ports G' (inputLegs F.h x) (2 ^ F.h * F.h)) ∧
        (∀ G' ≤ G, Paired (G'.map F.ports) → G' = 0) ∧
        ∀ V, F.P.Size F.h F.w V → 0 ≤ F.graphCounter G → G.card ≤ 2 ^ F.h * V := by
  have h1 : 1 ≤ F.h := by have := F.k_le; omega
  obtain ⟨hval, hsurf⟩ := hS F.P F.h F.w (2 ^ F.h) x h1 F.fits.good F.fits.tight
  let enc : F.P.Placed F.h F.w → ℕ := fun t => 2 ^ F.h * (F.tile.symm t.2 : ℕ) + t.1
  have hpow : 0 < 2 ^ F.h := by positivity
  have henc_div : ∀ t, enc t / 2 ^ F.h = F.tile.symm t.2 := fun t => by
    dsimp only [enc]
    rw [Nat.mul_add_div hpow, Nat.div_eq_of_lt t.1.2, add_zero]
  have henc_mod : ∀ t, enc t % 2 ^ F.h = t.1 := fun t => by
    dsimp only [enc]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.1.2]
  have henc_lt : ∀ t, enc t / 2 ^ F.h < F.size := fun t => by
    rw [henc_div]
    exact (F.tile.symm t.2).2
  have henc_inj : Function.Injective enc := fun t₁ t₂ h => by
    have h1' : (t₁.1 : ℕ) = t₂.1 := by rw [← henc_mod t₁, ← henc_mod t₂, h]
    have h2' : (F.tile.symm t₁.2 : ℕ) = F.tile.symm t₂.2 := by rw [← henc_div t₁, ← henc_div t₂, h]
    exact Prod.ext (Fin.ext h1') (F.tile.symm.injective (Fin.ext h2'))
  have henc_ports : ∀ t, F.ports (enc t) = CountedTileSet.Placed.ports t := fun t => by
    unfold ports CountedTileSet.Placed.ports raw
    rw [henc_mod, henc_div, dif_pos (F.tile.symm t.2).2]
    simp
  have henc_count : ∀ t, F.count (enc t / 2 ^ F.h) = F.P.count t.2.1 := fun t => by
    unfold count
    rw [henc_div, dif_pos (F.tile.symm t.2).2]
    simp
  have hmap_ports : ∀ R : Multiset (F.P.Placed F.h F.w),
      (R.map enc).map F.ports = R.map CountedTileSet.Placed.ports := fun R => by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun t _ => henc_ports t
  have hmap_counter : ∀ R : Multiset (F.P.Placed F.h F.w),
      F.graphCounter (R.map enc) = F.P.frameTotalCount R := fun R => by
    unfold graphCounter CountedTileSet.frameTotalCount
    rw [Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun t _ => henc_count t
  have hpull : ∀ H : Multiset ℕ, (∀ v ∈ H, v / 2 ^ F.h < F.size) →
      ∃ R : Multiset (F.P.Placed F.h F.w), R.map enc = H := by
    intro H hH
    let dec : {v // v ∈ H} → F.P.Placed F.h F.w := fun v =>
      (⟨v.1 % 2 ^ F.h, Nat.mod_lt _ hpow⟩, F.tile ⟨v.1 / 2 ^ F.h, hH v.1 v.2⟩)
    refine ⟨H.attach.map dec, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val H]
    refine Multiset.map_congr rfl fun v _ => ?_
    dsimp only [Function.comp_def, enc, dec]
    simp [Nat.div_add_mod]
  have hmap_le : ∀ {R₁ R₂ : Multiset (F.P.Placed F.h F.w)}, R₁.map enc ≤ R₂.map enc → R₁ ≤ R₂ := by
    intro R₁ R₂ hle
    rw [Multiset.le_iff_count] at hle ⊢
    intro t
    have h1 := Multiset.count_map_eq_count' enc R₁ henc_inj t
    have h2 := Multiset.count_map_eq_count' enc R₂ henc_inj t
    simpa [h1, h2] using hle (enc t)
  have hmap_inj : Function.Injective (Multiset.map enc) := fun R₁ R₂ h =>
    le_antisymm (hmap_le h.le) (hmap_le h.symm.le)
  have hbij : Set.BijOn (Multiset.map enc) (F.P.surfaces F.h F.w x) (F.graphs x) := by
    refine ⟨?_, hmap_inj.injOn, ?_⟩
    · intro R hR
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases Multiset.mem_map.1 hv with ⟨t, _, rfl⟩
        exact henc_lt t
      · rw [hmap_ports]
        exact hR
    · intro G hG
      obtain ⟨R, rfl⟩ := hpull G hG.1
      refine ⟨R, ?_, rfl⟩
      have hP := hG.2
      rw [hmap_ports] at hP
      exact hP
  refine ⟨?_, ?_⟩
  · rw [hval]
    exact finsum_mem_eq_of_bijOn (Multiset.map enc) hbij fun R _ => by rw [hmap_counter]
  · intro G hG
    obtain ⟨R, hR, rfl⟩ := hbij.surjOn hG
    obtain ⟨hnd, hhan, hclosed, hsize⟩ := hsurf R hR
    have hclosed' : ∀ G' ≤ R.map enc, Paired (G'.map F.ports) → G' = 0 := by
      intro G' hle hP
      obtain ⟨R', rfl⟩ := hpull G' fun v hv => hG.1 v (Multiset.mem_of_le hle hv)
      rw [hmap_ports] at hP
      rw [hclosed R' (hmap_le hle) hP, Multiset.map_zero]
    have hG_nodup : (R.map enc).Nodup := by
      refine Multiset.nodup_iff_ne_cons_cons.2 ?_
      rintro v G₀ hEq
      have hnd' : (allPorts ((R.map enc).map F.ports)).Nodup := by
        rwa [hmap_ports]
      rcases he : F.ports v with _ | ⟨d, rest⟩
      · have hle : ({v} : Multiset ℕ) ≤ R.map enc := by
          rw [hEq]
          exact Multiset.singleton_le.2 (Multiset.mem_cons_self _ _)
        simpa using hclosed' {v} hle (by simp [Paired, allPorts, he])
      · rw [hEq, Multiset.map_cons, Multiset.map_cons, allPorts_cons, allPorts_cons, he,
          Multiset.nodup_add] at hnd'
        exact Multiset.disjoint_left.1 hnd'.2.2 (Multiset.mem_coe.2 List.mem_cons_self) (by simp)
    refine ⟨⟨⟨R.map enc, hG_nodup⟩, rfl, ?_⟩, hclosed', ?_⟩
    · refine ⟨?_, ?_, ?_, hG.2, ?_⟩
      · intro v _
        simpa [ports, globalPorts] using F.length_raw_le_three (v / 2 ^ F.h)
      · intro v _ l hmem
        simp only [ports, globalPorts, List.mem_map] at hmem
        rcases hmem with ⟨d, _, hd⟩
        rcases d with ⟨⟨k, y⟩ | e, s⟩
        · dsimp only at hd
          split_ifs at hd <;> simp at hd
        · simp at hd
      · rw [hmap_ports]
        exact hnd
      · rw [hmap_ports]
        exact hhan
    · intro V hV hpos
      rw [hmap_counter] at hpos
      simpa using hsize V hV hpos

lemma net_props {Y : Multiset ℕ} (hY : ∀ y ∈ Y, F.idx y < F.size) :
    (∀ ls, ((Multiset.ofList (outerVertex ls)).map (recode F.code) + allPorts (F.net Y)).map mate =
        (Multiset.ofList (outerVertex ls)).map (recode F.code) + allPorts (F.net Y) ↔
      Paired (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports))) ∧
    (∀ ls, Paired (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports)) →
      Paired (outerVertex ls ::ₘ (Y.map F.par.vert).map F.ports)) ∧
    ((allPorts ((Y.map F.par.vert).map F.ports)).Nodup → (allPorts (F.net Y)).Nodup) := by
  have hpair_inj : ∀ {a b c d : ℕ}, Nat.pair a b = Nat.pair c d → a = c ∧ b = d := by
    intro a b c d h
    have h' := congrArg Nat.unpair h
    simpa [Nat.unpair_pair] using h'
  have hquad_inj : ∀ {a b c d a' b' c' d' : ℕ},
      quad a b c d = quad a' b' c' d' → a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
    intro a b c d a' b' c' d' h
    obtain ⟨h1, h2⟩ := hpair_inj h
    obtain ⟨ha, hb⟩ := hpair_inj h1
    obtain ⟨hc, hd⟩ := hpair_inj h2
    exact ⟨ha, hb, hc, hd⟩
  have hedge_inj : ∀ {e₁ e₂ : F.P.Edge},
      (.inr e₁ : (ℕ × ℕ) ⊕ F.P.Edge) ∈ F.words →
      (.inr e₂ : (ℕ × ℕ) ⊕ F.P.Edge) ∈ F.words →
      F.edge e₁ = F.edge e₂ → e₁ = e₂ := by
    intro e₁ e₂ h₁ h₂ heq
    letI : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
    have hlt₁ : F.edge e₁ < F.words.length := List.idxOf_lt_length_of_mem h₁
    have hlt₂ : F.edge e₂ < F.words.length := List.idxOf_lt_length_of_mem h₂
    have hg₁ : F.words[F.edge e₁]'hlt₁ = .inr e₁ := List.getElem_idxOf hlt₁
    have hg₂ : F.words[F.edge e₂]'hlt₂ = .inr e₂ := List.getElem_idxOf hlt₂
    have hsum : (.inr e₁ : (ℕ × ℕ) ⊕ F.P.Edge) = .inr e₂ := by
      rw [← hg₁, ← hg₂]
      congr 1
    exact Sum.inr.inj hsum
  let InWords : (ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ → Prop
    | .inl _ => True
    | .inr (.inl _, _, _) => True
    | .inr (.inr (_, e), _, _) => (.inr e : (ℕ × ℕ) ⊕ F.P.Edge) ∈ F.words
  have hcode_inj : ∀ {w₁ w₂}, InWords w₁ → InWords w₂ → F.code w₁ = F.code w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ h
    rcases w₁ with ⟨i₁, k₁, y₁⟩ | ⟨⟨i₁, k₁, y₁⟩ | ⟨i₁, e₁⟩, a₁, b₁⟩ <;>
    rcases w₂ with ⟨i₂, k₂, y₂⟩ | ⟨⟨i₂, k₂, y₂⟩ | ⟨i₂, e₂⟩, a₂, b₂⟩ <;>
    simp only [code] at h <;>
    obtain ⟨h1, h2, h3, h4⟩ := hquad_inj h
    · simp [h2, h3, h4]
    · omega
    · omega
    · omega
    · have hab : Nat.pair a₁ b₁ = Nat.pair a₂ b₂ := by omega
      obtain ⟨ha, hb⟩ := hpair_inj hab
      simp [h2, h3, h4, ha, hb]
    · omega
    · omega
    · omega
    · have hab : Nat.pair a₁ b₁ = Nat.pair a₂ b₂ := by omega
      obtain ⟨ha, hb⟩ := hpair_inj hab
      have he : e₁ = e₂ := hedge_inj hw₁ hw₂ h3
      simp [h2, he, ha, hb]
  have hrecode_inj : ∀ {d₁ d₂ : Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ)},
      InWords d₁.1 → InWords d₂.1 → recode F.code d₁ = recode F.code d₂ → d₁ = d₂ := by
    intro d₁ d₂ h₁ h₂ h
    rcases d₁ with ⟨w₁, s₁⟩
    rcases d₂ with ⟨w₂, s₂⟩
    simp only [recode, Prod.mk.injEq] at h
    exact Prod.ext (hcode_inj h₁ h₂ h.1) h.2
  have hmem_inWords : ∀ d ∈ allPorts (Y.map (F.par.labelledPorts F.ports)), InWords d.1 := by
    intro d hd
    rw [mem_allPorts] at hd
    rcases hd with ⟨v, hv, hdv⟩
    rcases Multiset.mem_map.1 hv with ⟨y, hy, rfl⟩
    rcases List.mem_iff_getElem.1 hdv with ⟨j, hj, rfl⟩
    have hj' : j < (F.ports (F.par.vert y)).length := by
      simpa [Par.labelledPorts] using hj
    simp only [Par.labelledPorts, List.getElem_mapIdx]
    have hd0 : (F.ports (F.par.vert y))[j]'hj' ∈ F.ports (F.par.vert y) := List.getElem_mem hj'
    generalize (F.ports (F.par.vert y))[j]'hj' = d₀ at hd0
    rcases d₀ with ⟨w₀, s₀⟩
    cases w₀ with
    | inl l => trivial
    | inr e₀ =>
      cases e₀ with
      | inl l => trivial
      | inr ie =>
        rcases ie with ⟨i, e⟩
        dsimp only [InWords, Sum.map_inr]
        simp only [ports, globalPorts, List.mem_map] at hd0
        rcases hd0 with ⟨d₁, hd₁, hEq⟩
        rcases d₁ with ⟨⟨k, y'⟩ | e', s₁⟩
        · dsimp only at hEq
          split_ifs at hEq <;> simp at hEq
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at hEq
          have he : e' = e := hEq.1.2
          subst he
          simp only [words, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨F.idx y, hY y hy, (Sum.inr e', s₁), hd₁, rfl⟩
  have hmultiset_map_inj : ∀ {s t : Multiset (Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ))},
      (∀ d ∈ s, InWords d.1) → (∀ d ∈ t, InWords d.1) →
      s.map (recode F.code) = t.map (recode F.code) → s = t := by
    intro s t hs ht hmap
    let s' : Multiset {d : Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ) // InWords d.1} :=
      s.attach.map fun d => ⟨d.1, hs d.1 d.2⟩
    let t' : Multiset {d : Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ) // InWords d.1} :=
      t.attach.map fun d => ⟨d.1, ht d.1 d.2⟩
    have hinj : Function.Injective
        (fun d : {d : Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ) // InWords d.1} => recode F.code d.1) := by
      intro d₁ d₂ h
      exact Subtype.ext (hrecode_inj d₁.2 d₂.2 h)
    have hst' : s'.map (fun d => recode F.code d.1) = t'.map (fun d => recode F.code d.1) := by
      dsimp only [s', t']
      rw [Multiset.map_map, Multiset.map_map]
      change s.attach.map (recode F.code ∘ Subtype.val) =
        t.attach.map (recode F.code ∘ Subtype.val)
      rw [← Multiset.map_map, ← Multiset.map_map,
        Multiset.attach_map_val, Multiset.attach_map_val]
      exact hmap
    have heq' : s' = t' := Multiset.map_injective hinj hst'
    have hval := congrArg (Multiset.map Subtype.val) heq'
    dsimp only [s', t'] at hval
    rw [Multiset.map_map, Multiset.map_map] at hval
    simpa [Function.comp_def, Multiset.attach_map_val] using hval
  have hallPorts_net : allPorts (F.net Y) =
      (allPorts (Y.map (F.par.labelledPorts F.ports))).map (recode F.code) := by
    unfold net allPorts
    rw [Multiset.bind_map, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun y _ => ?_
    simp
  let unlabel : (ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ → (ℕ × ℕ × ℕ) ⊕ F.Edge := Sum.map id Prod.fst
  have hunlabel_ports : ∀ y,
      (F.par.labelledPorts F.ports y).map (recode unlabel) = F.ports (F.par.vert y) := by
    intro y
    refine List.ext_getElem (by simp [Par.labelledPorts]) fun j hj _ => ?_
    have hj' : j < (F.ports (F.par.vert y)).length := by
      simpa [Par.labelledPorts] using hj
    simp only [Par.labelledPorts, List.getElem_map, List.getElem_mapIdx, recode, unlabel]
    rcases (F.ports (F.par.vert y))[j]'hj' with ⟨w | e, s⟩ <;> rfl
  have hallPorts_unlabel :
      allPorts ((Y.map F.par.vert).map F.ports) =
      (allPorts (Y.map (F.par.labelledPorts F.ports))).map (recode unlabel) := by
    unfold allPorts
    rw [Multiset.bind_map, Multiset.bind_map, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun y _ => ?_
    rw [Multiset.map_coe, hunlabel_ports]
  refine ⟨?_, ?_, ?_⟩
  · intro ls
    let M := allPorts (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports))
    have hM_map : M.map (recode F.code) =
        (Multiset.ofList (outerVertex ls)).map (recode F.code) + allPorts (F.net Y) := by
      dsimp only [M]
      rw [allPorts_cons, Multiset.map_add, hallPorts_net]
    have hM_inWords : ∀ d ∈ M, InWords d.1 := by
      intro d hd
      dsimp only [M] at hd
      rw [allPorts_cons, Multiset.mem_add] at hd
      rcases hd with hd | hd
      · simp only [outerVertex, Multiset.mem_coe, List.mem_map] at hd
        rcases hd with ⟨l, _, rfl⟩
        trivial
      · exact hmem_inWords d hd
    have hM_mate_inWords : ∀ d ∈ M.map mate, InWords d.1 := by
      intro d hd
      rcases Multiset.mem_map.1 hd with ⟨d', hd', rfl⟩
      exact hM_inWords d' hd'
    rw [← hM_map]
    have hcomm : (M.map (recode F.code)).map mate = (M.map mate).map (recode F.code) := by
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    rw [hcomm]
    constructor
    · intro h
      exact hmultiset_map_inj hM_mate_inWords hM_inWords h
    · intro h
      exact congrArg (Multiset.map (recode F.code)) h
  · intro ls hP
    have houter :
        (outerVertex ls : List (Port ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ))).map (recode unlabel) =
        outerVertex ls := by
      simp [outerVertex, List.map_map, Function.comp_def, recode, unlabel]
    have hall : allPorts (outerVertex ls ::ₘ (Y.map F.par.vert).map F.ports) =
        (allPorts (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports))).map (recode unlabel) := by
      rw [allPorts_cons, allPorts_cons, Multiset.map_add, hallPorts_unlabel, Multiset.map_coe, houter]
    unfold Paired at hP ⊢
    rw [hall, Multiset.map_map]
    change (allPorts (outerVertex ls ::ₘ Y.map (F.par.labelledPorts F.ports))).map
        (recode unlabel ∘ mate) = _
    rw [← Multiset.map_map, hP]
  · intro hnd
    rw [hallPorts_unlabel] at hnd
    have hnd' : (allPorts (Y.map (F.par.labelledPorts F.ports))).Nodup :=
      Multiset.Nodup.of_map (recode unlabel) hnd
    rw [hallPorts_net]
    exact hnd'.map_on fun d₁ hd₁ d₂ hd₂ h =>
      hrecode_inj (hmem_inWords d₁ hd₁) (hmem_inWords d₂ hd₂) h

lemma runs_char (x : ℕ → ℕ) (R : Finset ℕ) :
    F.system.systemCounterSum F.h x R = F.graphCounter (F.graph R) ∧
      (R ∈ F.system.runs F.h x ↔
        (∀ a ∈ R, F.Valid a) ∧ 0 ≤ F.graphCounter (F.graph R) ∧
        Paired (outerVertex (inputLegs F.h x) ::ₘ
          ((R.val.map F.piece).bind Finset.val).map (F.par.labelledPorts F.ports))) := by
  have hnode : ∀ u, F.node.count F.h u = F.P.start := by
    intro u
    funext j
    simp only [Report.count, node]
    split_ifs with hj
    · omega
    · exact (F.fits.start_zero j (Nat.le_of_not_lt hj)).symm
  have hitem : ∀ a, F.item.count F.h a = ∑ y ∈ F.piece a, F.count (F.idx y) := by
    intro a
    funext j
    simp only [Report.count, item, Finset.sum_apply]
    split_ifs with hj
    · push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      omega
    · symm
      refine Finset.sum_eq_zero fun y _ => ?_
      by_contra hne
      exact hj (F.count_ne hne).2
  have hsum : F.system.systemCounterSum F.h x R = F.graphCounter (F.graph R) := by
    unfold System.systemCounterSum system graphCounter graph
    simp only [hnode, hitem, Finset.sum_const, Finset.card_range]
    congr 1
    simp only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def, idx]
    rw [Multiset.map_bind, Multiset.bind_map, Multiset.sum_bind]
  refine ⟨hsum, ?_⟩
  simp only [System.runs, Set.mem_setOf_eq, hsum]
  simp only [system, decide_eq_true_eq]
  refine and_congr_right fun hV => and_congr_right fun _ => ?_
  let Y : Multiset ℕ := (R.val.map F.piece).bind Finset.val
  have hY : ∀ y ∈ Y, F.idx y < F.size := by
    intro y hy
    simp only [Y, Multiset.mem_bind, Multiset.mem_map] at hy
    rcases hy with ⟨X, ⟨a, ha, rfl⟩, hyX⟩
    exact (hV a ha).2.2.2.1 y hyX
  rw [← (F.net_props hY).1 (inputLegs F.h x)]
  have hbind_congr : ∀ {α β : Type} (s : Multiset α) (f g : α → Multiset β),
      (∀ a ∈ s, f a = g a) → s.bind f = s.bind g := by
    intro α β s f g hfg
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.cons_bind]
      rw [hfg a (Multiset.mem_cons_self a s),
        ih fun b hb => hfg b (Multiset.mem_cons_of_mem hb)]
  have houter :
      allPorts ((Multiset.range (2 ^ F.h)).map fun i => F.node.ports (input F.h x i)) =
        (Multiset.ofList (outerVertex (inputLegs F.h x))).map (recode F.code) := by
    have hpow_dvd : 2 ^ F.h ∣ 2 ^ F.h ^ 3 :=
      Nat.pow_dvd_pow 2 (Nat.le_self_pow (by omega : 3 ≠ 0) F.h)
    have hmod : ∀ i < 2 ^ F.h, input F.h x i % 2 ^ F.h = i := by
      intro i hi
      unfold input
      rw [Nat.mod_mod_of_dvd _ hpow_dvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    calc
      allPorts ((Multiset.range (2 ^ F.h)).map fun i => F.node.ports (input F.h x i))
          = (Multiset.range (2 ^ F.h)).bind fun i => (F.node.ports (input F.h x i) : Multiset (Port ℕ)) := by
            simp [allPorts, Multiset.bind_map]
      _ = (Multiset.range (2 ^ F.h)).bind fun i =>
            ((List.range (F.h ^ 3)).map fun k => (quad 0 i k ((input F.h x i).testBit k).toNat, false)) := by
            refine hbind_congr _ _ _ fun i hi => ?_
            rw [Multiset.mem_range] at hi
            simp [Report.ports, node, hmod i hi]
      _ = (Multiset.ofList (outerVertex (inputLegs F.h x))).map (recode F.code) := by
            simp [outerVertex, inputLegs, Multiset.coe_reverse, Multiset.map_map,
              Multiset.coe_bind, Multiset.map_bind, List.map_flatMap, List.map_map,
              recode, code, Function.comp_def, Multiset.range]
  let S : ℕ → Multiset (Port ℕ) := fun a => allPorts (F.net (F.piece a).val)
  let L : ℕ → Multiset (Port ℕ) := fun a => loose (F.net (F.piece a).val)
  let M : ℕ → Multiset (Port ℕ) := fun a => (S a).filter fun d => mate d ∈ S a
  have hbind_add : ∀ {α β : Type} (s : Multiset α) (f g : α → Multiset β),
      s.bind (fun a => f a + g a) = s.bind f + s.bind g := by
    intro α β s f g
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.cons_bind, ih]
      ac_rfl
  have hnet_all : allPorts (F.net Y) = R.val.bind S := by
    simp only [allPorts, net, Y, S, Multiset.map_bind, Multiset.bind_map, Multiset.bind_assoc]
  have hitem_all : allPorts (R.val.map F.item.ports) = R.val.bind L := by
    rw [allPorts, Multiset.bind_map]
    exact hbind_congr R.val _ _ fun a ha => F.item_ports_eq (hV a ha).1
  have hsplit : R.val.bind S = R.val.bind L + R.val.bind M := by
    rw [← hbind_add]
    refine hbind_congr R.val _ _ fun a _ => ?_
    dsimp only [L, M, loose]
    rw [add_comm]
    convert (Multiset.filter_add_not (fun d => mate d ∈ S a) (S a)).symm
  have hmate_M : (R.val.bind M).map mate = R.val.bind M := by
    rw [Multiset.map_bind]
    refine hbind_congr R.val _ _ fun a ha => ?_
    have hnd : (S a).Nodup := (hV a ha).2.2.2.2
    have hndM : (M a).Nodup := hnd.filter _
    have hndM' : ((M a).map mate).Nodup := hndM.map mate_injective
    refine (Multiset.Nodup.ext hndM' hndM).2 fun d => ?_
    simp only [M, Multiset.mem_map, Multiset.mem_filter]
    constructor
    · rintro ⟨d', ⟨hd', hmd'⟩, rfl⟩
      exact ⟨hmd', by simpa using hd'⟩
    · rintro ⟨hd, hmd⟩
      exact ⟨mate d, ⟨hmd, by simpa using hd⟩, mate_mate d⟩
  rw [Paired, allPorts_add, houter, hitem_all, hnet_all, hsplit, ← add_assoc]
  conv_rhs => rw [Multiset.map_add, hmate_M]
  exact (add_left_inj (R.val.bind M)).symm

theorem system_value_eq (hS : SurfaceClaim) (hP : PiecesClaim) (x : ℕ → ℕ) :
    F.system.value F.h x = F.P.value F.h F.w x := by
  obtain ⟨hval, hsurf⟩ := F.surface_props hS x
  let S : Set (Multiset ℕ) := {G ∈ F.graphs x | 0 ≤ F.graphCounter G}
  have hQ_lt : F.par.Q < 2 ^ F.h ^ 4 := by
    have h1 : 69 * (F.k + 2) < F.h := by have := F.k_le; omega
    have h2 : F.h ≤ F.h ^ 4 := Nat.le_self_pow (by omega) F.h
    exact Nat.pow_lt_pow_right (by omega) (lt_of_lt_of_le h1 h2)
  have hhb_le : F.par.hb * 5 ≤ F.h ^ 4 := by
    have hd : F.par.d ≤ 3 * F.h := by
      have := F.k_le
      dsimp only [Par.d, par]
      omega
    have hs : 4 * (F.par.s + 1) ≤ F.h := by
      have := F.k_le
      dsimp only [Par.s, par]
      omega
    have h4 : 4 * F.par.hb ≤ 3 * F.h ^ 2 := by
      calc
        4 * F.par.hb = F.par.d * (4 * (F.par.s + 1)) := by dsimp only [Par.hb]; ring
        _ ≤ (3 * F.h) * F.h := Nat.mul_le_mul hd hs
        _ = 3 * F.h ^ 2 := by ring
    have hsq := F.sq_le.2
    omega
  have hpieces : ∀ G ∈ F.graphs x, ∃ H₀ : Finset (Finset ℕ),
      (∀ H : Multiset (Finset ℕ),
        ((∀ X ∈ H, F.par.Passes F.ports X) ∧
          (H.bind Finset.val).map F.par.vert = G ∧
          Paired (outerVertex (inputLegs F.h x) ::ₘ
            (H.bind Finset.val).map (F.par.labelledPorts F.ports))) ↔ H = H₀.val) ∧
      (∀ X ∈ H₀, X.card ≤ F.par.Q) ∧
      (allPorts (G.map F.ports)).Nodup := by
    intro G hG
    obtain ⟨⟨G', rfl, hOS⟩, _, _⟩ := hsurf G hG
    have hlt : ∀ v ∈ G', v < 2 ^ F.par.a := by
      intro v hv
      have hv1 : v / 2 ^ F.h < 2 ^ F.h :=
        (hG.1 v hv).trans_le (F.size_le.trans (Nat.pow_le_pow_right (by omega) F.n_le))
      have hv2 : v < 2 ^ F.h * 2 ^ F.h :=
        (Nat.div_lt_iff_lt_mul (by positivity)).1 hv1
      simpa [par, pow_add] using hv2
    obtain ⟨H₀, huniq, hcard, _⟩ :=
      hP (ℕ × ℕ × ℕ) F.Edge F.par F.ports G' (inputLegs F.h x) (2 ^ F.h * F.h) hOS hlt
    exact ⟨H₀, huniq, fun X hX => (hcard X hX).1, hOS.nodup⟩
  have hmaps : Set.MapsTo F.graph (F.system.runs F.h x) S := by
    intro R hR
    obtain ⟨hValid, hpos, hPaired⟩ := (F.runs_char x R).2.1 hR
    have hY : ∀ y ∈ (R.val.map F.piece).bind Finset.val, F.idx y < F.size := by
      intro y hy
      rw [Multiset.mem_bind] at hy
      rcases hy with ⟨X, hX, hyX⟩
      rcases Multiset.mem_map.1 hX with ⟨a, ha, rfl⟩
      exact (hValid a ha).2.2.2.1 y hyX
    refine ⟨⟨?_, ?_⟩, hpos⟩
    · intro v hv
      rcases Multiset.mem_map.1 hv with ⟨y, hy, rfl⟩
      exact hY y hy
    · exact (F.net_props hY).2.1 (inputLegs F.h x) hPaired
  have hinj : Set.InjOn F.graph (F.system.runs F.h x) := by
    intro R₁ hR₁ R₂ hR₂ hEq
    have hG : F.graph R₁ ∈ F.graphs x := (hmaps hR₁).1
    obtain ⟨H₀, huniq, _, _⟩ := hpieces (F.graph R₁) hG
    obtain ⟨hValid₁, _, hPaired₁⟩ := (F.runs_char x R₁).2.1 hR₁
    obtain ⟨hValid₂, _, hPaired₂⟩ := (F.runs_char x R₂).2.1 hR₂
    have hmap₁ : R₁.val.map F.piece = H₀.val := by
      refine (huniq (R₁.val.map F.piece)).1 ⟨?_, rfl, hPaired₁⟩
      intro X hX
      rcases Multiset.mem_map.1 hX with ⟨a, ha, rfl⟩
      exact (hValid₁ a ha).2.1
    have hmap₂ : R₂.val.map F.piece = H₀.val := by
      refine (huniq (R₂.val.map F.piece)).1 ⟨?_, hEq.symm, hPaired₂⟩
      intro X hX
      rcases Multiset.mem_map.1 hX with ⟨a, ha, rfl⟩
      exact (hValid₂ a ha).2.1
    have hmaps_eq : R₁.val.map F.piece = R₂.val.map F.piece := hmap₁.trans hmap₂.symm
    ext a
    constructor
    · intro ha
      have hmem : F.piece a ∈ R₂.val.map F.piece := by
        rw [← hmaps_eq]
        exact Multiset.mem_map_of_mem F.piece ha
      rcases Multiset.mem_map.1 hmem with ⟨b, hb, hba⟩
      have heq : b = a := (hValid₂ b hb).1.inj (hValid₁ a ha).1 hba
      exact heq ▸ hb
    · intro ha
      have hmem : F.piece a ∈ R₁.val.map F.piece := by
        rw [hmaps_eq]
        exact Multiset.mem_map_of_mem F.piece ha
      rcases Multiset.mem_map.1 hmem with ⟨b, hb, hba⟩
      have heq : b = a := (hValid₁ b hb).1.inj (hValid₂ a ha).1 hba
      exact heq ▸ hb
  have hsurj : Set.SurjOn F.graph (F.system.runs F.h x) S := by
    intro G ⟨hG, hpos⟩
    obtain ⟨H₀, huniq, hcard, hnodup⟩ := hpieces G hG
    obtain ⟨hPasses, hVert, hPaired⟩ := (huniq H₀.val).2 rfl
    have hcode_ex : ∀ X ∈ H₀, ∃ a, IsCode (F.h ^ 4) F.par.Q a ∧ F.piece a = X := by
      intro X hX
      refine exists_code hQ_lt (hcard X hX) fun y hy => ?_
      exact ((hPasses X hX).lt y hy).trans_le (Nat.pow_le_pow_right (by omega) hhb_le)
    let enc : Finset ℕ → ℕ := fun X => if h : X ∈ H₀ then (hcode_ex X h).choose else 0
    have henc_code : ∀ X ∈ H₀, IsCode (F.h ^ 4) F.par.Q (enc X) := fun X hX => by
      dsimp only [enc]
      rw [dif_pos hX]
      exact (hcode_ex X hX).choose_spec.1
    have henc_piece : ∀ X ∈ H₀, F.piece (enc X) = X := fun X hX => by
      dsimp only [enc]
      rw [dif_pos hX]
      exact (hcode_ex X hX).choose_spec.2
    have henc_inj : Set.InjOn enc H₀ := by
      intro X₁ hX₁ X₂ hX₂ hEq
      rw [← henc_piece X₁ hX₁, ← henc_piece X₂ hX₂, hEq]
    let R : Finset ℕ := H₀.image enc
    have hR_map : R.val.map F.piece = H₀.val := by
      dsimp only [R]
      rw [Finset.image_val_of_injOn henc_inj, Multiset.map_map]
      simpa using Multiset.map_congr rfl fun X hX => henc_piece X hX
    have hR_graph : F.graph R = G := by
      unfold graph
      rw [hR_map, hVert]
    refine ⟨R, ?_, hR_graph⟩
    rw [(F.runs_char x R).2]
    refine ⟨?_, hR_graph ▸ hpos, ?_⟩
    · intro a ha
      rcases Finset.mem_image.1 ha with ⟨X, hX, rfl⟩
      refine ⟨henc_code X hX, ?_⟩
      rw [henc_piece X hX]
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hX
      have hG_split : G = X.val.map F.par.vert + (s.bind Finset.val).map F.par.vert := by
        rw [← hVert, hs, Multiset.cons_bind, Multiset.map_add]
      have hX_idx : ∀ y ∈ X, F.idx y < F.size := by
        intro y hy
        have hvy : F.par.vert y ∈ G := by
          rw [hG_split]
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem F.par.vert hy))
        exact hG.1 (F.par.vert y) hvy
      have hX_nodup : (allPorts ((X.val.map F.par.vert).map F.ports)).Nodup := by
        have hall_le : allPorts ((X.val.map F.par.vert).map F.ports) ≤ allPorts (G.map F.ports) := by
          rw [hG_split, Multiset.map_add, allPorts_add]
          exact Multiset.le_add_right _ _
        exact Multiset.nodup_of_le hall_le hnodup
      exact ⟨hPasses X hX, hcard X hX, hX_idx, (F.net_props hX_idx).2.2 hX_nodup⟩
    · rw [hR_map]
      exact hPaired
  have hbij : Set.BijOn F.graph (F.system.runs F.h x) S := ⟨hmaps, hinj, hsurj⟩
  rw [System.value, hval]
  calc
    ∑ᶠ R ∈ F.system.runs F.h x, weight (F.system.systemCounterSum F.h x R)
        = ∑ᶠ G ∈ S, weight (F.graphCounter G) :=
          finsum_mem_eq_of_bijOn F.graph hbij fun R _ => by rw [(F.runs_char x R).1]
    _ = ∑ᶠ G ∈ F.graphs x, weight (F.graphCounter G) := by
          refine finsum_congr fun G => ?_
          by_cases hG : G ∈ F.graphs x
          · by_cases hpos : 0 ≤ F.graphCounter G
            · simp [S, hG, hpos]
            · simp [S, hG, hpos, weight]
          · simp [S, hG]

theorem system_small (hS : SurfaceClaim) (hP : PiecesClaim) {V V' : ℕ}
    (hV : F.P.Size F.h F.w (2 ^ F.k * V)) (h : 2 * (2 * V + F.h * F.par.Q + F.h ^ 3) ≤ V') (x : ℕ → ℕ) :
    F.system.Small F.h V' x := by
  intro R hR
  obtain ⟨hvalid, hpos, hpairedY⟩ := (F.runs_char x R).2.1 hR
  let H : Multiset (Finset ℕ) := R.val.map F.piece
  let Y : Multiset ℕ := H.bind Finset.val
  have hY : ∀ y ∈ Y, F.idx y < F.size := by
    intro y hy
    rcases Multiset.mem_bind.1 hy with ⟨X, hX, hyX⟩
    rcases Multiset.mem_map.1 hX with ⟨a, ha, rfl⟩
    exact (hvalid a ha).2.2.2.1 y hyX
  have hG_mem : F.graph R ∈ F.graphs x := by
    refine ⟨?_, (F.net_props hY).2.1 (inputLegs F.h x) hpairedY⟩
    intro v hv
    rcases Multiset.mem_map.1 hv with ⟨y, hy, rfl⟩
    exact hY y hy
  obtain ⟨⟨G', hG'val, hSurf⟩, hClosed, hGsize⟩ := (F.surface_props hS x).2 (F.graph R) hG_mem
  have hNetY_nodup : (allPorts (F.net Y)).Nodup := by
    apply (F.net_props hY).2.2
    have hnd := hSurf.nodup
    rw [hG'val] at hnd
    exact hnd
  have hdeg_eq : ∀ a ∈ R, F.item.deg a = (loose (F.net (F.piece a).val)).card := by
    intro a ha
    have hports := congrArg Multiset.card (F.item_ports_eq (hvalid a ha).1)
    simpa [Report.ports] using hports
  have hdeg_pos : ∀ a ∈ R, 0 < F.item.deg a := by
    intro a ha
    by_contra h0
    have hloose0 : loose (F.net (F.piece a).val) = 0 := by
      rw [← Multiset.card_eq_zero, ← hdeg_eq a ha]
      omega
    have hsound := (hvalid a ha).2
    have hnd : (allPorts (F.net (F.piece a).val)).Nodup := hsound.2.2.2
    have hmate_mem : ∀ d ∈ allPorts (F.net (F.piece a).val),
        mate d ∈ allPorts (F.net (F.piece a).val) := by
      intro d hd
      by_contra hnot
      have hmem : d ∈ loose (F.net (F.piece a).val) := by
        simp [loose, hd, hnot]
      simp [hloose0] at hmem
    have hmate_eq : (allPorts (F.net (F.piece a).val)).map mate = allPorts (F.net (F.piece a).val) := by
      refine (Multiset.Nodup.ext (hnd.map mate_injective) hnd).2 fun d => ?_
      constructor
      · intro hd
        rcases Multiset.mem_map.1 hd with ⟨d', hd', rfl⟩
        exact hmate_mem d' hd'
      · intro hd
        exact Multiset.mem_map.2 ⟨mate d, hmate_mem d hd, mate_mate d⟩
    have hpaired_piece : Paired (outerVertex ([] : List (ℕ × ℕ × ℕ)) ::ₘ
        (F.piece a).val.map (F.par.labelledPorts F.ports)) := by
      apply ((F.net_props hsound.2.2.1).1 []).1
      simpa [outerVertex] using hmate_eq
    have hpaired_vert : Paired (((F.piece a).val.map F.par.vert).map F.ports) := by
      have hp := (F.net_props hsound.2.2.1).2.1 [] hpaired_piece
      simpa [Paired, outerVertex] using hp
    have hle : (F.piece a).val.map F.par.vert ≤ F.graph R := by
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (show a ∈ R.val from ha)
      have hY_eq : Y = (F.piece a).val + (t.map F.piece).bind Finset.val := by
        simp [Y, H, ht]
      change (F.piece a).val.map F.par.vert ≤ Y.map F.par.vert
      rw [hY_eq, Multiset.map_add]
      exact Multiset.le_add_right _ _
    have hzero : (F.piece a).val.map F.par.vert = 0 := hClosed _ hle hpaired_vert
    have hval0 : (F.piece a).val = 0 := by simpa using hzero
    obtain ⟨y, hy⟩ := hsound.1.nonempty
    exact absurd hy (by simp [← Finset.mem_val, hval0])
  constructor
  · intro a₁ ha₁ a₂ ha₂ hkey
    have ha₁' : a₁ ∈ R := Finset.mem_coe.1 ha₁
    have ha₂' : a₂ ∈ R := Finset.mem_coe.1 ha₂
    by_contra hne
    have hkey_mem : ∀ a ∈ R, toPort (F.reportCode a 0) ∈ allPorts (F.net (F.piece a).val) := by
      intro a ha
      have h0 : 0 ∈ List.range (F.item.deg a) := List.mem_range.2 (hdeg_pos a ha)
      have hmem_ports : toPort (F.reportCode a 0) ∈ F.item.ports a := by
        rw [Report.ports, List.mem_map]
        exact ⟨0, h0, by simp [item, toPort]⟩
      have hmem_loose : toPort (F.reportCode a 0) ∈ loose (F.net (F.piece a).val) := by
        rw [← F.item_ports_eq (hvalid a ha).1]
        exact Multiset.mem_coe.2 hmem_ports
      simp only [loose, Multiset.mem_filter] at hmem_loose
      exact hmem_loose.1
    obtain ⟨t₁, ht₁⟩ := Multiset.exists_cons_of_mem (show a₁ ∈ R.val from ha₁')
    have ha₂'' : a₂ ∈ t₁ := by
      have hmem : a₂ ∈ a₁ ::ₘ t₁ := ht₁ ▸ (show a₂ ∈ R.val from ha₂')
      rcases Multiset.mem_cons.1 hmem with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    obtain ⟨t₂, ht₂⟩ := Multiset.exists_cons_of_mem ha₂''
    have hRval : R.val = a₁ ::ₘ a₂ ::ₘ t₂ := by rw [ht₁, ht₂]
    have hall_add : allPorts (F.net (F.piece a₁).val) + allPorts (F.net (F.piece a₂).val) ≤
        allPorts (F.net Y) := by
      have hY_eq : Y = (F.piece a₁).val + (F.piece a₂).val + (t₂.map F.piece).bind Finset.val := by
        simp [Y, H, hRval, add_assoc]
      have hnet_add : ∀ A B, F.net (A + B) = F.net A + F.net B := fun A B => by simp [net]
      rw [hY_eq, hnet_add, hnet_add, allPorts_add, allPorts_add]
      exact Multiset.le_add_right _ _
    have hnd_add : (allPorts (F.net (F.piece a₁).val) + allPorts (F.net (F.piece a₂).val)).Nodup :=
      Multiset.nodup_of_le hall_add hNetY_nodup
    have hdisj := (Multiset.nodup_add.1 hnd_add).2.2
    have hmem₁ : toPort (F.reportCode a₁ 0) ∈ allPorts (F.net (F.piece a₁).val) := hkey_mem a₁ ha₁'
    have hmem₂ : toPort (F.reportCode a₁ 0) ∈ allPorts (F.net (F.piece a₂).val) := by
      dsimp only [system] at hkey
      rw [hkey]
      exact hkey_mem a₂ ha₂'
    exact Multiset.disjoint_left.1 hdisj hmem₁ hmem₂
  · have hG'lt : ∀ v ∈ G', v < 2 ^ F.par.a := by
      intro v hv
      have hv' : v ∈ F.graph R := by rwa [← hG'val]
      have hdiv : v / 2 ^ F.h < 2 ^ F.h :=
        (hG_mem.1 v hv').trans_le (F.size_le.trans (Nat.pow_le_pow_right (by omega) F.n_le))
      have hmul : v < 2 ^ F.h * 2 ^ F.h := (Nat.div_lt_iff_lt_mul (by positivity)).1 hdiv
      simpa [par, pow_add] using hmul
    obtain ⟨H₀, hH₀_char, _, hH₀_bound⟩ :=
      hP (ℕ × ℕ × ℕ) F.Edge F.par F.ports G' (inputLegs F.h x) (2 ^ F.h * F.h) hSurf hG'lt
    have hH_eq : H = H₀.val := by
      apply (hH₀_char H).1
      refine ⟨?_, ?_, hpairedY⟩
      · intro X hX
        rcases Multiset.mem_map.1 hX with ⟨a, ha, rfl⟩
        exact (hvalid a ha).2.1
      · exact hG'val.symm
    have hloose_le : ∀ X : Finset ℕ,
        (loose (F.net X.val)).card ≤ (loose (X.val.map (F.par.labelledPorts F.ports))).card := by
      intro X
      let M := allPorts (X.val.map (F.par.labelledPorts F.ports))
      have hall : allPorts (F.net X.val) = M.map (recode F.code) := by
        dsimp only [M]
        unfold net allPorts
        rw [Multiset.bind_map, Multiset.bind_map, Multiset.map_bind]
        refine Multiset.bind_congr fun y _ => ?_
        simp
      rw [loose, hall, Multiset.filter_map, Multiset.card_map]
      refine Multiset.card_le_card ?_
      rw [Multiset.le_iff_count]
      intro d
      simp only [loose, Multiset.count_filter, Function.comp_apply]
      by_cases h1 : mate (recode F.code d) ∉ M.map (recode F.code)
      · have h2 : mate d ∉ allPorts (X.val.map (F.par.labelledPorts F.ports)) :=
          fun hmem => h1 (Multiset.mem_map.2 ⟨mate d, hmem, rfl⟩)
        simp only [h1, h2, ↓reduceIte]
        exact le_rfl
      · simp only [h1, ↓reduceIte]
        exact Nat.zero_le _
    have hsum_deg :
        ∑ a ∈ R, (F.item.deg a + 1) ≤
          2 * ∑ X ∈ H₀, (loose (X.val.map (F.par.labelledPorts F.ports))).card := by
      calc
        ∑ a ∈ R, (F.item.deg a + 1)
            ≤ ∑ a ∈ R, 2 * F.item.deg a := by
              refine Finset.sum_le_sum fun a ha => ?_
              have := hdeg_pos a ha
              omega
        _ = 2 * ∑ a ∈ R, F.item.deg a := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ a ∈ R, (loose ((F.piece a).val.map (F.par.labelledPorts F.ports))).card := by
              refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun a ha => ?_)
              rw [hdeg_eq a ha]
              exact hloose_le (F.piece a)
        _ = 2 * ∑ X ∈ H₀, (loose (X.val.map (F.par.labelledPorts F.ports))).card := by
              congr 1
              change (R.val.map fun a => (loose ((F.piece a).val.map (F.par.labelledPorts F.ports))).card).sum =
                (H₀.val.map fun X => (loose (X.val.map (F.par.labelledPorts F.ports))).card).sum
              rw [← hH_eq, Multiset.map_map]
              rfl
    have hG'card : G'.card ≤ 2 ^ F.h * (2 ^ F.k * V) := by
      simpa [Finset.card, hG'val] using hGsize (2 ^ F.k * V) hV hpos
    have hlegs_len : (inputLegs F.h x).length = 2 ^ F.h * F.h ^ 3 := by
      simp [inputLegs, List.length_flatMap]
    have hmul_le : 2 ^ F.k * ∑ a ∈ R, (F.item.deg a + 1) ≤ 2 ^ F.k * (2 ^ F.h * V') := by
      have hk1 : 1 ≤ 2 ^ F.k := Nat.one_le_two_pow
      calc
        2 ^ F.k * ∑ a ∈ R, (F.item.deg a + 1)
            ≤ 2 ^ F.k * (2 * ∑ X ∈ H₀, (loose (X.val.map (F.par.labelledPorts F.ports))).card) :=
              Nat.mul_le_mul_left _ hsum_deg
        _ = 2 * (2 ^ F.par.k * ∑ X ∈ H₀, (loose (X.val.map (F.par.labelledPorts F.ports))).card) := by
              dsimp only [par]; ring
        _ ≤ 2 * (2 * G'.card + (2 ^ F.h * F.h) * F.par.Q + 2 ^ F.par.k * (inputLegs F.h x).length) :=
              Nat.mul_le_mul_left 2 hH₀_bound
        _ ≤ 2 * (2 * (2 ^ F.h * (2 ^ F.k * V)) + 2 ^ F.k * ((2 ^ F.h * F.h) * F.par.Q) +
              2 ^ F.k * (2 ^ F.h * F.h ^ 3)) := by
              rw [hlegs_len]
              refine Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl)
              · exact Nat.mul_le_mul_left 2 hG'card
              · simpa using Nat.mul_le_mul_right ((2 ^ F.h * F.h) * F.par.Q) hk1
        _ = 2 ^ F.k * (2 ^ F.h * (2 * (2 * V + F.h * F.par.Q + F.h ^ 3))) := by ring
        _ ≤ 2 ^ F.k * (2 ^ F.h * V') :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    exact Nat.le_of_mul_le_mul_left hmul_le (by positivity)

end Framed

end GaussianFoundations.Seed.Narrow
