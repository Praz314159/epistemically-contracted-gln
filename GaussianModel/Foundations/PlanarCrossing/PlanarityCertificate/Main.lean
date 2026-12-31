import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Tour
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E E' : Type} {b B : ℕ} {G : Net (ℕ ⊕ E)} {μ μ' : Port (ℕ ⊕ E) → Mark} {v : List (Port (ℕ ⊕ E))} {ls : List ℕ}

def Step (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (d d' : Port (ℕ ⊕ E)) : Prop :=
  (d' ≠ leg 0 → (μ d').time = (μ d).time + 1) ∧
  (((μ d').height : ℤ) = (μ d).height + rise μ d) ∧
  ((μ d').seen = if Edged d then (μ d).seen else ((μ d).seen + 1) % b)

def Mark.Small (b B : ℕ) (m : Mark) : Prop := m.depth < B ∧ m.time < B ∧ m.height < B ∧ m.seen < b

def Passes (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop :=
  TreeAt μ v ∧
  (∀ p ∈ corners v, Step b μ (cross μ p.1) p.2) ∧
  (∀ l s, (.inl l, s) ∈ v →
    s = true ∧ l < b ∧ (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0)) ∧
  (∀ d ∈ v, Chord μ d → (μ d).time < (μ (mate d)).time → (μ (mate d)).height = (μ d).height + 1) ∧
  (∀ d ∈ v, (μ d).Small b B ∧ (Edged d → (μ (mate d)).Small b B))

lemma step_of_passes (hS : Simple b G) (hP : ∀ v ∈ G, Passes b B μ v) {d} (hd : d ∈ allPorts G) :
    Step b μ d (after G μ d) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (cross_mem hS (μ := μ) hd)
  simpa [after] using (forall_corners hS hv).1 (hP v hv).2.1 _ hc

lemma leg_of_passes (hS : Simple b G) (hP : ∀ v ∈ G, Passes b B μ v) {l} (hl : l < b) :
    (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (hS.2.2.2.2 ⟨rfl, hl⟩)
  exact ((hP v hv).2.2.1 _ _ hc).2.2

lemma isTour_of_passes (hS : Simple b G) (hP : ∀ v ∈ G, Passes b B μ v) : IsTour b G μ :=
  ⟨(leg_of_passes hS hP hS.1).2.2 rfl, fun _ hd => (step_of_passes hS hP hd).1⟩

theorem nested_of_passes (hS : Simple b G) (hP : ∀ v ∈ G, Passes b B μ v) : Nested b G μ := by
  have hτ : IsTour b G μ := isTour_of_passes hS hP
  have hchord : ∀ {d}, d ∈ allPorts G → Chord μ d → (μ d).time < (μ (mate d)).time →
      (μ (mate d)).height = (μ d).height + 1 := fun {d} hd hc hlt => by
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
    exact (hP v hv).2.2.2.1 d hdv hc hlt
  have hheight : ∀ d ∈ allPorts G, (opened G μ (μ d).time).card = (μ d).height :=
    tour_walk hS hτ (by simp [opened, hτ.1, (leg_of_passes hS hP hS.1).2.1]) fun c hc _ ih => by
      have hsum := sum_opened_after hS hτ (fun _ => (1 : ℤ)) hc
      have hst := (step_of_passes hS hP hc).2.1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_id] at hsum
      omega
  let g (k : ℕ) (e : ℕ ⊕ E) : ℤ :=
    if min (μ (e, false)).height (μ (e, true)).height = k then 1 else 0
  have hg_open : ∀ {k c}, c ∈ allPorts G → Chord μ c → (μ c).time < (μ (mate c)).time →
      g k c.1 = if (μ c).height = k then 1 else 0 := fun {k c} hc hch hlt => by
    have hh := hchord hc hch hlt
    obtain ⟨e, _ | _⟩ := c <;> simp [g, mate] at hh ⊢ <;> omega
  have hsum_g : ∀ k, ∀ d ∈ allPorts G,
      ∑ c ∈ opened G μ (μ d).time, g k c.1 = if k < (μ d).height then 1 else 0 := fun k =>
    tour_walk hS hτ (by simp [opened, hτ.1, (leg_of_passes hS hP hS.1).2.1]) fun d hd _ ih => by
      rw [sum_opened_after hS hτ (g k) hd, ih]
      have hst := (step_of_passes hS hP hd).2.1
      by_cases hch : Chord μ d
      · by_cases hlt : (μ d).time < (μ (mate d)).time
        · rw [hg_open hd hch hlt]
          simp [rise, hch, hlt] at hst ⊢
          split_ifs <;> omega
        · have hmd : mate d ∈ allPorts G := hS.2.2.1 hd hch.1
          have hch' : Chord μ (mate d) := ⟨hch.1, by simpa using hch.2⟩
          have hlt' : (μ (mate d)).time < (μ d).time :=
            lt_of_le_of_ne (not_lt.1 hlt) fun h => mate_ne d (time_inj hS hτ hmd hd h)
          have hhm : (μ d).height = (μ (mate d)).height + 1 := by
            simpa using hchord hmd hch' (by simpa using hlt')
          rw [← mate_fst d, hg_open hmd hch' (by simpa using hlt')]
          simp [rise, hch, hlt] at hst ⊢
          split_ifs <;> omega
      · simp [rise, hch] at hst ⊢
        split_ifs <;> omega
  have hopen_lt : ∀ {d c}, d ∈ allPorts G → c ∈ opened G μ (μ d).time →
      (μ c).height < (μ d).height := fun {d c} hd hc => by
    obtain ⟨hcG, hch, hlt1, hle2⟩ := mem_opened.1 hc
    have hle := Finset.single_le_sum (f := fun x => g (μ c).height x.1)
      (fun x _ => by simp only [g]; split_ifs <;> omega) hc
    rw [hg_open hcG hch (hlt1.trans_le hle2), if_pos rfl, hsum_g _ d hd] at hle
    split_ifs at hle <;> omega
  have hseen : ∀ d ∈ allPorts G, (passed b μ (μ d).time).card % b = (μ d).seen :=
    tour_walk hS hτ (by simp [passed, hτ.1, (leg_of_passes hS hP hS.1).1]) fun d hd _ ih => by
      obtain ⟨hp1, hp2, hp3, _⟩ := passed_and_colour hS hτ
      rw [hp1 (fun s => s.card % b) (by simp) d hd, (step_of_passes hS hP hd).2.2]
      by_cases he : Edged d
      · rw [if_pos he, hp2 d hd he, ih]
      · obtain ⟨l, hl, rfl⟩ := eq_leg hS hd he
        rw [if_neg he, hp3 l hl, Finset.card_insert_of_notMem (by simp), ← ih, Nat.mod_add_mod]
  have hpass_card : ∀ {l}, l < b → (passed b μ (μ (leg l)).time).card = l := fun {l} hl => by
    have hsub : passed b μ (μ (leg l)).time ⊂ range b :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨l, by simp [hl], by simp⟩
    have hlt : (passed b μ (μ (leg l)).time).card < b := by simpa using Finset.card_lt_card hsub
    rw [← Nat.mod_eq_of_lt hlt, hseen _ (hS.2.2.2.2 ⟨rfl, hl⟩), (leg_of_passes hS hP hl).1]
  refine ⟨fun d hd hch hlt => (Finset.eq_of_subset_of_card_le ?_ ?_).symm,
    fun l hl => Finset.card_eq_zero.1 ((hheight _ (hS.2.2.2.2 ⟨rfl, hl⟩)).trans
      (leg_of_passes hS hP hl).2.1),
    fun l hl => Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by simp [hpass_card hl])⟩
  · intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact mem_opened.2 ⟨hd, hch, hlt, le_rfl⟩
    · obtain ⟨hcG, hchc, hltc, hlec⟩ := mem_opened.1 hc
      refine mem_opened.2 ⟨hcG, hchc, hltc.trans hlt, ?_⟩
      by_contra hlt2
      have hmc : mate c ∈ allPorts G := hS.2.2.1 hcG hchc.1
      have hne : (μ d).time ≠ (μ (mate c)).time := fun h => by
        have := congrArg (fun x => (μ (mate x)).time) (time_inj hS hτ hd hmc h)
        simp at this; omega
      have h1 := hopen_lt hd hc
      have h2 := hopen_lt hmc (mem_opened.2 ⟨hd, hch, lt_of_le_of_ne hlec hne, (not_le.1 hlt2).le⟩)
      have h3 := hchord hcG hchc (hltc.trans_le hlec)
      omega
  · rw [Finset.card_insert_of_notMem (by simp), hheight d hd,
      hheight (mate d) (hS.2.2.1 hd hch.1), hchord hd hch hlt]
  · obtain ⟨hj, hlt⟩ := mem_passed.1 hj
    have hsub : passed b μ (μ (leg j)).time ⊂ passed b μ (μ (leg l)).time :=
      (Finset.ssubset_iff_of_subset fun i hi => by
        simp only [mem_passed] at hi ⊢; exact ⟨hi.1, hi.2.trans hlt⟩).2
        ⟨j, by simp [hj, hlt], by simp⟩
    exact Finset.mem_range.2 (by simpa [hpass_card hj, hpass_card hl] using Finset.card_lt_card hsub)

theorem unique_passes (hS : Simple b G) (hP : ∀ v ∈ G, Passes b B μ v)
    (hP' : ∀ v ∈ G, Passes b B μ' v) : ∀ d ∈ allPorts G, μ' d = μ d := by
  have hdepth_le : ∀ {ν ν' : Port (ℕ ⊕ E) → Mark},
      (∀ v ∈ G, TreeAt ν v) → (∀ v ∈ G, TreeAt ν' v) →
      ∀ d ∈ allPorts G, (ν' d).depth ≤ (ν d).depth := by
    intro ν ν' hT hT'
    refine tree_descend hS hT ?_ ?_ ?_
    · obtain ⟨v, hv, h0⟩ := mem_allPorts.1 (hS.2.2.2.2 ⟨rfl, hS.1⟩)
      rw [(hT v hv).2.1 h0, (hT' v hv).2.1 h0]
    · intro v hv d hd d' hd' h
      rwa [← (hT v hv).1 d hd d' hd', ← (hT' v hv).1 d hd d' hd']
    · intro d hd hu h
      obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
      have hdown := of_up hT hd hu
      have hle := (hT' v hv).2.2.1 d hdv hdown.1
      omega
  have hdepth : ∀ d ∈ allPorts G, (μ' d).depth = (μ d).depth := fun d hd =>
    le_antisymm (hdepth_le (fun v hv => (hP v hv).1) (fun v hv => (hP' v hv).1) d hd)
      (hdepth_le (fun v hv => (hP' v hv).1) (fun v hv => (hP v hv).1) d hd)
  have hdown : ∀ d ∈ allPorts G, Down μ' d ↔ Down μ d := fun d hd =>
    and_congr_right fun he => by rw [hdepth d hd, hdepth (mate d) (hS.2.2.1 hd he)]
  have hup : ∀ d ∈ allPorts G, (μ' d).up = (μ d).up := fun d hd => by
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hdv
    rw [Bool.eq_iff_iff, (hP' v hv).1.2.2.2.1 i hi, (hP v hv).1.2.2.2.1 i hi]
    exact and_congr (hdown _ hd)
      (forall₂_congr fun j hj => not_congr (hdown _ (mem_ports hv (List.getElem_mem _))))
  have hbranch : ∀ d ∈ allPorts G, Branch μ' d ↔ Branch μ d := fun d hd =>
    and_congr_right fun he => by rw [hup d hd, hup (mate d) (hS.2.2.1 hd he)]
  have hafter : ∀ d ∈ allPorts G, after G μ' d = after G μ d := fun d hd => by
    simp only [after, cross, hbranch d hd]
  have hτ := isTour_of_passes hS hP
  have hτ' := isTour_of_passes hS hP'
  have htime : ∀ d ∈ allPorts G, (μ' d).time = (μ d).time :=
    tour_walk hS hτ (by rw [hτ'.1, hτ.1]) fun d hd hn ih => by
      rw [hτ.2 d hd hn, ← hafter d hd, hτ'.2 d hd (by rwa [hafter d hd]), ih]
  have hrise : ∀ d ∈ allPorts G, rise μ' d = rise μ d := fun d hd => by
    unfold rise
    have hchord : Chord μ' d ↔ Chord μ d := and_congr_right fun _ => not_congr (hbranch d hd)
    by_cases hc : Chord μ d
    · simp [hchord.2 hc, hc, htime d hd, htime (mate d) (hS.2.2.1 hd hc.1)]
    · simp [mt hchord.1 hc, hc]
  have hhs : ∀ d ∈ allPorts G, (μ' d).height = (μ d).height ∧ (μ' d).seen = (μ d).seen :=
    tour_walk hS hτ
      ⟨by rw [(leg_of_passes hS hP' hS.1).2.1, (leg_of_passes hS hP hS.1).2.1],
       by rw [(leg_of_passes hS hP' hS.1).1, (leg_of_passes hS hP hS.1).1]⟩
      fun d hd _ ⟨ihh, ihs⟩ => by
        have hs := step_of_passes hS hP hd
        have hs' := step_of_passes hS hP' hd
        rw [hafter d hd] at hs'
        have hht := hs.2.1
        have hht' := hs'.2.1
        rw [hrise d hd] at hht'
        exact ⟨by omega, by rw [hs'.2.2, hs.2.2, ihs]⟩
  intro d hd
  exact Mark.ext (hdepth d hd) (hup d hd) (htime d hd) (hhs d hd).1 (hhs d hd).2

lemma exists_tree_tour (hS : Simple b G) (hl : Linked G) :
    ∃ μ : Port (ℕ ⊕ E) → Mark, (∀ v ∈ G, TreeAt μ v) ∧ IsTour b G μ := by
  have h0 : leg 0 ∈ allPorts G := hS.2.2.2.2 ⟨rfl, hS.1⟩
  let V : ℕ → List (Port (ℕ ⊕ E)) → Prop := Nat.rec
    (fun v => leg 0 ∈ v)
    (fun _ ih v => ih v ∨ ∃ c ∈ v, Edged c ∧ ih (vx G (mate c)))
  have hreach : ∀ v ∈ G, ∃ k, V k v := by
    let c (w : ℕ ⊕ E) := ∀ d ∈ allPorts G, d.1 = w → ∃ k, V k (vx G d)
    have hc0 : c (leg 0).1 := fun d hd heq => by
      obtain ⟨_ | _, _⟩ := d <;> cases heq
      obtain ⟨rfl, _⟩ := hS.2.2.2.1 hd
      exact ⟨0, (vx_spec h0).2⟩
    have hstep : ∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, c d.1 → c d'.1 := fun v hv d hd d' hd' hcd e he hee => by
      obtain ⟨k, hk⟩ := hcd d (mem_ports hv hd) rfl
      rw [vx_eq hS hv hd] at hk
      rcases eq_or_mate hee with rfl | rfl
      · exact ⟨k, by rwa [vx_eq hS hv hd']⟩
      · have hed : Edged (mate d') := by
          obtain ⟨_ | _, _⟩ := d'
          · exact absurd (hS.2.2.2.1 he).1 (by simp [(hS.2.2.2.1 (mem_ports hv hd')).1])
          · rfl
        exact ⟨k + 1, Or.inr ⟨mate d', (vx_spec he).2, hed, by rwa [mate_mate, vx_eq hS hv hd']⟩⟩
    intro v hv
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (hl.ne v hv)
    simpa [vx_eq hS hv hd] using hl.spread c hstep (leg 0) h0 d (mem_ports hv hd) hc0 d (mem_ports hv hd) rfl
  let depV (v : List (Port (ℕ ⊕ E))) : ℕ := sInf {k | V k v}
  have hdepV : ∀ v ∈ G, V (depV v) v ∧ ∀ k, V k v → depV v ≤ k := fun v hv =>
    ⟨Nat.sInf_mem (hreach v hv), fun _ hk => Nat.sInf_le hk⟩
  let down (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ depV (vx G (mate d)) < depV (vx G d)
  let up (d : Port (ℕ ⊕ E)) : Bool :=
    decide (∃ (i : ℕ) (hi : i < (vx G d).length), (vx G d)[i] = d ∧ down d ∧
      ∀ (j : ℕ) (hj : j < i), ¬ down ((vx G d)[j]'(hj.trans hi)))
  let μ₀ : Port (ℕ ⊕ E) → Mark := fun d => ⟨depV (vx G d), up d, 0, 0, 0⟩
  have hT₀ : ∀ v ∈ G, TreeAt μ₀ v := by
    intro v hv
    obtain ⟨G', hG⟩ := Multiset.exists_cons_of_mem hv
    have hv_nd : v.Nodup := Multiset.coe_nodup.1 (Multiset.nodup_add.1 (by simpa [hG] using hS.2.1)).1
    have hup : ∀ (i : ℕ) (hi : i < v.length),
        (μ₀ v[i]).up ↔ Down μ₀ v[i] ∧ ∀ (j : ℕ) (hj : j < i), ¬ Down μ₀ v[j] := fun i hi => by
      simp only [μ₀, up, down, Down, decide_eq_true_eq, vx_eq hS hv (List.getElem_mem hi)]
      exact ⟨fun ⟨i', _, heq, h⟩ => hv_nd.getElem_inj_iff.1 heq ▸ h, fun h => ⟨i, hi, rfl, h⟩⟩
    refine ⟨fun d hd d' hd' => by simp [μ₀, vx_eq hS hv hd, vx_eq hS hv hd'],
      fun h0v => Nat.eq_zero_of_le_zero (by simpa [μ₀, vx_eq hS hv h0v] using (hdepV v hv).2 0 h0v),
      fun d hd he => by
        simpa [μ₀, vx_eq hS hv hd] using
          (hdepV v hv).2 _ (Or.inr ⟨d, hd, he, (hdepV _ (vx_spec (hS.2.2.1 (mem_ports hv hd) he)).1).1⟩),
      hup, or_iff_not_imp_left.2 fun h0v => ?_⟩
    obtain ⟨hk, hmin⟩ := hdepV v hv
    cases hd : depV v with
    | zero => exact absurd (by simpa [V, hd] using hk) h0v
    | succ m =>
      rw [hd] at hk
      obtain ⟨c, hc, he, hm⟩ := hk.resolve_left fun hm => absurd (hmin m hm) (by omega)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hcd : Down μ₀ v[i] := ⟨he, by
        have := (hdepV _ (vx_spec (hS.2.2.1 (mem_ports hv hc) he)).1).2 m hm
        simpa [μ₀, vx_eq hS hv hc, hd] using Nat.lt_succ_of_le this⟩
      let S := {j | ∃ hj : j < v.length, Down μ₀ v[j]}
      obtain ⟨hj, hdj⟩ := Nat.sInf_mem (s := S) ⟨i, hi, hcd⟩
      exact ⟨v[sInf S], List.getElem_mem hj, (hup _ hj).2
        ⟨hdj, fun k hk hdk => Nat.not_lt_of_ge (Nat.sInf_le (s := S) ⟨hk.trans hj, hdk⟩) hk⟩⟩
  let f := after G μ₀
  have hf_mem : ∀ {d}, d ∈ allPorts G → f d ∈ allPorts G := fun hd =>
    map_after hS μ₀ ▸ Multiset.mem_map_of_mem f hd
  have hf_iter : ∀ k, f^[k] (leg 0) ∈ allPorts G :=
    Nat.rec h0 fun _ ih => by simpa [Function.iterate_succ_apply'] using hf_mem ih
  have hf_inj : ∀ {d₁ d₂}, d₁ ∈ allPorts G → d₂ ∈ allPorts G → f d₁ = f d₂ → d₁ = d₂ :=
    fun h1 h2 => (Multiset.nodup_map_iff_inj_on hS.2.1).1 ((map_after hS μ₀).symm ▸ hS.2.1) _ h1 _ h2
  let time (d : Port (ℕ ⊕ E)) : ℕ := sInf {k | f^[k] (leg 0) = d}
  refine ⟨fun d => ⟨depV (vx G d), up d, time d, 0, 0⟩, hT₀,
    Nat.eq_zero_of_le_zero (Nat.sInf_le rfl), fun d hd hne => ?_⟩
  change time (f d) = time d + 1
  have hk : f^[time d] (leg 0) = d := Nat.sInf_mem (tree_reach hS hT₀ d hd)
  have hj : f^[time (f d)] (leg 0) = f d := Nat.sInf_mem (tree_reach hS hT₀ (f d) (hf_mem hd))
  have hle : time (f d) ≤ time d + 1 := Nat.sInf_le (show f^[time d + 1] (leg 0) = f d by
    rw [Function.iterate_succ_apply', hk])
  cases h : time (f d) with
  | zero => exact absurd (h ▸ hj).symm hne
  | succ m =>
    rw [h, Function.iterate_succ_apply'] at hj
    have hge : time d ≤ m := Nat.sInf_le (hf_inj (hf_iter m) hd hj)
    omega

theorem exists_certificate (hb : 0 < b) (D : IsDisc (List.range b) G) (hB : (allPorts G).card < B) :
    ∃ μ : Port (ℕ ⊕ E) → Mark, ∀ v ∈ G, Passes b B μ v := by
  have hS : Simple b G := Simple.of_paired hb D.paired D.nodup D.legs
  obtain ⟨μ₀, hT, hτ⟩ := exists_tree_tour hS D.linked
  have hN : Nested b G μ₀ := nested_of_plane hS hτ D.plane
  let μ : Port (ℕ ⊕ E) → Mark := fun d =>
    ⟨(μ₀ d).depth, (μ₀ d).up, (μ₀ d).time,
     (opened G μ₀ (μ₀ d).time).card, (passed b μ₀ (μ₀ d).time).card % b⟩
  have hleg0 : leg 0 ∈ allPorts G := hS.2.2.2.2 ⟨rfl, hb⟩
  have hbound : ∀ (f : Port (ℕ ⊕ E) → ℕ) (d : Port (ℕ ⊕ E)),
      (∀ r ≤ f d, ∃ c ∈ allPorts G, f c = r) → f d < B := fun f d hsurj => by
    have hsub : range (f d + 1) ⊆ (allPorts G).toFinset.image f := fun r hr => by
      obtain ⟨c, hc, rfl⟩ := hsurj r (Nat.lt_succ_iff.1 (mem_range.1 hr))
      exact mem_image.2 ⟨c, Multiset.mem_toFinset.2 hc, rfl⟩
    have hle : f d + 1 ≤ (allPorts G).card :=
      calc f d + 1 = (range (f d + 1)).card := (card_range _).symm
        _ ≤ ((allPorts G).toFinset.image f).card := card_le_card hsub
        _ ≤ (allPorts G).toFinset.card := card_image_le
        _ ≤ (allPorts G).card := Multiset.toFinset_card_le _
    omega
  have hdep0 : (μ₀ (leg 0)).depth = 0 := by
    obtain ⟨v, hv, h0⟩ := mem_allPorts.1 hleg0
    exact (hT v hv).2.1 h0
  have hdepth : ∀ d ∈ allPorts G, (μ d).depth < B := fun d hd => hbound (fun c => (μ₀ c).depth) d <|
    tree_descend hS hT (p := fun d => ∀ r ≤ (μ₀ d).depth, ∃ c ∈ allPorts G, (μ₀ c).depth = r)
      (fun r hr => ⟨leg 0, hleg0, by rw [hdep0] at hr ⊢; omega⟩)
      (fun v hv d hd d' hd' ih r hr => ih r (by rwa [(hT v hv).1 d hd d' hd']))
      (fun d hd hu ih r hr => by
        obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
        have hdown := of_up hT hd hu
        have hle := (hT v hv).2.2.1 d hdv hdown.1
        by_cases h : r = (μ₀ d).depth
        · exact ⟨d, hd, h.symm⟩
        · exact ih r (by omega))
      d hd
  have htime : ∀ d ∈ allPorts G, (μ d).time < B := fun d hd => hbound (fun c => (μ₀ c).time) d <|
    tour_walk hS hτ (p := fun d => ∀ r ≤ (μ₀ d).time, ∃ c ∈ allPorts G, (μ₀ c).time = r)
      (fun r hr => ⟨leg 0, hleg0, by rw [hτ.1] at hr ⊢; omega⟩)
      (fun d hd hn ih r hr => by
        have ha : after G μ₀ d ∈ allPorts G := by
          rw [← map_after hS μ₀]; exact Multiset.mem_map_of_mem _ hd
        have ht := hτ.2 d hd hn
        by_cases h : r = (μ₀ (after G μ₀ d)).time
        · exact ⟨after G μ₀ d, ha, h.symm⟩
        · exact ih r (by omega))
      d hd
  have hsmall : ∀ d ∈ allPorts G, (μ d).Small b B := fun d hd =>
    ⟨hdepth d hd, htime d hd,
     lt_of_le_of_lt ((card_filter_le _ _).trans (Multiset.toFinset_card_le _)) hB,
     Nat.mod_lt _ hb⟩
  have hstep : ∀ d ∈ allPorts G, Step b μ d (after G μ d) := fun d hd => by
    refine ⟨hτ.2 d hd, ?_, ?_⟩
    · change ((opened G μ₀ (μ₀ (after G μ₀ d)).time).card : ℤ) =
        (opened G μ₀ (μ₀ d).time).card + rise μ₀ d
      simpa using sum_opened_after hS hτ (fun _ => (1 : ℤ)) hd
    · obtain ⟨hp1, hp2, hp3, _⟩ := passed_and_colour hS hτ
      change (passed b μ₀ (μ₀ (after G μ₀ d)).time).card % b = _
      rw [hp1 (fun s => s.card % b) (by simp) d hd]
      by_cases he : Edged d
      · simp [μ, he, hp2 d hd he]
      · obtain ⟨l, hl, rfl⟩ := eq_leg hS hd he
        have hnot : l ∉ passed b μ₀ (μ₀ (leg l)).time := by simp
        simp [μ, he, hp3 l hl, card_insert_of_notMem hnot, Nat.add_mod]
  refine ⟨μ, fun v hv => ⟨hT v hv, (forall_corners hS hv).2 fun d hdv => ?_, ?_, ?_, ?_⟩⟩
  · simpa [after] using hstep (cross μ d) (cross_mem hS (mem_ports hv hdv))
  · intro l s hl
    obtain ⟨rfl, hlb⟩ := hS.2.2.2.1 (mem_ports hv hl)
    exact ⟨rfl, hlb, by simp [μ, hN.2.2 l hlb, Nat.mod_eq_of_lt hlb],
      by simp [μ, hN.2.1 l hlb], by rintro rfl; exact hτ.1⟩
  · intro d hdv hc hlt
    have hnot : d ∉ opened G μ₀ (μ₀ d).time := by simp
    simp [μ, hN.1 d (mem_ports hv hdv) hc hlt, card_insert_of_notMem hnot]
  · intro d hdv
    have hd := mem_ports hv hdv
    exact ⟨hsmall d hd, fun he => hsmall (mate d) (hS.2.2.1 hd he)⟩

abbrev relabel (f : E → E') (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E') := (d.1.map id f, d.2)

lemma passes_relabel (f : E → E') {μ' : Port (ℕ ⊕ E') → Mark}
    (h : ∀ d, d ∈ v ∨ Edged d → μ' (relabel f d) = μ d) :
    Passes b B μ' (rename f v) ↔ Passes b B μ v := by
  have hrename : rename f v = v.map (relabel f) := rfl
  have hed : ∀ d, Edged (relabel f d) ↔ Edged d := fun d => by obtain ⟨_ | _, _⟩ := d <;> rfl
  have hleg : ∀ d l s, relabel f d = (.inl l, s) ↔ d = (.inl l, s) := fun d l s => by
    obtain ⟨_ | _, _⟩ := d <;> simp [relabel]
  have hmem_leg : ∀ l s, (.inl l, s) ∈ rename f v ↔ (.inl l, s) ∈ v := fun l s => by
    simp [hrename, hleg]
  have hμ_mate : ∀ d, Edged d → μ' (mate (relabel f d)) = μ (mate d) := fun d he => h (mate d) (.inr he)
  have hdown : ∀ d, Down μ' (relabel f d) ↔ Down μ d := fun d =>
    if he : Edged d then by simp only [Down, hed, he, h d (.inr he), hμ_mate d he]
    else by simp [Down, hed, he]
  have hbranch : ∀ d, Branch μ' (relabel f d) ↔ Branch μ d := fun d =>
    if he : Edged d then by simp only [Branch, hed, he, h d (.inr he), hμ_mate d he]
    else by simp [Branch, hed, he]
  have hchord : ∀ d, Chord μ' (relabel f d) ↔ Chord μ d := fun d => by simp only [Chord, hed, hbranch]
  have hcross : ∀ d, cross μ' (relabel f d) = relabel f (cross μ d) := fun d => by
    by_cases hb : Branch μ d <;> simp [cross, hbranch, hb]
  have hrise : ∀ d, rise μ' (relabel f d) = rise μ d := fun d => by
    by_cases hc : Chord μ d
    · simp only [rise, hchord, hc, h d (.inr hc.1), hμ_mate d hc.1]
    · simp [rise, hchord, hc]
  have hcorners : corners (rename f v) = (corners v).map fun p => (relabel f p.1, relabel f p.2) := by
    simp [corners, hrename, ← List.map_rotate, List.zip_map]
  have hstep : ∀ p ∈ corners v,
      Step b μ' (cross μ' (relabel f p.1)) (relabel f p.2) ↔ Step b μ (cross μ p.1) p.2 := by
    intro p hp
    have hmem := mem_of_corner hp
    have hc : cross μ p.1 ∈ v ∨ Edged (cross μ p.1) := by
      by_cases hb : Branch μ p.1
      · exact .inr (by rw [cross, if_pos hb]; exact hb.1)
      · exact .inl (by rw [cross, if_neg hb]; exact hmem.1)
    simp [Step, hcross, h _ hc, h _ (.inl hmem.2), hleg, hrise, hed]
  unfold Passes
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · unfold TreeAt
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · simp only [hrename, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun d hd => forall₂_congr fun d' hd' => by
        rw [h d (.inl hd), h d' (.inl hd')]
    · simp only [hmem_leg]
      exact imp_congr_right fun h0 => by
        rw [show (leg 0 : Port (ℕ ⊕ E')) = relabel f (leg 0) from rfl, h _ (.inl h0)]
    · simp only [hrename, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hed]
      exact forall₂_congr fun d hd => imp_congr_right fun he => by
        rw [h d (.inl hd), hμ_mate d he]
    · simp only [hrename, List.length_map, List.getElem_map]
      exact forall₂_congr fun i hi => by
        simp only [h _ (.inl (List.getElem_mem hi)), hdown]
    · rw [hmem_leg]
      refine or_congr_right ?_
      simp only [hrename, List.mem_map, exists_exists_and_eq_and]
      exact exists_congr fun d => and_congr_right fun hd => by rw [h d (.inl hd)]
  · simp only [hcorners, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr hstep
  · simp only [hmem_leg]
    refine forall₂_congr fun l s => imp_congr_right fun hl => and_congr_right ?_
    rintro rfl
    rw [show (leg l : Port (ℕ ⊕ E')) = relabel f (leg l) from rfl, h _ (.inl hl)]
  · simp only [hrename, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hchord]
    exact forall₂_congr fun d hd => imp_congr_right fun hc => by
      rw [h d (.inl hd), hμ_mate d hc.1]
  · simp only [hrename, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hed]
    exact forall₂_congr fun d hd => and_congr (by rw [h d (.inl hd)])
      (imp_congr_right fun he => by rw [hμ_mate d he])

def Locally (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop :=
  ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ Passes b B ν v

lemma no_false_leg (h : ∀ v ∈ G, Locally b B μ v) (l : ℕ) : (.inl l, false) ∉ allPorts G := fun hd => by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  simpa using ((h v hv).choose_spec.2.2.2.1 l false hd).1

def allCorners (G : Net (ℕ ⊕ E)) : Multiset (Port (ℕ ⊕ E) × Port (ℕ ⊕ E)) :=
  G.bind fun v => .ofList (corners v)

lemma allCorners_fst : (allCorners G).map Prod.fst = allPorts G := by
  simp [allCorners, allPorts, Multiset.map_bind, corners, List.map_fst_zip]

lemma allCorners_snd : (allCorners G).map Prod.snd = allPorts G := by
  rw [allCorners, Multiset.map_bind]
  exact Multiset.bind_congr fun v _ => by simpa [corners, List.map_snd_zip] using v.rotate_perm 1

theorem tight (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex ls ::ₘ G))
    (h0 : ls.count 0 = 1) : ls.Perm (List.range b) := by
  let seen (d : Port (ℕ ⊕ E)) : ℕ := d.1.elim id fun _ => (μ d).seen
  let step (d : Port (ℕ ⊕ E)) : ℕ := if Edged d then seen d else (seen d + 1) % b
  have hcorner : ∀ p ∈ allCorners G, seen p.2 = step (cross μ p.1) := by
    intro p hpc
    obtain ⟨v, hv, hpc⟩ := Multiset.mem_bind.1 hpc
    obtain ⟨ν, hν, hP⟩ := h v hv
    have hbr : Branch ν p.1 ↔ Branch μ p.1 :=
      and_congr_right fun he => by rw [hν p.1 he, hν (mate p.1) he]
    have hcross : cross ν p.1 = cross μ p.1 := by simp only [cross, hbr]
    have hseen : ∀ d, d ∈ v ∨ Edged d → (ν d).seen = seen d := by
      rintro ⟨l | e, s⟩ hde
      · obtain ⟨rfl, _, hs, _⟩ := hP.2.2.1 l s (hde.resolve_right (by simp [Edged]))
        exact hs
      · rw [hν _ rfl]; rfl
    have hst := (hP.2.1 p hpc).2.2
    rw [hcross] at hst
    have h1 : (ν p.2).seen = seen p.2 := hseen p.2 (Or.inl (mem_of_corner hpc).2)
    have h2 : (ν (cross μ p.1)).seen = seen (cross μ p.1) := hseen _ <| by
      by_cases he : Edged p.1
      · exact Or.inr (by unfold cross; split_ifs <;> exact he)
      · simp [cross, Branch, he, (mem_of_corner hpc).1]
    rw [← h1, hst, h2]
  have hmap : (allPorts G).map seen = (allPorts G).map step :=
    calc (allPorts G).map seen
      _ = (allCorners G).map (seen ∘ Prod.snd) := by rw [← allCorners_snd, Multiset.map_map]
      _ = (allCorners G).map ((step ∘ cross μ) ∘ Prod.fst) := Multiset.map_congr rfl hcorner
      _ = ((allPorts G).map (cross μ)).map step := by
        rw [← Multiset.map_map, allCorners_fst, Multiset.map_map]
      _ = (allPorts G).map step := by rw [map_cross (paired_counts hp).1]
  let L := (allPorts G).filter fun d => ¬ Edged d
  have hL_eq : L.map seen = (L.map seen).map fun l => (l + 1) % b := by
    have hsplit : (allPorts G).filter Edged + L = allPorts G := Multiset.filter_add_not Edged _
    rw [← hsplit, Multiset.map_add, Multiset.map_add] at hmap
    have he : ((allPorts G).filter Edged).map step = ((allPorts G).filter Edged).map seen :=
      Multiset.map_congr rfl fun d hd => if_pos (Multiset.mem_filter.1 hd).2
    have hl : L.map step = (L.map seen).map fun l => (l + 1) % b := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun d hd => if_neg (Multiset.mem_filter.1 hd).2
    rw [he, hl] at hmap
    exact add_left_cancel hmap
  have hL : L = (ls : Multiset ℕ).map leg := by
    ext ⟨l | e, s⟩
    · cases s
      · simp [L, no_false_leg h l, Multiset.count_eq_zero]
      · rw [Multiset.count_filter_of_pos (by simp [Edged]), (paired_counts hp).2 (no_false_leg h) l,
          Multiset.count_map_eq_count' leg _ (fun _ _ e => by simpa [leg] using e)]
        exact (Multiset.coe_count l ls).symm
    · simp [L, Edged, Multiset.count_eq_zero]
  have hperm : ls.Perm (ls.map fun l => (l + 1) % b) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe]
    simpa [hL, Multiset.map_map, Function.comp_def, seen] using hL_eq
  have hlt : ∀ l ∈ ls, l < b := fun l hl => by
    have hpos : 0 < (allPorts G).count (leg l) := by
      rw [(paired_counts hp).2 (no_false_leg h) l]
      exact List.count_pos_iff.2 hl
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 (Multiset.count_pos.1 hpos)
    exact ((h v hv).choose_spec.2.2.2.1 l true hdv).2.1
  have hsucc : ∀ k, k + 1 < b → ls.count (k + 1) = ls.count k := fun k hk => by
    rw [hperm.count_eq, List.count_eq_countP, List.countP_map, List.count_eq_countP]
    refine List.countP_congr fun x hx => ?_
    have hxb := hlt x hx
    by_cases h1 : x + 1 < b
    · simp [Nat.mod_eq_of_lt h1]
    · simp [show x + 1 = b by omega, Nat.mod_self, show x ≠ k by omega]
  have hcnt : ∀ k < b, ls.count k = 1 := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih => rw [hsucc k hk, ih (by omega)]
  rw [List.perm_iff_count]
  intro k
  by_cases hk : k < b
  · rw [hcnt k hk, List.Nodup.count List.nodup_range]
    simp [hk]
  · rw [List.count_eq_zero.2 fun h => hk (hlt k h), List.count_eq_zero.2]
    simp [hk]

theorem sound (hb : 0 < b) (h : ∀ v ∈ G, Locally b B μ v)
    (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    (∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ ∀ v ∈ G, Passes b B ν v) ∧
    G.card ≤ B ∧ IsDisc (List.range b) G := by
  have hfl := no_false_leg h
  obtain ⟨hpe, hpl⟩ := paired_counts hp
  have hleg : ∀ l, (allPorts G).count (leg l) = (List.range b).count l := hpl hfl
  let pick (v : List (Port (ℕ ⊕ E))) : Port (ℕ ⊕ E) → Mark :=
    if hv : v ∈ G then (h v hv).choose else μ
  let ν (d : Port (ℕ ⊕ E)) : Mark := if Edged d then μ d else pick (vx G d) d
  have hνP : ∀ v ∈ G, Passes b B ν v := fun v hv => by
    have hpk : pick v = (h v hv).choose := dif_pos hv
    obtain ⟨h1, h2⟩ : (∀ d, Edged d → pick v d = μ d) ∧ Passes b B (pick v) v :=
      hpk.symm ▸ (h v hv).choose_spec
    have hagree : ∀ d, d ∈ v ∨ Edged d → ν (relabel id d) = pick v d := fun d hd => by
      rw [show relabel id d = d by cases d; simp [relabel]]
      by_cases he : Edged d
      · simp [ν, he, h1 d he]
      · have hdv := hd.resolve_right he
        have hda := mem_ports hv hdv
        have hcnt : (allPorts G).count d ≤ 1 := by
          obtain ⟨l | _, false | true⟩ := d
          · exact absurd hda (hfl l)
          · exact hleg l ▸ List.nodup_iff_count_le_one.1 List.nodup_range l
          all_goals exact absurd rfl he
        have hvx := vertex_unique hcnt hv (vx_spec hda).1 hdv (vx_spec hda).2
        simp [ν, he, hvx]
    simpa [rename] using (passes_relabel id hagree).2 h2
  have h0_cnt : (allPorts G).count (leg 0) = 1 := by
    rw [hleg 0, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hb)]
  have h0_mem : leg 0 ∈ allPorts G := Multiset.count_pos.1 (by omega)
  have ht0 : (ν (leg 0)).time = 0 := by
    obtain ⟨v, hv, h0v⟩ := mem_allPorts.1 h0_mem
    exact ((hνP v hv).2.2.1 0 true h0v).2.2.2.2 rfl
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Multiset.mem_map.1 (allCorners_snd.symm ▸ h0_mem)
  obtain ⟨C, hC⟩ := Multiset.exists_cons_of_mem hp₀
  have hC_ne : ∀ p ∈ C, p.2 ≠ leg 0 := fun p hp hpeq => by
    have h1 : ((p₀ ::ₘ C).map Prod.snd).count (leg 0) = 1 := by rw [← hC, allCorners_snd, h0_cnt]
    simp only [Multiset.map_cons, hp₀_eq, Multiset.count_cons_self] at h1
    have hpos := Multiset.count_pos.2 (Multiset.mem_map.2 ⟨p, hp, hpeq⟩)
    omega
  let T := (allPorts G).map fun d => (ν d).time
  let A := C.map fun p => (ν (cross ν p.1)).time
  have hT_fst : T = (ν (cross ν p₀.1)).time ::ₘ A := by
    show (allPorts G).map _ = _
    rw [← map_cross (μ := ν) hpe, ← allCorners_fst, hC]
    simp [A, Multiset.map_map, Function.comp_def]
  have hT_snd : T = 0 ::ₘ A.map (· + 1) := by
    show (allPorts G).map _ = _
    rw [← allCorners_snd, hC]
    simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def, hp₀_eq, ht0, A]
    congr 1
    refine Multiset.map_congr rfl fun p hp => ?_
    obtain ⟨v, hv, hpv⟩ := Multiset.mem_bind.1 (hC ▸ Multiset.mem_cons_of_mem hp)
    exact ((hνP v hv).2.1 p (Multiset.mem_coe.1 hpv)).1 (hC_ne p hp)
  have hT_nd : T.Nodup := Multiset.nodup_iff_count_le_one.2 fun k => by
    induction k with
    | zero => rw [hT_snd, Multiset.count_cons_self, Multiset.count_eq_zero.2 (by simp)]
    | succ k ih =>
      have h1 : T.count (k + 1) = A.count k := by
        rw [hT_snd, Multiset.count_cons_of_ne (Nat.succ_ne_zero k),
          Multiset.count_map_eq_count' _ _ Nat.succ_injective]
      have h2 : A.count k ≤ T.count k := by rw [hT_fst, Multiset.count_cons]; omega
      omega
  have hnd : (allPorts G).Nodup := Multiset.Nodup.of_map _ hT_nd
  have hS : Simple b G := Simple.of_paired hb hp hnd hfl
  have hT : ∀ v ∈ G, TreeAt ν v := fun v hv => (hνP v hv).1
  have hcard_le : G.card ≤ B := by
    have hlen : ∀ n ∈ G.map List.length, 1 ≤ n := fun n hn => by
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hn
      rcases (hT v hv).2.2.2.2 with h0 | ⟨d, hd, _⟩
      exacts [List.length_pos_of_mem h0, List.length_pos_of_mem hd]
    have hsub : T.toFinset ⊆ Finset.range B := fun k hk => by
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hk)
      obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
      exact Finset.mem_range.2 ((hνP v hv).2.2.2.2 d hdv).1.2.1
    calc G.card ≤ (allPorts G).card := by
          simpa [allPorts, Function.comp_def] using Multiset.card_nsmul_le_sum hlen
      _ = T.toFinset.card := by
          rw [← Multiset.card_map (fun d => (ν d).time), Multiset.toFinset_card_of_nodup hT_nd]
      _ ≤ (Finset.range B).card := Finset.card_le_card hsub
      _ = B := Finset.card_range B
  exact ⟨⟨ν, fun _ hd => if_pos hd, hνP⟩, hcard_le,
    ⟨hp, hnd, hfl, tree_linked hS hT,
      plane_of_nested hS hT (isTour_of_passes hS hνP) (nested_of_passes hS hνP)⟩⟩

abbrev Label := Bool → Mark

def edgeMark (d : Port (ℕ ⊕ Label)) : Mark := d.1.elim (fun _ _ => ⟨0, false, 0, 0, 0⟩) id d.2

def Valid (b B : ℕ) (v : List (Port (ℕ ⊕ Label))) : Prop := v.length ≤ 3 ∧ Locally b B edgeMark v

end PlanarityCertificateLabels

open PlanarityCertificateLabels in
theorem labelledPlaneGraphStatement_holds : LabelledPlaneGraphStatement := by
  refine ⟨54, fun b M hb => ?_⟩
  let B := if M = 0 then 0 else 3 * M + 1
  let MS : Finset Mark :=
    ((((range B ×ˢ univ) ×ˢ range B) ×ˢ range B) ×ˢ range b).image
      fun ⟨⟨⟨⟨d, u⟩, t⟩, h⟩, s⟩ => ⟨d, u, t, h, s⟩
  let LS : Finset Label := (MS ×ˢ MS).image fun p t => cond t p.2 p.1
  let PS : Finset (Port (ℕ ⊕ Label)) :=
    ((range b).image fun l => (.inl l, true)) ∪ ((LS ×ˢ univ).image fun p => (.inr p.1, p.2))
  let PS' : Finset (Option (Port (ℕ ⊕ Label))) := insert none (PS.image some)
  let U : Finset (List (Port (ℕ ⊕ Label))) :=
    ((PS' ×ˢ PS') ×ˢ PS').image fun ⟨⟨a, b⟩, c⟩ => a.toList ++ b.toList ++ c.toList
  let N : Finset (List (Port (ℕ ⊕ Label))) := U.filter (Valid b B)
  have hmem : ∀ v, v ∈ N ↔ Valid b B v := fun v => by
    refine ⟨fun h => (mem_filter.1 h).2, fun hv => mem_filter.2 ⟨?_, hv⟩⟩
    obtain ⟨hlen, ν, hν, hP⟩ := hv
    have hMS : ∀ m : Mark, m.Small b B → m ∈ MS := fun ⟨d, u, t, h, s⟩ ⟨hd, ht, hh, hs⟩ =>
      mem_image.2 ⟨⟨⟨⟨⟨d, u⟩, t⟩, h⟩, s⟩, by simp [hd, ht, hh, hs], rfl⟩
    have hPS : ∀ d ∈ v, d ∈ PS := by
      rintro ⟨l | α, s⟩ hd
      · obtain ⟨rfl, hl, _⟩ := hP.2.2.1 l s hd
        exact mem_union_left _ (mem_image.2 ⟨l, mem_range.2 hl, rfl⟩)
      · have ⟨h1, h2⟩ := hP.2.2.2.2 (.inr α, s) hd
        have h2 := h2 rfl
        rw [hν (.inr α, s) rfl] at h1
        rw [hν (mate (.inr α, s)) rfl] at h2
        have hsm : ∀ t, (α t).Small b B := fun t => by cases s <;> cases t <;> first | exact h1 | exact h2
        have hα : α ∈ LS := mem_image.2 ⟨(α false, α true),
          mem_product.2 ⟨hMS _ (hsm false), hMS _ (hsm true)⟩, funext fun t => by cases t <;> rfl⟩
        exact mem_union_right _ (mem_image.2 ⟨(α, s), mem_product.2 ⟨hα, mem_univ _⟩, rfl⟩)
    have hnone : (none : Option (Port (ℕ ⊕ Label))) ∈ PS' := mem_insert_self ..
    have hsome : ∀ d ∈ v, some d ∈ PS' := fun d hd => mem_insert_of_mem (mem_image_of_mem some (hPS d hd))
    have hmk : ∀ a ∈ PS', ∀ b ∈ PS', ∀ c ∈ PS', a.toList ++ b.toList ++ c.toList ∈ U :=
      fun a ha b hb c hc => mem_image.2 ⟨⟨⟨a, b⟩, c⟩, mem_product.2 ⟨mem_product.2 ⟨ha, hb⟩, hc⟩, rfl⟩
    match v, hlen, hsome with
    | [], _, _ => exact hmk _ hnone _ hnone _ hnone
    | [x], _, hs => exact hmk _ (hs x (by simp)) _ hnone _ hnone
    | [x, y], _, hs => exact hmk _ (hs x (by simp)) _ (hs y (by simp)) _ hnone
    | [x, y, z], _, hs => exact hmk _ (hs x (by simp)) _ (hs y (by simp)) _ (hs z (by simp))
    | _ :: _ :: _ :: _ :: _, hlen, _ => simp at hlen; omega
  have hN_card : N.card ≤ (M + b + 1) ^ 54 := by
    have hB : B ≤ (M + b + 1) ^ 2 := by dsimp [B]; split_ifs <;> nlinarith
    have hMS_c : MS.card ≤ B * 2 * B * B * b := card_image_le.trans (by simp [card_product])
    have hLS_c : LS.card ≤ MS.card * MS.card := card_image_le.trans (by simp [card_product])
    have hPS'_c : PS'.card ≤ b + LS.card * 2 + 1 :=
      (card_insert_le _ _).trans <| Nat.add_le_add_right (card_image_le.trans <|
        (card_union_le _ _).trans <| Nat.add_le_add
          (card_image_le.trans (by simp)) (card_image_le.trans (by simp [card_product]))) 1
    have hU_c : N.card ≤ PS'.card * PS'.card * PS'.card :=
      (card_filter_le _ _).trans (card_image_le.trans (by simp [card_product]))
    generalize hX : M + b + 1 = X at hB ⊢; generalize B = n at hMS_c hB
    have hX2 : 2 ≤ X := by omega
    have h1 : MS.card ≤ X ^ 8 :=
      (hMS_c.trans (le_of_eq (by ring : n * 2 * n * n * b = 2 * n ^ 3 * b))).trans <|
        (show 2 * n ^ 3 * b ≤ X * (X ^ 2) ^ 3 * X by gcongr; omega).trans (le_of_eq (by ring))
    have h2 : LS.card ≤ X ^ 16 := (hLS_c.trans (Nat.mul_le_mul h1 h1)).trans (le_of_eq (by ring))
    have h3 : PS'.card ≤ X ^ 18 := calc
      PS'.card ≤ b + 1 + 2 * LS.card := by omega
      _ ≤ X ^ 17 + X * X ^ 16 :=
        Nat.add_le_add ((show b + 1 ≤ X by omega).trans (Nat.le_self_pow (by norm_num) X)) (by gcongr)
      _ ≤ X * X ^ 17 := by rw [show X ^ 17 + X * X ^ 16 = 2 * X ^ 17 by ring]; gcongr
      _ = X ^ 18 := by ring
    exact hU_c.trans ((Nat.mul_le_mul (Nat.mul_le_mul h3 h3) h3).trans (le_of_eq (by ring)))
  refine ⟨Label, N, hN_card, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hlen, _, _, hP⟩ := (hmem v).1 hv
    exact ⟨hlen, fun l hl => by simpa using (hP.2.2.1 l false hl).1⟩
  · intro G hG hp
    obtain ⟨_, hcard, hdisc⟩ := sound hb (fun v hv => ((hmem v).1 (hG v hv)).2) hp
    exact ⟨hcard.trans (by dsimp [B]; split_ifs <;> omega), hdisc⟩
  · exact fun ls G hG hp h0 => tight (fun v hv => ((hmem v).1 (hG v hv)).2) hp h0
  · intro E G D hM hdeg
    have hS : Simple b G := Simple.of_paired hb D.paired D.nodup D.legs
    have hports : (allPorts G).card < B := by
      obtain ⟨v, hv, _⟩ := mem_allPorts.1 (hS.2.2.2.2 ⟨rfl, hb⟩)
      have hpos : 0 < G.card := Multiset.card_pos_iff_exists_mem.2 ⟨v, hv⟩
      have h3 : (allPorts G).card ≤ 3 * G.card := by
        rw [allPorts, Multiset.card_bind, mul_comm]
        simp only [Function.comp_def, Multiset.coe_card]
        simpa using (G.map List.length).sum_le_card_nsmul 3 fun n hn => by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hn; exact hdeg w hw
      dsimp [B]; split_ifs <;> omega
    obtain ⟨μ, hP⟩ := exists_certificate hb D hports
    let f : E → Label := fun e s => μ (.inr e, s)
    let ν₀ : Port (ℕ ⊕ Label) → Mark := fun d => d.1.elim (fun l => μ (.inl l, d.2)) (fun α => α d.2)
    refine ⟨f, fun v hv => (hmem _).2 ⟨by simpa [rename] using hdeg v hv, ν₀,
      fun d he => by obtain ⟨_ | _, _⟩ := d; exact absurd he (by simp [Edged]); rfl,
      (passes_relabel f (μ := μ) (μ' := ν₀) fun d _ => by obtain ⟨_ | _, _⟩ := d <;> rfl).2 (hP v hv)⟩, ?_⟩
    intro f' hf'
    let ν (v : List (Port (ℕ ⊕ E))) := if hv : v ∈ G then ((hmem _).1 (hf' v hv)).2.choose else edgeMark
    let μ' (d : Port (ℕ ⊕ E)) := d.1.elim (fun _ => ν (vx G d) (relabel f' d)) (fun e => f' e d.2)
    have hP' : ∀ v ∈ G, Passes b B μ' v := fun v hv => by
      have hloc := ((hmem _).1 (hf' v hv)).2.choose_spec
      have hνv : ν v = ((hmem _).1 (hf' v hv)).2.choose := dif_pos hv
      refine (passes_relabel f' (μ := μ') (μ' := ν v) ?_).1 (hνv ▸ hloc.2)
      rintro ⟨l | e, s⟩ hde
      · simp [μ', vx_eq hS hv (hde.resolve_right (by simp [Edged]))]
      · exact hνv ▸ hloc.1 (.inr (f' e), s) rfl
    have heq := unique_passes hS hP hP'
    intro v hv
    refine List.map_congr_left fun d hd => ?_
    obtain ⟨l | e, s⟩ := d
    · rfl
    · have h1 := heq (.inr e, s) (mem_ports hv hd)
      have h2 := heq (.inr e, !s) (hS.2.2.1 (mem_ports hv hd) rfl)
      have hfe : f' e = f e := funext fun t => by
        cases s <;> cases t <;> first | simpa [μ', f] using h1 | simpa [μ', f] using h2
      simp [hfe]

end GaussianFoundations.Seed
