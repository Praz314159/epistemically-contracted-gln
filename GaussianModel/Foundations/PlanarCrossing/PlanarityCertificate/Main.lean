import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Tour
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E E' : Type} {b B : ℕ} {G : Net (ℕ ⊕ E)} {μ μ' : Port (ℕ ⊕ E) → Mark}
variable {v : List (Port (ℕ ⊕ E))} {ls : List ℕ}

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

section
variable (hS : Simple b G) (hP : ∀ v ∈ G, Passes b B μ v)
include hS hP

lemma step_of_passes {d} (hd : d ∈ allPorts G) : Step b μ d (after G μ d) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (cross_mem hS (μ := μ) hd)
  simpa [after] using (forall_corners hS hv).1 (hP v hv).2.1 _ hc

lemma leg_of_passes {l} (hl : l < b) :
    (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (hS.leg_mem hl)
  exact ((hP v hv).2.2.1 _ _ hc).2.2

lemma isTour_of_passes : IsTour b G μ :=
  ⟨(leg_of_passes hS hP hS.1).2.2 rfl, fun _ hd => (step_of_passes hS hP hd).1⟩

theorem nested_of_passes : Nested b G μ := by
  have hτ : IsTour b G μ := isTour_of_passes hS hP
  have hh : ∀ d ∈ allPorts G, (μ d).height = (opened G μ (μ d).time).card :=
    tour_walk hS hτ (by simp [opened, hτ.1, (leg_of_passes hS hP hS.1).2.1]) fun c hc _ ih => by
      have hsum := sum_opened_after hS hτ (fun _ => (1 : ℤ)) hc
      have hst := (step_of_passes hS hP hc).2.1
      simp only [sum_const, nsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_id] at hsum
      omega
  have hkey {l k} (hl : l < b) (h1 : passed b μ (μ (leg l)).time = range k)
      (h2 : (μ (leg l)).seen = k % b) : k = l := by
    have hnot : l ∉ range k := by simp [← h1]
    rw [mem_range] at hnot
    rw [(leg_of_passes hS hP hl).1, Nat.mod_eq_of_lt (by omega)] at h2
    exact h2.symm
  have hs : ∀ d ∈ allPorts G, ∃ k, passed b μ (μ d).time = range k ∧ (μ d).seen = k % b :=
    tour_walk hS hτ ⟨0, by simp [passed, hτ.1, (leg_of_passes hS hP hS.1).1]⟩ fun d hd hn ⟨k, h1, h2⟩ => by
      obtain ⟨_, hp2, hp3, _⟩ := passed_and_colour hS hτ
      rw [hτ.2 d hd hn, (step_of_passes hS hP hd).2.2]
      split_ifs with he
      · exact ⟨k, by rwa [hp2 d hd he], h2⟩
      · obtain ⟨l, hl, rfl⟩ := eq_leg hS hd he
        obtain rfl := hkey hl h1 h2
        exact ⟨k + 1, by rw [hp3 k hl, h1, range_add_one], by rw [(leg_of_passes hS hP hl).1]⟩
  refine ⟨fun d hd hc hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · induction hn : (μ d).time using Nat.strong_induction_on generalizing d with | h n ih =>
    rw [← hn]
    refine (eq_of_subset_of_card_le
      (insert_subset (mem_opened.2 ⟨hd, hc, hl, le_rfl⟩) fun c h => ?_) ?_).symm
    · obtain ⟨c1, c2, c3, c4⟩ := mem_opened.1 h
      have ha : d ∉ opened G μ (μ (mate c)).time := by
        rw [ih _ (hn ▸ c3) c c1 c2 (by omega) rfl, mem_insert, mem_opened]
        rintro (rfl | h) <;> omega
      have := mt (time_inj hS hτ hd (hS.2.2.1 c1 c2.1)) (by rintro rfl; rw [mate_mate] at hl; omega)
      simp only [mem_opened, hd, hc, true_and] at ha
      exact mem_opened.2 ⟨c1, c2, by omega, by omega⟩
    · obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
      rw [card_insert_of_notMem (by simp), ← hh d hd,
        ← hh _ (hS.2.2.1 hd hc.1), (hP v hv).2.2.2.1 d hdv hc hl]
  · rw [← card_eq_zero, ← hh (leg l) (hS.leg_mem hl), (leg_of_passes hS hP hl).2.1]
  · obtain ⟨k, h1, h2⟩ := hs (leg l) (hS.leg_mem hl)
    rwa [hkey hl h1 h2] at h1

theorem unique_passes (hP' : ∀ v ∈ G, Passes b B μ' v) : ∀ d ∈ allPorts G, μ' d = μ d := by
  have hdepth_le {ν ν' : Port (ℕ ⊕ E) → Mark} (hT : ∀ v ∈ G, TreeAt ν v)
      (hT' : ∀ v ∈ G, TreeAt ν' v) : ∀ d ∈ allPorts G, (ν' d).depth ≤ (ν d).depth :=
    tree_descend hS hT (by
      obtain ⟨v, hv, h0⟩ := mem_allPorts.1 (hS.leg_mem hS.1)
      rw [(hT v hv).2.1 h0, (hT' v hv).2.1 h0])
      (fun v hv d hd d' hd' h => by rwa [← (hT v hv).1 d hd d' hd', ← (hT' v hv).1 d hd d' hd'])
      fun d hd hu h => by
        obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
        have ⟨he, hlt⟩ := of_up hT hd hu
        exact ((hT' v hv).2.2.1 d hdv he).trans (by omega)
  have hdepth (d) (hd : d ∈ allPorts G) : (μ' d).depth = (μ d).depth :=
    le_antisymm (hdepth_le (fun v hv => (hP v hv).1) (fun v hv => (hP' v hv).1) d hd)
      (hdepth_le (fun v hv => (hP' v hv).1) (fun v hv => (hP v hv).1) d hd)
  have hdown (d) (hd : d ∈ allPorts G) : Down μ' d ↔ Down μ d :=
    and_congr_right fun he => by rw [hdepth d hd, hdepth (mate d) (hS.2.2.1 hd he)]
  have hup (d) (hd : d ∈ allPorts G) : (μ' d).up = (μ d).up := by
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hdv
    rw [Bool.eq_iff_iff, (hP' v hv).1.2.2.2.1 i hi, (hP v hv).1.2.2.2.1 i hi]
    exact and_congr (hdown _ hd)
      (forall₂_congr fun j hj => not_congr (hdown _ (mem_ports hv (List.getElem_mem _))))
  have hbranch (d) (hd : d ∈ allPorts G) : Branch μ' d ↔ Branch μ d :=
    and_congr_right fun he => by rw [hup d hd, hup (mate d) (hS.2.2.1 hd he)]
  have hst (d) (hd : d ∈ allPorts G) : Step b μ' d (after G μ d) := by
    simpa only [after, cross, hbranch d hd] using step_of_passes hS hP' hd
  have hτ := isTour_of_passes hS hP
  have htime : ∀ d ∈ allPorts G, (μ' d).time = (μ d).time :=
    tour_walk hS hτ (by rw [(isTour_of_passes hS hP').1, hτ.1]) fun d hd hn ih => by
      rw [(hst d hd).1 hn, hτ.2 d hd hn, ih]
  have hrise (d) (hd : d ∈ allPorts G) : rise μ' d = rise μ d :=
    if he : Edged d then by
      by_cases hb : Branch μ d <;> simp [rise, Chord, he, hbranch d hd, hb, htime d hd, htime _ (hS.2.2.1 hd he)]
    else by simp [rise, Chord, he]
  have hhs : ∀ d ∈ allPorts G, (μ' d).height = (μ d).height ∧ (μ' d).seen = (μ d).seen :=
    tour_walk hS hτ (by simp [leg_of_passes hS hP hS.1, leg_of_passes hS hP' hS.1])
      fun d hd _ ⟨ihh, ihs⟩ =>
        ⟨Int.natCast_inj.1 ((hst d hd).2.1.trans (by rw [ihh, hrise d hd, ← (step_of_passes hS hP hd).2.1])),
         (hst d hd).2.2.trans (by rw [ihs, ← (step_of_passes hS hP hd).2.2])⟩
  exact fun d hd => Mark.ext (hdepth d hd) (hup d hd) (htime d hd) (hhs d hd).1 (hhs d hd).2

end

lemma exists_tree_tour (hS : Simple b G) (hl : Linked G) :
    ∃ μ : Port (ℕ ⊕ E) → Mark, (∀ v ∈ G, TreeAt μ v) ∧ IsTour b G μ := by
  have h0 : leg 0 ∈ allPorts G := hS.leg_mem hS.1
  let V : ℕ → List (Port (ℕ ⊕ E)) → Prop :=
    Nat.rec (leg 0 ∈ ·) (fun _ ih v => ∃ c ∈ v, Edged c ∧ ih (vx G (mate c)))
  have hreach (v) (hv : v ∈ G) : ∃ k, V k v := by
    let c (w : ℕ ⊕ E) := ∃ d ∈ allPorts G, d.1 = w ∧ ∃ k, V k (vx G d)
    have hkey {d} (hd : d ∈ allPorts G) (h : c d.1) : ∃ k, V k (vx G d) := by
      obtain ⟨a, ha, e, k, hk⟩ := h
      rcases eq_or_mate e with rfl | rfl
      · exact ⟨k, hk⟩
      · exact ⟨k + 1, d, (vx_spec hd).2,
          by obtain ⟨l | e, _ | _⟩ := d <;> simp [Edged, hS.2.2.2] at hd ha ⊢, hk⟩
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (hl.ne v hv)
    simpa [vx_eq hS hv hd] using hkey (mem_ports hv hd) (hl.spread c
      (fun w hw a ha a' ha' h => ⟨a', mem_ports hw ha', rfl,
        vx_eq hS hw ha' ▸ vx_eq hS hw ha ▸ hkey (mem_ports hw ha) h⟩)
      _ h0 d (mem_ports hv hd) ⟨_, h0, rfl, 0, (vx_spec h0).2⟩)
  let depV (v : List (Port (ℕ ⊕ E))) : ℕ := sInf {k | V k v}
  let down (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ depV (vx G (mate d)) < depV (vx G d)
  let up (d : Port (ℕ ⊕ E)) : Bool :=
    decide (∃ (i : ℕ) (hi : i < (vx G d).length), (vx G d)[i] = d ∧ down d ∧
      ∀ (j : ℕ) (hj : j < i), ¬ down ((vx G d)[j]'(hj.trans hi)))
  let μ₀ (d : Port (ℕ ⊕ E)) : Mark := ⟨depV (vx G d), up d, 0, 0, 0⟩
  have hT₀ : ∀ v ∈ G, TreeAt μ₀ v := by
    intro v hv
    have hv_nd : v.Nodup := (Multiset.nodup_bind.1 hS.2.1).1 v hv
    have hup (i) (hi : i < v.length) :
        (μ₀ v[i]).up ↔ Down μ₀ v[i] ∧ ∀ (j : ℕ) (hj : j < i), ¬ Down μ₀ v[j] := by
      simp only [μ₀, up, down, Down, decide_eq_true_eq, vx_eq hS hv (List.getElem_mem hi)]
      exact ⟨fun ⟨i', _, heq, h⟩ => hv_nd.getElem_inj_iff.1 heq ▸ h, fun h => ⟨i, hi, rfl, h⟩⟩
    refine ⟨fun d hd d' hd' => by simp [μ₀, vx_eq hS hv hd, vx_eq hS hv hd'],
      fun h0v => (congrArg depV (vx_eq hS hv h0v)).trans
        (Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {k | V k v}) (m := 0) h0v)),
      fun d hd he => by
        simpa [μ₀, vx_eq hS hv hd] using Nat.sInf_le (s := {k | V k v})
          (show V (depV (vx G (mate d)) + 1) v from
            ⟨d, hd, he, Nat.sInf_mem (hreach _ (vx_spec (hS.2.2.1 (mem_ports hv hd) he)).1)⟩),
      hup, ?_⟩
    have hk : V (depV v) v := Nat.sInf_mem (hreach v hv)
    cases hd : depV v with
    | zero => exact .inl (by simpa [V, hd] using hk)
    | succ m =>
      obtain ⟨c, hc, he, hm⟩ := hd ▸ hk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      let S := {j | ∃ hj : j < v.length, Down μ₀ v[j]}
      obtain ⟨hj, hdj⟩ := Nat.sInf_mem (s := S) ⟨i, hi, he, by
        simpa [μ₀, vx_eq hS hv hc, hd] using Nat.lt_succ_of_le (Nat.sInf_le (s := {k | V k _}) hm)⟩
      exact .inr ⟨v[sInf S], List.getElem_mem hj, (hup _ hj).2
        ⟨hdj, fun k hk hdk => Nat.not_lt_of_ge (Nat.sInf_le (s := S) ⟨hk.trans hj, hdk⟩) hk⟩⟩
  let f := after G μ₀
  have hf_iter : ∀ k, f^[k] (leg 0) ∈ allPorts G :=
    Nat.rec h0 fun _ ih => Function.iterate_succ_apply' .. ▸ after_mem hS ih
  let time (d : Port (ℕ ⊕ E)) : ℕ := sInf {k | f^[k] (leg 0) = d}
  refine ⟨fun d => {μ₀ d with time := time d}, hT₀, Nat.eq_zero_of_le_zero (Nat.sInf_le rfl), fun d hd hne => ?_⟩
  change time (f d) = time d + 1
  have hk : f^[time d] (leg 0) = d := Nat.sInf_mem (tree_reach hS hT₀ d hd)
  have hj : f^[time (f d)] (leg 0) = f d := Nat.sInf_mem (tree_reach hS hT₀ (f d) (after_mem hS hd))
  have hle : time (f d) ≤ time d + 1 :=
    Nat.sInf_le (show f^[time d + 1] (leg 0) = f d by rw [Function.iterate_succ_apply', hk])
  cases h : time (f d) with
  | zero => exact absurd (h ▸ hj).symm hne
  | succ m =>
    have hge : time d ≤ m :=
      Nat.sInf_le (after_inj hS (hf_iter m) hd (by rwa [h, Function.iterate_succ_apply'] at hj))
    omega

theorem exists_certificate (hb : 0 < b) (D : IsDisc (List.range b) G) (hB : (allPorts G).card < B) :
    ∃ μ : Port (ℕ ⊕ E) → Mark, ∀ v ∈ G, Passes b B μ v := by
  have hS : Simple b G := Simple.of_paired hb D.paired D.nodup D.legs
  obtain ⟨μ₀, hT, hτ⟩ := exists_tree_tour hS D.linked
  have hN : Nested b G μ₀ := nested_of_plane hS hτ D.plane
  let μ (d : Port (ℕ ⊕ E)) : Mark :=
    {μ₀ d with height := (opened G μ₀ (μ₀ d).time).card,
               seen := (passed b μ₀ (μ₀ d).time).card % b}
  have hdesc (a : Port (ℕ ⊕ E) → ℕ)
      (ha : ∀ d ∈ allPorts G, a d ≠ 0 → ∃ c ∈ allPorts G, a d = a c + 1)
      {d} (hd : d ∈ allPorts G) : a d < (allPorts G).card := by
    have hsub (n : ℕ) : ∀ d ∈ allPorts G, a d = n → range (n + 1) ⊆ (allPorts G).toFinset.image a :=
      Nat.rec (fun d hd e => by simpa [e] using mem_image_of_mem a (Multiset.mem_toFinset.2 hd))
        (fun n ih d hd e => by
          obtain ⟨c, hc, e'⟩ := ha d hd (by omega)
          exact range_add_one ▸ insert_subset (by simpa [e] using mem_image_of_mem a (Multiset.mem_toFinset.2 hd))
            (ih c hc (by omega))) n
    simpa using (card_le_card (hsub _ d hd rfl)).trans (card_image_le.trans (Multiset.toFinset_card_le _))
  have hsmall (d) (hd : d ∈ allPorts G) : (μ d).Small b B := by
    refine ⟨(hdesc (fun c => (μ₀ c).depth) (fun c hc h => ?_) hd).trans hB,
      (hdesc (fun c => (μ₀ c).time) (fun c hc h => by
        obtain ⟨a, ha, rfl⟩ := after_surj hS μ₀ hc
        exact ⟨a, ha, hτ.2 a ha fun e => h (e ▸ hτ.1)⟩) hd).trans hB,
      ((card_filter_le _ _).trans (Multiset.toFinset_card_le _)).trans_lt hB, Nat.mod_lt _ hb⟩
    obtain ⟨v, hv, hcv⟩ := mem_allPorts.1 hc
    rcases (hT v hv).2.2.2.2 with h0 | ⟨u, huv, hu⟩
    · exact absurd (((hT v hv).1 c hcv _ h0).trans ((hT v hv).2.1 h0)) h
    · have ⟨he, hlt⟩ := of_up hT (mem_ports hv huv) hu
      have := (hT v hv).2.2.1 u huv he
      exact ⟨_, hS.2.2.1 (mem_ports hv huv) he, by rw [(hT v hv).1 c hcv u huv]; omega⟩
  have hstep (d) (hd : d ∈ allPorts G) : Step b μ d (after G μ d) := by
    obtain ⟨hp1, hp2, hp3, _⟩ := passed_and_colour hS hτ
    refine ⟨hτ.2 d hd, (by simpa using sum_opened_after hS hτ (fun _ => (1 : ℤ)) hd :
        ((opened G μ₀ (μ₀ (after G μ₀ d)).time).card : ℤ) = (opened G μ₀ (μ₀ d).time).card + rise μ₀ d),
      (hp1 (fun s => s.card % b) (by simp) d hd).trans ?_⟩
    split_ifs with he
    · rw [hp2 d hd he]
    · obtain ⟨l, hl, rfl⟩ := eq_leg hS hd he
      simpa [μ, hp3 l hl] using congrArg (· % b) (card_insert_of_notMem (show l ∉ _ by simp))
  refine ⟨μ, fun v hv => ⟨hT v hv,
    (forall_corners hS hv).2 fun d hdv => by simpa using hstep (cross μ d) (cross_mem hS (mem_ports hv hdv)),
    fun l s hl => by
      obtain ⟨rfl, hlb⟩ := hS.2.2.2.1 (mem_ports hv hl)
      exact ⟨rfl, hlb, by simp [μ, hN.2.2 l hlb, Nat.mod_eq_of_lt hlb],
        by simp [μ, hN.2.1 l hlb], fun e => e ▸ hτ.1⟩,
    fun d hdv hc hlt => by
      simpa [μ, hN.1 d (mem_ports hv hdv) hc hlt] using card_insert_of_notMem (show d ∉ _ by simp),
    fun d hdv => ⟨hsmall d (mem_ports hv hdv), fun he => hsmall _ (hS.2.2.1 (mem_ports hv hdv) he)⟩⟩⟩

abbrev relabel (f : E → E') (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E') := (d.1.map id f, d.2)

lemma passes_relabel (f : E → E') {μ' : Port (ℕ ⊕ E') → Mark}
    (h : ∀ d, d ∈ v ∨ Edged d → μ' (relabel f d) = μ d) :
    Passes b B μ' (rename f v) ↔ Passes b B μ v := by
  have h1 {d} (hd : d ∈ v) := h d (.inl hd)
  have hleg' {l} (hl : leg l ∈ v) : μ' (leg l) = μ (leg l) := h1 hl
  have h2m {d} (he : Edged d) : μ' (mate (relabel f d)) = μ (mate d) := h (mate d) (.inr he)
  have hed (d) : Edged (relabel f d) ↔ Edged d := by obtain ⟨_ | _, _⟩ := d <;> rfl
  have hleg (d l s) : relabel f d = (.inl l, s) ↔ d = (.inl l, s) := by obtain ⟨_ | _, _⟩ := d <;> simp [relabel]
  have hdown (d) : Down μ' (relabel f d) ↔ Down μ d :=
    if he : Edged d then by simp only [Down, hed, he, h d (.inr he), h2m he] else by simp [Down, hed, he]
  have hbranch (d) : Branch μ' (relabel f d) ↔ Branch μ d :=
    if he : Edged d then by simp only [Branch, hed, he, h d (.inr he), h2m he] else by simp [Branch, hed, he]
  have hchord (d) : Chord μ' (relabel f d) ↔ Chord μ d := by simp [Chord, hed, hbranch]
  have hcross (d) : cross μ' (relabel f d) = relabel f (cross μ d) := by
    by_cases hb : Branch μ d <;> simp [cross, hbranch, hb]
  have hrise (d) : rise μ' (relabel f d) = rise μ d :=
    if hc : Chord μ d then by simp only [rise, hchord, hc, h d (.inr hc.1), h2m hc.1]
    else by simp [rise, hchord, hc]
  have hcorners : corners (rename f v) = (corners v).map (Prod.map (relabel f) (relabel f)) := by
    simp [corners, rename, ← List.map_rotate, List.zip_map]
  simp only [Passes, TreeAt, hcorners, show ∀ l s, (.inl l, s) ∈ rename f v ↔ (.inl l, s) ∈ v from
    fun l s => by simp [rename, hleg]]
  simp only [rename, List.forall_mem_map, List.length_map, List.getElem_map,
    hed, hdown, hchord, hcross, hrise]
  refine and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · exact forall₂_congr fun d hd => forall₂_congr fun d' hd' => by rw [h1 hd, h1 hd']
  · exact imp_congr_right fun h0 => by rw [hleg' h0]
  · exact forall₂_congr fun d hd => imp_congr_right fun he => by rw [h1 hd, h2m he]
  · exact forall₂_congr fun i hi => by rw [h1 (List.getElem_mem hi)]
  · exact or_congr_right (by
      simp only [List.mem_map, exists_exists_and_eq_and]
      exact exists_congr fun d => and_congr_right fun hd => by rw [h1 hd])
  · refine forall₂_congr fun p hp => ?_
    obtain ⟨p1, p2⟩ := mem_of_corner hp
    have hc := h (cross μ p.1) (by unfold cross; split_ifs with hb; exacts [.inr hb.1, .inl p1])
    simp [Step, hcross, hc, h1 p2, hleg, hrise, hed]
  · exact forall₂_congr fun l s => imp_congr_right fun hl =>
      and_congr_right (by rintro rfl; rw [hleg' hl])
  · exact forall₂_congr fun d hd => imp_congr_right fun hc => by rw [h1 hd, h2m hc.1]
  · exact forall₂_congr fun d hd => and_congr (by rw [h1 hd]) (imp_congr_right fun he => by rw [h2m he])

def Locally (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop :=
  ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ Passes b B ν v

lemma no_false_leg (h : ∀ v ∈ G, Locally b B μ v) (l : ℕ) : (.inl l, false) ∉ allPorts G := fun hd => by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  simpa using ((h v hv).choose_spec.2.2.2.1 l false hd).1

lemma glue_passes (f : E → E') {μ : Port (ℕ ⊕ E') → Mark}
    (h : ∀ v ∈ G, Locally b B μ (rename f v))
    (hcnt : ∀ l s, (.inl l, s) ∈ allPorts G → (allPorts G).count (.inl l, s) ≤ 1) :
    ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ (relabel f d)) ∧ ∀ v ∈ G, Passes b B ν v := by
  have : Nonempty Mark := ⟨μ (leg 0)⟩
  choose! pick hpk hP using h
  refine ⟨fun d => if Edged d then μ (relabel f d) else pick (vx G d) (relabel f d),
    fun d he => if_pos he, fun v hv => (passes_relabel f (μ' := pick v) fun d hd => ?_).1 (hP v hv)⟩
  by_cases he : Edged d
  · simp [he, hpk v hv (relabel f d) (by obtain ⟨_ | _, _⟩ := d <;> exact he)]
  · obtain ⟨l | e, s⟩ := d
    · have hdv := hd.resolve_right he
      have hda := mem_ports hv hdv
      simp [he, vertex_unique (hcnt l s hda) hv (vx_spec hda).1 hdv (vx_spec hda).2]
    · exact absurd rfl he

def allCorners (G : Net (ℕ ⊕ E)) : Multiset (Port (ℕ ⊕ E) × Port (ℕ ⊕ E)) :=
  G.bind fun v => .ofList (corners v)

lemma allCorners_fst : (allCorners G).map Prod.fst = allPorts G := by
  simp [allCorners, allPorts, Multiset.map_bind, corners, List.map_fst_zip]

lemma allCorners_snd : (allCorners G).map Prod.snd = allPorts G := by
  rw [allCorners, Multiset.map_bind]
  exact Multiset.bind_congr fun v _ => by simpa [corners, List.map_snd_zip] using v.rotate_perm 1

theorem tight (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex ls ::ₘ G))
    (h0 : ls.count 0 = 1) : ls.Perm (List.range b) := by
  let S (g : ℕ → ℕ) (d : Port (ℕ ⊕ E)) : ℕ := d.1.elim g fun _ => (μ d).seen
  have h1 : (allPorts G).map (S id) = (allPorts G).map (S fun l => (l + 1) % b) := by
    conv_rhs => rw [← map_cross (μ := μ) (paired_counts hp).1, ← allCorners_fst]
    rw [← allCorners_snd]
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun p hpc => ?_
    obtain ⟨v, hv, hpc⟩ := Multiset.mem_bind.1 hpc
    obtain ⟨ν, hν, hP⟩ := h v hv
    obtain ⟨p1, p2⟩ := mem_of_corner hpc
    have hkey (g d) (hd : d ∈ v ∨ Edged d) : S g d = if Edged d then (ν d).seen else g (ν d).seen := by
      obtain ⟨l | e, s⟩ := d
      · obtain ⟨rfl, _, hs, _⟩ := hP.2.2.1 l s (hd.resolve_right (by simp [Edged]))
        simp [S, hs, Edged]
      · simp [S, hν (.inr e, s) rfl, Edged]
    have hx : cross μ p.1 = cross ν p.1 := by
      simp only [cross, show Branch μ p.1 ↔ Branch ν p.1 from
        and_congr_right fun he => by rw [hν _ he, hν (mate _) he]]
    change S id p.2 = S _ (cross μ p.1)
    rw [hkey _ _ (.inl p2), id, ite_self, hx, (hP.2.1 p hpc).2.2, hkey]
    unfold cross; split_ifs with hb
    exacts [.inr hb.1, .inl p1]
  have h2 : (allPorts G).filter (¬ Edged ·) = (ls : Multiset ℕ).map leg := by
    ext ⟨l | e, _ | _⟩
    · simp [no_false_leg h l, Multiset.count_eq_zero]
    · rw [Multiset.count_filter_of_pos (by simp [Edged]), (paired_counts hp).2 (no_false_leg h) l,
        Multiset.count_map_eq_count' leg _ (fun _ _ e => by simpa [leg] using e), Multiset.coe_count]
    all_goals simp [Edged, Multiset.count_eq_zero]
  have h3 (g) : (allPorts G).map (S g) =
      ((allPorts G).filter Edged).map (fun d => (μ d).seen) + (ls : Multiset ℕ).map g := by
    conv_lhs => rw [← Multiset.filter_add_not Edged (allPorts G)]
    rw [Multiset.map_add, h2, Multiset.map_map]
    exact congrArg (· + _) (Multiset.map_congr rfl fun d hd => by
      obtain ⟨_ | _, _⟩ := d <;> simp [S, Edged] at hd ⊢)
  rw [h3, h3, add_right_inj, Multiset.map_id] at h1
  have hlt (l) (hl : l ∈ ls) : l < b := by
    rw [← List.count_pos_iff, ← (paired_counts hp).2 (no_false_leg h), Multiset.count_pos] at hl
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hl
    exact ((h v hv).choose_spec.2.2.2.1 l true hdv).2.1
  refine List.perm_iff_count.2 fun l => ?_
  rw [List.count_range]
  split_ifs with hl
  · induction l with
    | zero => exact h0
    | succ l ih =>
      rw [← Multiset.coe_count, h1, Multiset.count_map]
      conv_rhs => rw [← ih (by omega), ← Multiset.coe_count, Multiset.count_eq_card_filter_eq]
      refine congrArg _ (Multiset.filter_congr fun k hk => ?_)
      have := hlt k hk
      rcases lt_or_eq_of_le (by omega : k + 1 ≤ b) with ha | ha
      · rw [Nat.mod_eq_of_lt ha]; omega
      · rw [ha, Nat.mod_self]; omega
  · exact List.count_eq_zero.2 (mt (hlt l) hl)

theorem sound (hb : 0 < b) (h : ∀ v ∈ G, Locally b B μ v)
    (hp : Paired (outerVertex (List.range b) ::ₘ G)) : G.card ≤ B ∧ IsDisc (List.range b) G := by
  have hfl := no_false_leg h
  obtain ⟨hpe, hpl⟩ := paired_counts hp
  have hleg := hpl hfl
  obtain ⟨ν, -, hνP⟩ := glue_passes (id : E → E) (by simpa [rename] using h) fun l s hda => by
    cases s
    · exact absurd hda (hfl l)
    · exact hleg l ▸ List.nodup_iff_count_le_one.1 List.nodup_range l
  have h0_cnt : (allPorts G).count (leg 0) = 1 :=
    (hleg 0).trans (List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hb))
  have h0_mem : leg 0 ∈ allPorts G := Multiset.count_pos.1 (by omega)
  have ht0 : (ν (leg 0)).time = 0 := by
    obtain ⟨v, hv, h0v⟩ := mem_allPorts.1 h0_mem
    exact ((hνP v hv).2.2.1 0 true h0v).2.2.2.2 rfl
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Multiset.mem_map.1 (allCorners_snd.symm ▸ h0_mem)
  obtain ⟨C, hC⟩ := Multiset.exists_cons_of_mem hp₀
  have hC_ne (p) (hp : p ∈ C) (hpeq : p.2 = leg 0) : False := by
    have h1 : ((p₀ ::ₘ C).map Prod.snd).count (leg 0) = 1 := by rw [← hC, allCorners_snd, h0_cnt]
    simp only [Multiset.map_cons, hp₀_eq, Multiset.count_cons_self] at h1
    have := Multiset.count_pos.2 (Multiset.mem_map.2 ⟨p, hp, hpeq⟩)
    omega
  let T := (allPorts G).map fun d => (ν d).time
  let A := C.map fun p => (ν (cross ν p.1)).time
  have hT_fst : T = (ν (cross ν p₀.1)).time ::ₘ A := by
    dsimp only [T, A]
    rw [← map_cross (μ := ν) hpe, ← allCorners_fst, hC]
    simp [Multiset.map_map, Function.comp_def]
  have hT_snd : T = 0 ::ₘ A.map (· + 1) := by
    dsimp only [T, A]
    rw [← allCorners_snd, hC]
    simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def, hp₀_eq, ht0]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    obtain ⟨v, hv, hpv⟩ := Multiset.mem_bind.1 (hC ▸ Multiset.mem_cons_of_mem hp)
    exact ((hνP v hv).2.1 p (Multiset.mem_coe.1 hpv)).1 (hC_ne p hp)
  have hT_nd : T.Nodup := Multiset.nodup_iff_count_le_one.2 fun k => by
    induction k with
    | zero => rw [hT_snd, Multiset.count_cons_self, Multiset.count_eq_zero.2 (by simp)]
    | succ k ih =>
      rw [hT_snd, Multiset.count_cons_of_ne (Nat.succ_ne_zero k),
        Multiset.count_map_eq_count' _ _ Nat.succ_injective]
      exact (by rw [hT_fst, Multiset.count_cons]; omega : A.count k ≤ T.count k).trans ih
  have hS : Simple b G := Simple.of_paired hb hp (Multiset.Nodup.of_map _ hT_nd) hfl
  have hT : ∀ v ∈ G, TreeAt ν v := fun v hv => (hνP v hv).1
  refine ⟨calc G.card = (G.map fun _ => 1).sum := by simp
    _ ≤ (allPorts G).card := by
      rw [allPorts, Multiset.card_bind]
      exact Multiset.sum_map_le_sum_map _ _ fun v hv =>
        List.length_pos_iff.2 ((tree_linked hS hT).ne v hv)
    _ ≤ B := by
      have hsub : T ⊆ Multiset.range B := fun k hk => by
        obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hk
        obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
        exact Multiset.mem_range.2 ((hνP v hv).2.2.2.2 d hdv).1.2.1
      simpa [T] using Multiset.card_le_card ((Multiset.le_iff_subset hT_nd).2 hsub),
    hp, hS.2.1, hfl, tree_linked hS hT,
    plane_of_nested hS (isTour_of_passes hS hνP) hT (nested_of_passes hS hνP)⟩

abbrev Label := Bool → Mark

def edgeMark (d : Port (ℕ ⊕ Label)) : Mark := d.1.elim (fun _ _ => ⟨0, false, 0, 0, 0⟩) id d.2

def Valid (b B : ℕ) (v : List (Port (ℕ ⊕ Label))) : Prop := v.length ≤ 3 ∧ Locally b B edgeMark v

end PlanarityCertificateLabels

open PlanarityCertificateLabels in
theorem labelledPlaneGraphStatement_holds : LabelledPlaneGraphStatement := by
  refine ⟨76, fun b M hb => ?_⟩
  let B := 4 * M
  have hvalid (Y : ℕ) (hbY : b ≤ Y) (hBY : B ≤ Y) (hY : 2 ≤ Y) :
      ∃ N : Finset (List (Port (ℕ ⊕ Label))), N.card ≤ Y ^ 38 ∧ ∀ v, v ∈ N ↔ Valid b B v := by
    let mk (c : Fin Y × Bool × Fin Y × Fin Y × Fin Y) : Mark := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
    let C := (Fin Y ⊕ (Bool → Fin Y × Bool × Fin Y × Fin Y × Fin Y)) × Bool
    let pt (c : C) : Port (ℕ ⊕ Label) := (c.1.map Fin.val (mk ∘ ·), c.2)
    have hC : Fintype.card C ≤ Y ^ 12 := calc
      Fintype.card C = (Y ^ 1 + (2 * Y ^ 4) ^ 2) * 2 := by simp [C]; ring
      _ ≤ (Y ^ 10 + (Y * Y ^ 4) ^ 2) * Y := by gcongr <;> omega
      _ = 2 * Y ^ 11 := by ring
      _ ≤ Y * Y ^ 11 := by gcongr
      _ = Y ^ 12 := by ring
    refine ⟨(univ.image fun c : Fin 4 × (Fin 3 → C) => (List.ofFn (pt ∘ c.2)).take c.1).filter (Valid b B),
      (card_filter_le _ _).trans (card_image_le.trans (calc _ = 2 ^ 2 * Fintype.card C ^ 3 := by simp
        _ ≤ Y ^ 2 * (Y ^ 12) ^ 3 := by gcongr
        _ = Y ^ 38 := by ring)), fun v => mem_filter.trans (and_iff_right_of_imp ?_)⟩
    rintro ⟨hlen, ν, hν, hP⟩
    have hpt : ∀ d ∈ v, ∃ c, pt c = d := by
      rintro ⟨l | α, s⟩ hd
      · exact ⟨(.inl ⟨l, (hP.2.2.1 l s hd).2.1.trans_le hbY⟩, s), rfl⟩
      · have ⟨h1, h2⟩ := hP.2.2.2.2 (.inr α, s) hd
        have h1 := hν (.inr α, s) rfl ▸ h1
        have h2 := hν (mate (.inr α, s)) rfl ▸ h2 rfl
        have hsm (t : Bool) : (α t).Small b B := by cases s <;> cases t <;> first | exact h1 | exact h2
        exact ⟨(.inr fun t => (⟨_, (hsm t).1.trans_le hBY⟩, (α t).up, ⟨_, (hsm t).2.1.trans_le hBY⟩,
          ⟨_, (hsm t).2.2.1.trans_le hBY⟩, ⟨_, (hsm t).2.2.2.trans_le hbY⟩), s), rfl⟩
    have : Nonempty C := ⟨(.inl ⟨0, by omega⟩, true)⟩
    choose! c hc using hpt
    refine mem_image.2 ⟨(⟨v.length, by omega⟩, fun i => c (v.getD i (leg 0))), mem_univ _,
      List.ext_getElem (by simpa using hlen) fun i h1 h2 => ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
    simp [h2, hc]
  have hY := Nat.le_self_pow two_ne_zero (M + b + 1)
  obtain ⟨N, hN_card, hmem⟩ := hvalid ((M + b + 1) ^ 2) (by omega) (by dsimp [B]; nlinarith) (by omega)
  refine ⟨Label, N, by rwa [← pow_mul] at hN_card, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hlen, _, _, hP⟩ := (hmem v).1 hv
    exact ⟨hlen, fun l hl => by simpa using (hP.2.2.1 l false hl).1⟩
  · exact fun G hG hp => (sound hb (fun v hv => ((hmem v).1 (hG v hv)).2) hp).imp_left fun h => by omega
  · exact fun ls G hG hp h0 => tight (fun v hv => ((hmem v).1 (hG v hv)).2) hp h0
  · intro E G D hM hdeg
    have hS : Simple b G := Simple.of_paired hb D.paired D.nodup D.legs
    have hports : (allPorts G).card < B := by
      have hpos := Multiset.card_pos_iff_exists_mem.2 ⟨_, (mem_allPorts.1 (hS.leg_mem hb)).choose_spec.1⟩
      have h3 : (allPorts G).card ≤ G.card * 3 := by
        simpa [allPorts, Function.comp_def] using
          Multiset.sum_map_le_sum_map List.length (fun _ => 3) hdeg
      omega
    obtain ⟨μ, hP⟩ := exists_certificate hb D hports
    let f (e : E) : Label := fun s => μ (.inr e, s)
    let ν₀ (d : Port (ℕ ⊕ Label)) : Mark := d.1.elim (fun l => μ (.inl l, d.2)) (fun α => α d.2)
    refine ⟨f, fun v hv => (hmem _).2 ⟨by simpa [rename] using hdeg v hv, ν₀,
      fun d he => by obtain ⟨_ | _, _⟩ := d; exact absurd he (by simp [Edged]); rfl,
      (passes_relabel f (μ := μ) (μ' := ν₀) fun d _ => by obtain ⟨_ | _, _⟩ := d <;> rfl).2 (hP v hv)⟩, ?_⟩
    intro f' hf'
    obtain ⟨μ', hμ', hP'⟩ := glue_passes f' (fun v hv => ((hmem _).1 (hf' v hv)).2)
      fun _ _ _ => Multiset.nodup_iff_count_le_one.1 hS.2.1 _
    refine fun v hv => List.map_congr_left fun d hd => ?_
    obtain ⟨l | e, s⟩ := d
    · rfl
    · simp [show f' e = f e from funext fun t => by
        simpa [edgeMark, f] using (hμ' (.inr e, t) rfl).symm.trans (unique_passes hS hP hP' (.inr e, t) (by
          cases s <;> cases t <;> first | exact mem_ports hv hd | exact hS.2.2.1 (mem_ports hv hd) rfl))]

end GaussianFoundations.Seed
