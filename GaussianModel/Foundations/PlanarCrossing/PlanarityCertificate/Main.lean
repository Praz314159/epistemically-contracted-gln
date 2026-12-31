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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem sound (hb : 0 < b) (h : ∀ v ∈ G, Locally b B μ v)
    (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    (∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ ∀ v ∈ G, Passes b B ν v) ∧
    G.card ≤ B ∧ IsDisc (List.range b) G := by
  sorry

abbrev Label := Bool → Mark

def edgeMark (d : Port (ℕ ⊕ Label)) : Mark := d.1.elim (fun _ _ => ⟨0, false, 0, 0, 0⟩) id d.2

def Valid (b B : ℕ) (v : List (Port (ℕ ⊕ Label))) : Prop := v.length ≤ 3 ∧ Locally b B edgeMark v

end PlanarityCertificateLabels

open PlanarityCertificateLabels in
theorem labelledPlaneGraphStatement_holds : LabelledPlaneGraphStatement := by
  sorry

end GaussianFoundations.Seed
