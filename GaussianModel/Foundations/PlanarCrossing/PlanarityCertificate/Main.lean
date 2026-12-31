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
  sorry

lemma exists_tree_tour (hS : Simple b G) (hl : Linked G) :
    ∃ μ : Port (ℕ ⊕ E) → Mark, (∀ v ∈ G, TreeAt μ v) ∧ IsTour b G μ := by
  sorry

theorem exists_certificate (hb : 0 < b) (D : IsDisc (List.range b) G) (hB : (allPorts G).card < B) :
    ∃ μ : Port (ℕ ⊕ E) → Mark, ∀ v ∈ G, Passes b B μ v := by
  sorry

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
