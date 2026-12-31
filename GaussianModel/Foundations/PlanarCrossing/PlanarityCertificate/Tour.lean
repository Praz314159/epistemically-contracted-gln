import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d d' c : Port (ℕ ⊕ E)} {v v' : List (Port (ℕ ⊕ E))} {ls : List ℕ}

abbrev Edged (d : Port (ℕ ⊕ E)) : Prop := d.1.isRight

abbrev leg (l : ℕ) : Port (ℕ ⊕ E) := (.inl l, true)

def Simple (b : ℕ) (G : Net (ℕ ⊕ E)) : Prop :=
  0 < b ∧ (allPorts G).Nodup ∧
  (∀ {d}, d ∈ allPorts G → Edged d → mate d ∈ allPorts G) ∧
  (∀ {l s}, (.inl l, s) ∈ allPorts G ↔ s = true ∧ l < b)

def vx (G : Net (ℕ ⊕ E)) (d : Port (ℕ ⊕ E)) : List (Port (ℕ ⊕ E)) := epsilon fun v => v ∈ G ∧ d ∈ v

def nx (G : Net (ℕ ⊕ E)) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) :=
  let v := vx G d
  v.getD ((v.idxOf d + 1) % v.length) d

def corners {α : Type} (v : List α) : List (α × α) := v.zip (v.rotate 1)

lemma mem_ports (hv : v ∈ G) (hd : d ∈ v) : d ∈ allPorts G := mem_allPorts.2 ⟨v, hv, hd⟩

lemma eq_or_mate (h : d'.1 = d.1) : d' = d ∨ d' = mate d := by
  obtain ⟨e, _ | _⟩ := d <;> obtain ⟨e', _ | _⟩ := d' <;> simp_all

lemma vx_spec (h : d ∈ allPorts G) : vx G d ∈ G ∧ d ∈ vx G d := epsilon_spec (mem_allPorts.1 h)

lemma mem_of_corner {α : Type} {v : List α} {p : α × α} (h : p ∈ corners v) : p.1 ∈ v ∧ p.2 ∈ v := by
  simpa using List.of_mem_zip h

lemma vertex_unique (h : (allPorts G).count d ≤ 1) (hv : v ∈ G) (hv' : v' ∈ G)
    (hd : d ∈ v) (hd' : d ∈ v') : v' = v := by
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hv
  refine (Multiset.mem_cons.1 hv').resolve_right fun hv' => ?_
  have h1 := Multiset.count_pos.2 (mem_ports hv' hd')
  have h2 := Multiset.count_pos.2 (Multiset.mem_coe.2 hd)
  rw [allPorts_cons, Multiset.count_add] at h
  omega

lemma vx_eq (hS : Simple b G) (hv : v ∈ G) (hd : d ∈ v) : vx G d = v :=
  have h := vx_spec (mem_ports hv hd)
  vertex_unique (Multiset.nodup_iff_count_le_one.1 hS.2.1 d) hv h.1 hd h.2

lemma eq_leg (hS : Simple b G) (hd : d ∈ allPorts G) (he : ¬ Edged d) : ∃ l < b, d = leg l := by
  obtain ⟨l | e, s⟩ := d
  · obtain ⟨rfl, h⟩ := hS.2.2.2.1 hd; exact ⟨l, h, rfl⟩
  · simp [Edged] at he

lemma paired_counts (h : Paired (outerVertex ls ::ₘ G)) :
    (∀ d, Edged d → (allPorts G).count (mate d) = (allPorts G).count d) ∧
    ((∀ l, (.inl l, false) ∉ allPorts G) → ∀ l, (allPorts G).count (leg l) = ls.count l) := by
  let O : Multiset (Port (ℕ ⊕ E)) := outerVertex (E := E) ls
  have hO : O = (ls : Multiset ℕ).map fun k => (.inl k, false) := by
    simp [O, outerVertex, Multiset.map_coe]
  have hcnt : ∀ p, O.count (mate p) + (allPorts G).count (mate p) =
      O.count p + (allPorts G).count p := fun p => by
    have hp := congrArg (Multiset.count (mate p)) h
    rw [Multiset.count_map_eq_count' _ _ mate_injective, allPorts_cons,
      Multiset.count_add, Multiset.count_add] at hp
    exact hp.symm
  have hzero : ∀ p : Port (ℕ ⊕ E), p.1.isRight ∨ p.2 = true → O.count p = 0 := fun p hp =>
    Multiset.count_eq_zero.2 fun hmem => by
      rw [hO, Multiset.mem_map] at hmem
      obtain ⟨l, _, rfl⟩ := hmem
      simp at hp
  refine ⟨fun d hd => ?_, fun hl l => ?_⟩
  · have := hcnt d
    rw [hzero (mate d) (.inl hd), hzero d (.inl hd), zero_add, zero_add] at this
    exact this
  · have := hcnt (.inl l, false)
    have hmem : (allPorts G).count (.inl l, false) = 0 := Multiset.count_eq_zero.2 (hl l)
    have hleg : O.count (.inl l, false) = ls.count l := by
      rw [hO, Multiset.count_map_eq_count' (fun k => ((.inl k : ℕ ⊕ E), false)) _
        (fun _ _ e => by simpa using e) l, Multiset.coe_count]
    simpa [leg, hzero (leg l) (.inr rfl), hmem, hleg] using this

lemma Simple.of_paired (hb : 0 < b) (h : Paired (outerVertex (List.range b) ::ₘ G)) (hn : (allPorts G).Nodup)
    (hl : ∀ l, (.inl l, false) ∉ allPorts G) : Simple b G := by
  refine ⟨hb, hn, fun hd he => by rwa [← Multiset.count_pos, (paired_counts h).1 _ he, Multiset.count_pos],
    @fun l s => ?_⟩
  cases s
  · simp [hl]
  · rw [← Multiset.count_pos, (paired_counts h).2 hl, List.count_pos_iff]; simp

lemma nx_spec (hS : Simple b G) (hv : v ∈ G) :
    v.rotate 1 = v.map (nx G) ∧
    ∀ {φ : Port (ℕ ⊕ E) → ZMod 2}, (∃ a, Turns φ a v a) ↔ ∀ d ∈ v, φ (nx G d) = φ (mate d) := by
  have hnd : v.Nodup := by
    obtain ⟨G', rfl⟩ := Multiset.exists_cons_of_mem hv
    exact Multiset.coe_nodup.1 (Multiset.nodup_add.1 (by simpa [allPorts_cons] using hS.2.1)).1
  have hrot : v.rotate 1 = v.map (nx G) := by
    have : LawfulBEq (ℕ ⊕ E) :=
      { rfl := fun {a} => by cases a <;> simp [BEq.beq, Sum.instBEq.beq]
        eq_of_beq := fun {a b} h => by cases a <;> cases b <;> simp_all [BEq.beq, Sum.instBEq.beq] }
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hi : i < v.length := by simpa using hi₁
    have hm : (i + 1) % v.length < v.length := Nat.mod_lt _ (by omega)
    simp [nx, vx_eq hS hv (List.getElem_mem hi), hnd.idxOf_getElem i hi, hm]
  have hturns : ∀ (φ : Port (ℕ ⊕ E) → ZMod 2) (d₀ x : Port (ℕ ⊕ E)) (t : List (Port (ℕ ⊕ E))),
      Turns φ (φ (mate x)) t (φ d₀) ↔ ∀ p ∈ (x :: t).zip (t ++ [d₀]), φ p.2 = φ (mate p.1) := by
    intro φ d₀ x t
    induction t generalizing x with
    | nil => simp [Turns, eq_comm]
    | cons y t ih => simp [Turns, ih]
  refine ⟨hrot, fun {φ} => ?_⟩
  cases v with
  | nil => simp [Turns]
  | cons d₀ t =>
    simp only [Turns, exists_eq_left', hturns]
    rw [show t ++ [d₀] = (d₀ :: t).map (nx G) by simpa using hrot,
      ← List.map_prod_left_eq_zip, List.forall_mem_map]

lemma forall_corners (hS : Simple b G) (hv : v ∈ G) {R : Port (ℕ ⊕ E) × Port (ℕ ⊕ E) → Prop} :
    (∀ p ∈ corners v, R p) ↔ ∀ d ∈ v, R (d, nx G d) := by
  rw [corners, (nx_spec hS hv).1, ← List.map_prod_left_eq_zip, List.forall_mem_map]

lemma sum_nx (hS : Simple b G) (hv : v ∈ G) (φ : Port (ℕ ⊕ E) → ZMod 2) :
    (v.map fun d => φ d + φ (nx G d)).sum = 0 := by
  have := ((v.rotate_perm 1).map φ).sum_eq
  rw [(nx_spec hS hv).1, List.map_map] at this
  rw [List.sum_map_add, CharTwo.add_eq_zero]; exact this.symm

@[ext] structure Mark where
  depth : ℕ
  up : Bool
  time : ℕ
  height : ℕ
  seen : ℕ

variable {μ : Port (ℕ ⊕ E) → Mark}

abbrev Down (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop :=
  Edged d ∧ (μ (mate d)).depth < (μ d).depth

def TreeAt (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop :=
  (∀ d ∈ v, ∀ d' ∈ v, (μ d).depth = (μ d').depth) ∧
  (leg 0 ∈ v → (μ (leg 0)).depth = 0) ∧
  (∀ d ∈ v, Edged d → (μ d).depth ≤ (μ (mate d)).depth + 1) ∧
  (∀ (i : ℕ) (hi : i < v.length),
    (μ v[i]).up ↔ Down μ v[i] ∧ ∀ (j : ℕ) (hj : j < i), ¬ Down μ v[j]) ∧
  (leg 0 ∈ v ∨ ∃ d ∈ v, (μ d).up)

def Branch (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ((μ d).up ∨ (μ (mate d)).up)

def Chord (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ¬ Branch μ d

def cross (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := if Branch μ d then mate d else d

def after (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := nx G (cross μ d)

@[simp] lemma branch_mate : Branch μ (mate d) ↔ Branch μ d := by simp [Branch, or_comm]

@[simp] lemma cross_cross : cross μ (cross μ d) = d := by by_cases h : Branch μ d <;> simp [cross, h]

lemma map_cross (h : ∀ d, Edged d → (allPorts G).count (mate d) = (allPorts G).count d) :
    (allPorts G).map (cross μ) = allPorts G := by
  ext d
  conv_lhs => rw [← cross_cross (μ := μ) (d := d)]
  rw [Multiset.count_map_eq_count' _ _ (Function.Involutive.injective fun _ => cross_cross), cross]
  split_ifs with hb
  exacts [h d hb.1, rfl]

lemma cross_mem (hS : Simple b G) (hd : d ∈ allPorts G) : cross μ d ∈ allPorts G := by
  unfold cross; split_ifs with h
  exacts [hS.2.2.1 hd h.1, hd]

lemma map_after (hS : Simple b G) (μ : Port (ℕ ⊕ E) → Mark) : (allPorts G).map (after G μ) = allPorts G := by
  have hnx : (allPorts G).map (nx G) = allPorts G := by
    rw [allPorts, Multiset.map_bind]
    exact Multiset.bind_congr fun v hv => by simpa [← (nx_spec hS hv).1] using v.rotate_perm 1
  rw [show after G μ = nx G ∘ cross μ from rfl, ← Multiset.map_map, map_cross, hnx]
  intro d he
  have : mate d ∈ allPorts G ↔ d ∈ allPorts G := ⟨fun h => by simpa using hS.2.2.1 h he, (hS.2.2.1 · he)⟩
  simp only [Multiset.count_eq_of_nodup hS.2.1, this]

lemma of_up (hT : ∀ v ∈ G, TreeAt μ v) (hd : d ∈ allPorts G) (hu : (μ d).up) : Down μ d := by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  exact (((hT v hv).2.2.2.1 i hi).1 hu).1

lemma tree_descend (hS : Simple b G) (hT : ∀ v ∈ G, TreeAt μ v) {p : Port (ℕ ⊕ E) → Prop}
    (h0 : p (leg 0)) (h1 : ∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, p d → p d')
    (h2 : ∀ d ∈ allPorts G, (μ d).up → p (mate d) → p d) : ∀ d ∈ allPorts G, p d := by
  intro d hd
  induction hn : (μ d).depth using Nat.strong_induction_on generalizing d with
  | h n ih =>
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
    rcases (hT v hv).2.2.2.2 with hleg | ⟨u, huv, hu⟩
    · exact h1 v hv _ hleg _ hdv h0
    · have hu_mem := mem_ports hv huv
      have ⟨he, hlt⟩ := of_up hT hu_mem hu
      rw [(hT v hv).1 _ huv _ hdv, hn] at hlt
      exact h1 v hv _ huv _ hdv (h2 u hu_mem hu (ih _ hlt _ (hS.2.2.1 hu_mem he) rfl))

lemma tree_linked (hS : Simple b G) (hT : ∀ v ∈ G, TreeAt μ v) : Linked G := by
  refine ⟨fun v hv h => by simpa [h] using (hT v hv).2.2.2.2, fun c hc d hd d' hd' h => ?_⟩
  have := tree_descend hS hT (p := fun d => c d.1 ↔ c (.inl 0)) Iff.rfl
    (fun v hv d hd d' hd' h => Iff.trans ⟨hc v hv d' hd' d hd, hc v hv d hd d' hd'⟩ h) fun _ _ _ h => h
  exact (this d' hd').2 ((this d hd).1 h)

lemma tree_acyclic (hS : Simple b G) (hT : ∀ v ∈ G, TreeAt μ v) (g : Port (ℕ ⊕ E) → ZMod 2)
    (h0 : ∀ d ∈ allPorts G, ¬ Branch μ d → g d = 0) (h1 : ∀ d, Branch μ d → g (mate d) = g d)
    (h2 : ∀ v ∈ G, (v.map g).sum = 0) : ∀ d ∈ allPorts G, g d = 0 := by
  let M := (allPorts G).toFinset.sup fun d => (μ d).depth
  have hle : ∀ d ∈ allPorts G, (μ d).depth ≤ M := fun d hd =>
    Finset.le_sup (f := fun d => (μ d).depth) (Multiset.mem_toFinset.2 hd)
  have hup : ∀ c ∈ allPorts G, (μ c).up → g c = 0 := by
    intro c hc hu
    induction hn : M - (μ c).depth using Nat.strong_induction_on generalizing c with
    | h n ih =>
      obtain ⟨v, hv, hcv⟩ := mem_allPorts.1 hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hcv
      have huniq : ∀ j : Fin v.length, j.1 ≠ i → g v[j.1] = 0 := by
        intro ⟨j, hj⟩ hji
        have hd := mem_ports hv (List.getElem_mem hj)
        by_cases hB : Branch μ v[j]
        · have hnu : ¬ (μ v[j]).up := fun huj => by
            have hi' := ((hT v hv).2.2.2.1 i hi).1 hu
            have hj' := ((hT v hv).2.2.2.1 j hj).1 huj
            rcases lt_or_gt_of_ne hji with hlt | hlt
            · exact hi'.2 j hlt hj'.1
            · exact hj'.2 i hlt hi'.1
          have hmu : (μ (mate v[j])).up := hB.2.resolve_left hnu
          have hm := hS.2.2.1 hd hB.1
          have hlt := (of_up hT hm hmu).2
          rw [mate_mate, ← (hT v hv).1 _ hcv _ (List.getElem_mem hj)] at hlt
          have hle_m := hle _ hm
          rw [← h1 _ hB]
          exact ih _ (by omega) _ hm hmu rfl
        · exact h0 _ hd hB
      have hsum : (v.map g).sum = ∑ j : Fin v.length, g v[j.1] := by
        conv_lhs => rw [← List.ofFn_getElem (xs := v)]
        simp [List.map_ofFn, List.sum_ofFn]
      have h0v := h2 v hv
      rw [hsum, Finset.sum_eq_single ⟨i, hi⟩
        (fun j _ hne => huniq j (by simpa [Fin.ext_iff] using hne)) (by simp)] at h0v
      exact h0v
  intro d hd
  by_cases hB : Branch μ d
  · rcases hB.2 with hu | hmu
    · exact hup d hd hu
    · rw [← h1 d hB]
      exact hup _ (hS.2.2.1 hd hB.1) hmu
  · exact h0 d hd hB

lemma tree_reach (hS : Simple b G) (hT : ∀ v ∈ G, TreeAt μ v) :
    ∀ d ∈ allPorts G, ∃ k, (after G μ)^[k] (leg 0) = d := by
  let R : Port (ℕ ⊕ E) → Prop := fun d => ∃ k, (after G μ)^[k] (leg 0) = d
  have hmem : ∀ {d}, d ∈ allPorts G → after G μ d ∈ allPorts G := fun {d} hd => by
    rw [← map_after hS μ]; exact Multiset.mem_map_of_mem _ hd
  have hinj : ∀ x ∈ allPorts G, ∀ y ∈ allPorts G, after G μ x = after G μ y → x = y :=
    (Multiset.nodup_map_iff_inj_on hS.2.1).1 (by rw [map_after hS μ]; exact hS.2.1)
  have hR_step : ∀ {d}, R d → R (after G μ d) := fun ⟨k, hk⟩ =>
    ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have hR_after : ∀ d ∈ allPorts G, R (after G μ d) ↔ R d := by
    let T := (allPorts G).toFinset.filter R
    have hsub : T.image (after G μ) ⊆ T := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp only [T, Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
      exact ⟨hmem hx.1, hR_step hx.2⟩
    have heq : T.image (after G μ) = T :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injOn fun x hx y hy =>
          hinj x (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hx).1)
            y (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hy).1)])
    intro d hd
    refine ⟨fun h => ?_, hR_step⟩
    have : after G μ d ∈ T.image (after G μ) := by
      rw [heq]; simp [T, hmem hd, h]
    obtain ⟨x, hx, hxd⟩ := Finset.mem_image.1 this
    simp only [T, Finset.mem_filter, Multiset.mem_toFinset] at hx
    rw [← hinj x hx.1 d hd hxd]
    exact hx.2
  let φ : Port (ℕ ⊕ E) → ZMod 2 := fun d => if R d then 1 else 0
  have hφ_after : ∀ d ∈ allPorts G, φ (after G μ d) = φ d := fun d hd => by
    simp [φ, hR_after d hd]
  have hφ_nx_cross : ∀ d ∈ allPorts G, φ (nx G d) = φ (cross μ d) := fun d hd => by
    simpa [after] using hφ_after (cross μ d) (cross_mem hS hd)
  have hφ_cross : ∀ d ∈ allPorts G, φ (cross μ d) = φ d := by
    have hg := tree_acyclic hS hT (fun d => φ d + φ (cross μ d))
      (fun d _ hnb => by simp [cross, hnb, CharTwo.add_self_eq_zero])
      (fun d hb => by simp [cross, hb, add_comm])
      (fun v hv => by
        rw [List.map_congr_left fun d hd => by rw [← hφ_nx_cross d (mem_ports hv hd)]]
        exact sum_nx hS hv φ)
    intro d hd
    exact (CharTwo.add_eq_zero.1 (hg d hd)).symm
  have hφ_one : ∀ d ∈ allPorts G, φ d = 1 := by
    refine tree_descend hS hT (by simp [φ, R]; exact ⟨0, rfl⟩)
      (fun v hv d hd d' hd' h1 => ?_)
      (fun d hd hu hm => ?_)
    · have h0 : ∀ (i : ℕ) (hi : i < v.length), φ v[i] = φ (v[0]'(by omega)) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have hrot : (v.rotate 1)[i]'(by simpa using Nat.lt_of_succ_lt hi) =
              (v.map (nx G))[i]'(by simpa using Nat.lt_of_succ_lt hi) := by
            simp only [(nx_spec hS hv).1]
          simp [List.getElem_rotate, Nat.mod_eq_of_lt hi] at hrot
          have hmem_i := mem_ports hv (List.getElem_mem (Nat.lt_of_succ_lt hi))
          rw [hrot, hφ_nx_cross _ hmem_i, hφ_cross _ hmem_i, ih (Nat.lt_of_succ_lt hi)]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd'
      rw [h0 j hj, ← h0 i hi, h1]
    · have hb : Branch μ d := ⟨(of_up hT hd hu).1, .inl hu⟩
      have := hφ_cross d hd
      simp [cross, hb] at this
      rw [← this, hm]
  intro d hd
  simpa [φ] using hφ_one d hd

def IsTour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop :=
  (μ (leg 0)).time = 0 ∧
  ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → (μ (after G μ d)).time = (μ d).time + 1

lemma tour_walk (hS : Simple b G) (hτ : IsTour b G μ) {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0))
    (h1 : ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → p d → p (after G μ d)) : ∀ d ∈ allPorts G, p d := by
  intro d hd
  induction hn : (μ d).time using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hleg : d = leg 0
    · exact hleg ▸ h0
    · rw [← map_after hS μ, Multiset.mem_map] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      have hlt : (μ c).time < n := by
        rw [← hn, hτ.2 c hc hleg]
        exact Nat.lt_succ_self _
      exact h1 c hc hleg (ih _ hlt c hc rfl)

lemma time_inj (hS : Simple b G) (hτ : IsTour b G μ) (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G)
    (h : (μ d).time = (μ d').time) : d = d' := by
  have := tour_walk hS hτ (p := fun d => (after G μ)^[(μ d).time] (leg 0) = d) (by simp [hτ.1])
    fun d hd hn ih => by rw [hτ.2 d hd hn, Function.iterate_succ_apply', ih]
  rw [← this d hd, h, this d' hd']

lemma time_last (hS : Simple b G) (hτ : IsTour b G μ) (hd : d ∈ allPorts G) (h : after G μ d = leg 0) :
    ∀ c ∈ allPorts G, (μ c).time ≤ (μ d).time := by
  refine tour_walk hS hτ (by simp [hτ.1]) fun c hc hn ih => ?_
  rw [hτ.2 c hc hn]
  exact lt_of_le_of_ne ih fun e => hn (by rwa [time_inj hS hτ hc hd e])

def opened (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset (Port (ℕ ⊕ E)) :=
  (allPorts G).toFinset.filter fun d => Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time

def passed (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset ℕ := (range b).filter fun l => (μ (leg l)).time < t

def rise (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : ℤ :=
  if Chord μ d then if (μ d).time < (μ (mate d)).time then 1 else -1 else 0

@[simp] lemma mem_opened {t : ℕ} :
    d ∈ opened G μ t ↔ d ∈ allPorts G ∧ Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time := by
  simp [opened]

@[simp] lemma mem_passed {t l : ℕ} : l ∈ passed b μ t ↔ l < b ∧ (μ (leg l)).time < t := by
  simp [passed]

def Nested (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop :=
  (∀ d ∈ allPorts G, Chord μ d → (μ d).time < (μ (mate d)).time →
    opened G μ (μ (mate d)).time = insert d (opened G μ (μ d).time)) ∧
  (∀ l < b, opened G μ (μ (leg l)).time = ∅) ∧
  (∀ l < b, passed b μ (μ (leg l)).time = range l)

def colour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (g : ℕ ⊕ E → ZMod 2) (d : Port (ℕ ⊕ E)) : ZMod 2 :=
  ∑ c ∈ opened G μ (μ d).time, g c.1 + ∑ l ∈ passed b μ (μ d).time, g (.inl l)

lemma sum_opened_after (hS : Simple b G) (hτ : IsTour b G μ) {A : Type} [AddCommGroup A]
    (g : ℕ ⊕ E → A) (hd : d ∈ allPorts G) :
    ∑ c ∈ opened G μ (μ (after G μ d)).time, g c.1 =
      ∑ c ∈ opened G μ (μ d).time, g c.1 + rise μ d • g d.1 := by
  have hstep : opened G μ (μ (after G μ d)).time = opened G μ ((μ d).time + 1) := by
    by_cases hleg : after G μ d = leg 0
    · rw [hleg, hτ.1]
      ext c
      simp only [mem_opened, Nat.not_lt_zero, false_and, and_false, false_iff, not_and]
      intro hc hch _ hle
      have := time_last hS hτ hd hleg (mate c) (hS.2.2.1 hc hch.1)
      omega
    · rw [hτ.2 d hd hleg]
  have hsub1 : ∀ c ∈ opened G μ ((μ d).time + 1), c = d ∨ c ∈ opened G μ (μ d).time := by
    intro c hc
    rw [mem_opened] at hc ⊢
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hc.2.2.1) with hlt | heq
    · exact .inr ⟨hc.1, hc.2.1, hlt, by omega⟩
    · exact .inl (time_inj hS hτ hc.1 hd heq)
  have hsub2 : ∀ c ∈ opened G μ (μ d).time, c = mate d ∨ c ∈ opened G μ ((μ d).time + 1) := by
    intro c hc
    rw [mem_opened] at hc ⊢
    rcases Nat.lt_or_eq_of_le hc.2.2.2 with hlt | heq
    · exact .inr ⟨hc.1, hc.2.1, by omega, by omega⟩
    · exact .inl (by rw [← mate_mate c, time_inj hS hτ (hS.2.2.1 hc.1 hc.2.1.1) hd heq.symm])
  have hd_mem : d ∈ opened G μ ((μ d).time + 1) ↔ Chord μ d ∧ (μ d).time < (μ (mate d)).time := by
    simp [mem_opened, hd, Nat.succ_le_iff]
  have hm_mem : mate d ∈ opened G μ (μ d).time ↔ Chord μ d ∧ (μ (mate d)).time < (μ d).time := by
    simp only [mem_opened, mate_mate, le_refl, and_true, Chord, Edged, mate_fst, branch_mate]
    exact ⟨fun ⟨_, hch, hlt⟩ => ⟨hch, hlt⟩, fun ⟨hch, hlt⟩ => ⟨hS.2.2.1 hd hch.1, hch, hlt⟩⟩
  rw [hstep, rise]
  by_cases hch : Chord μ d
  · by_cases hlt : (μ d).time < (μ (mate d)).time
    · have hmd : mate d ∉ opened G μ (μ d).time := fun h => lt_asymm hlt (hm_mem.1 h).2
      have hset : opened G μ ((μ d).time + 1) = insert d (opened G μ (μ d).time) := by
        ext c
        rw [Finset.mem_insert]
        exact ⟨hsub1 c, fun h => h.elim (fun e => e ▸ hd_mem.2 ⟨hch, hlt⟩)
          fun hc => (hsub2 c hc).resolve_left fun e => hmd (e ▸ hc)⟩
      rw [hset, Finset.sum_insert (by simp [mem_opened]), if_pos hch, if_pos hlt, one_zsmul, add_comm]
    · have hgt : (μ (mate d)).time < (μ d).time := by
        have hne : (μ (mate d)).time ≠ (μ d).time := fun h =>
          mate_ne d (time_inj hS hτ (hS.2.2.1 hd hch.1) hd h)
        omega
      have hd' : d ∉ opened G μ ((μ d).time + 1) := fun h => hlt (hd_mem.1 h).2
      have hset : opened G μ (μ d).time = insert (mate d) (opened G μ ((μ d).time + 1)) := by
        ext c
        rw [Finset.mem_insert]
        exact ⟨hsub2 c, fun h => h.elim (fun e => e ▸ hm_mem.2 ⟨hch, hgt⟩)
          fun hc => (hsub1 c hc).resolve_left fun e => hd' (e ▸ hc)⟩
      rw [hset, Finset.sum_insert (by simp [mem_opened]), if_pos hch, if_neg hlt,
        neg_one_zsmul, mate_fst, add_comm (g d.1), add_neg_cancel_right]
  · have hd' : d ∉ opened G μ ((μ d).time + 1) := fun h => hch (hd_mem.1 h).1
    have hmd : mate d ∉ opened G μ (μ d).time := fun h => hch (hm_mem.1 h).1
    have hset : opened G μ ((μ d).time + 1) = opened G μ (μ d).time := by
      ext c
      exact ⟨fun hc => (hsub1 c hc).resolve_left fun e => hd' (e ▸ hc),
        fun hc => (hsub2 c hc).resolve_left fun e => hmd (e ▸ hc)⟩
    rw [hset, if_neg hch, zero_zsmul, add_zero]

lemma passed_and_colour (hS : Simple b G) (hτ : IsTour b G μ) :
    (∀ {α : Type} (F : Finset ℕ → α), F (range b) = F ∅ → ∀ d ∈ allPorts G,
      F (passed b μ (μ (after G μ d)).time) = F (passed b μ ((μ d).time + 1))) ∧
    (∀ d ∈ allPorts G, Edged d → passed b μ ((μ d).time + 1) = passed b μ (μ d).time) ∧
    (∀ l < b, passed b μ ((μ (leg l)).time + 1) = insert l (passed b μ (μ (leg l)).time)) ∧
    (∀ {g : ℕ ⊕ E → ZMod 2}, ∑ l ∈ range b, g (.inl l) = 0 → ∀ d ∈ allPorts G,
      colour b G μ g (after G μ d) = colour b G μ g d + if Branch μ d then 0 else g d.1) := by
  have h1 : ∀ {α : Type} (F : Finset ℕ → α), F (range b) = F ∅ → ∀ d ∈ allPorts G,
      F (passed b μ (μ (after G μ d)).time) = F (passed b μ ((μ d).time + 1)) := by
    intro α F hF d hd
    by_cases h : after G μ d = leg 0
    · have h0 : passed b μ (μ (after G μ d)).time = ∅ := by simp [h, hτ.1, Finset.ext_iff]
      have hrb : passed b μ ((μ d).time + 1) = range b := by
        ext l
        simp only [mem_passed, mem_range, and_iff_left_iff_imp]
        intro hl
        exact Nat.lt_succ_of_le (time_last hS hτ hd h _ (hS.2.2.2.2 ⟨rfl, hl⟩))
      rw [h0, hrb, hF]
    · rw [hτ.2 d hd h]
  have h2 : ∀ d ∈ allPorts G, Edged d → passed b μ ((μ d).time + 1) = passed b μ (μ d).time := by
    intro d hd he
    ext l
    simp only [mem_passed, Nat.lt_succ_iff, le_iff_lt_or_eq]
    refine and_congr_right fun hl => or_iff_left fun ht => ?_
    have := time_inj hS hτ (hS.2.2.2.2 ⟨rfl, hl⟩) hd ht
    simp [← this, Edged] at he
  have h3 : ∀ l < b, passed b μ ((μ (leg l)).time + 1) = insert l (passed b μ (μ (leg l)).time) := by
    intro l hl
    ext k
    simp only [mem_passed, mem_insert, Nat.lt_succ_iff, le_iff_lt_or_eq]
    constructor
    · rintro ⟨hk, hlt | heq⟩
      · exact .inr ⟨hk, hlt⟩
      · left
        have := time_inj hS hτ (hS.2.2.2.2 ⟨rfl, hk⟩) (hS.2.2.2.2 ⟨rfl, hl⟩) heq
        simpa [leg] using this
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨hl, .inr rfl⟩
      · exact ⟨hk, .inl hlt⟩
  refine ⟨h1, h2, h3, fun {g} hg d hd => ?_⟩
  simp only [colour]
  rw [sum_opened_after hS hτ g hd, h1 (fun s => ∑ l ∈ s, g (.inl l)) (by simpa using hg) d hd]
  by_cases he : Edged d
  · rw [h2 d hd he]
    by_cases hB : Branch μ d
    · simp [rise, Chord, hB]
    · have hC : Chord μ d := ⟨he, hB⟩
      have hr : rise μ d • g d.1 = g d.1 := by
        simp only [rise, if_pos hC]
        split_ifs <;> simp [CharTwo.neg_eq]
      rw [if_neg hB, hr]
      ring
  · obtain ⟨l, hl, rfl⟩ := eq_leg hS hd he
    rw [h3 l hl, Finset.sum_insert (by simp)]
    simp [rise, Chord, Branch, Edged]
    ring

theorem plane_of_nested (hS : Simple b G) (hT : ∀ v ∈ G, TreeAt μ v) (hτ : IsTour b G μ)
    (hN : Nested b G μ) (f : ℕ ⊕ E → ZMod 2) (hf : IsCycle (outerVertex (List.range b) ::ₘ G) f) :
    IsBoundary (outerVertex (List.range b) ::ₘ G) f := by
  have hfO : ∑ l ∈ range b, f (.inl l) = 0 := by
    have hO := hf.even (outerVertex (List.range b)) (Multiset.mem_cons_self ..)
    rw [outerVertex, List.map_map, List.map_reverse, List.sum_reverse] at hO
    simpa [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Function.comp_def] using hO
  let φ : Port (ℕ ⊕ E) → ZMod 2
    | (.inl l, false) => colour b G μ f (leg l) + f (.inl l)
    | d => colour b G μ f d
  have hφ_mem : ∀ d ∈ allPorts G, φ d = colour b G μ f d := by
    rintro ⟨l | e, _ | _⟩ hd
    · exact False.elim (by simpa using (hS.2.2.2.1 hd).1)
    all_goals rfl
  have hcol_after := (passed_and_colour hS hτ).2.2.2 hfO
  have hchord : ∀ c ∈ allPorts G, Chord μ c → (μ c).time < (μ (mate c)).time →
      f c.1 = colour b G μ f c + colour b G μ f (mate c) := by
    intro c hc hCc hlt
    have hpass : passed b μ (μ (mate c)).time = passed b μ (μ c).time := by
      ext l
      simp only [mem_passed, and_congr_right_iff]
      intro hl
      refine ⟨fun h1 => lt_of_not_ge fun hge => ?_, fun h1 => lt_trans h1 hlt⟩
      rcases eq_or_lt_of_le hge with heq | hlt'
      · simpa [time_inj hS hτ hc (hS.2.2.2.2 ⟨rfl, hl⟩) heq, Edged, leg] using hCc.1
      · have hmem : c ∈ opened G μ (μ (leg l)).time := mem_opened.2 ⟨hc, hCc, hlt', le_of_lt h1⟩
        simp [hN.2.1 l hl] at hmem
    have hnot : c ∉ opened G μ (μ c).time := by simp
    have hstep : colour b G μ f (mate c) = colour b G μ f c + f c.1 := by
      simp only [colour, hN.1 c hc hCc hlt, hpass, Finset.sum_insert hnot]
      abel
    rw [hstep, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hnb : ∀ d ∈ allPorts G, ¬ Branch μ d → f d.1 = φ d + φ (mate d) := by
    intro d hd hB
    by_cases he : Edged d
    · have hm : mate d ∈ allPorts G := hS.2.2.1 hd he
      have hne : (μ d).time ≠ (μ (mate d)).time :=
        fun h => mate_ne d (time_inj hS hτ hd hm h).symm
      rw [hφ_mem d hd, hφ_mem _ hm]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hchord d hd ⟨he, hB⟩ hlt
      · simpa [add_comm] using
          hchord (mate d) hm ⟨by simpa [Edged] using he, by simpa using hB⟩ (by simpa using hlt)
    · obtain ⟨l, _, rfl⟩ := eq_leg hS hd he
      simp [φ, leg, mate, ← add_assoc, CharTwo.add_self_eq_zero]
  have hnx : ∀ d ∈ allPorts G, φ (nx G d) = φ (mate d) := by
    intro d hd
    obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
    rw [hφ_mem _ (mem_ports hv (List.mem_rotate.1 ((nx_spec hS hv).1 ▸ List.mem_map_of_mem hdv)))]
    by_cases hB : Branch μ d
    · have hm : mate d ∈ allPorts G := hS.2.2.1 hd hB.1
      have ha : after G μ (mate d) = nx G d := by simp [after, cross, hB]
      rw [← ha, hcol_after _ hm, if_pos (branch_mate.2 hB), add_zero, hφ_mem _ hm]
    · have ha : after G μ d = nx G d := by simp [after, cross, hB]
      rw [← ha, hcol_after d hd, if_neg hB, ← hφ_mem d hd, hnb d hd hB,
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hedge : ∀ d ∈ allPorts G, f d.1 = φ d + φ (mate d) := fun d hd =>
    CharTwo.add_eq_zero.1 (tree_acyclic hS hT (fun d => f d.1 + (φ d + φ (mate d)))
      (fun d hd hB => by rw [hnb d hd hB, CharTwo.add_self_eq_zero])
      (fun d _ => by simp only [mate_fst, mate_mate]; rw [add_comm (φ (mate d))])
      (fun v hv => by
        rw [List.sum_map_add, hf.even v (Multiset.mem_cons_of_mem hv), zero_add,
          List.map_congr_left fun d hd => by rw [← hnx d (mem_ports hv hd)]]
        exact sum_nx hS hv φ) d hd)
  refine ⟨φ, fun d hd => ?_, fun v hv => ?_⟩
  · rcases Multiset.mem_add.1 (allPorts_cons .. ▸ hd) with hd | hd
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hd)
      simp only [φ, leg, mate, Bool.not_false]
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    · exact hedge d hd
  · rcases Multiset.mem_cons.1 hv with rfl | hv
    · have houter : ∀ k ≤ b,
          Turns φ (∑ i ∈ range k, f (.inl i)) (outerVertex (List.range k)) 0 := by
        intro k hk
        induction k with
        | zero => simp [outerVertex, Turns]
        | succ k ih =>
          have hleg : colour b G μ f (leg k) = ∑ i ∈ range k, f (.inl i) := by
            rw [colour, hN.2.1 k hk, hN.2.2 k hk, Finset.sum_empty, zero_add]
          rw [show outerVertex (List.range (k + 1)) = (.inl k, false) :: outerVertex (List.range k) by
            simp [outerVertex, List.range_succ]]
          exact ⟨by simp [φ, hleg, Finset.sum_range_succ],
            by simpa [φ, mate, leg, hleg] using ih (Nat.le_of_lt hk)⟩
      exact ⟨0, hfO ▸ houter b le_rfl⟩
    · exact (nx_spec hS hv).2.2 fun d hd => hnx d (mem_ports hv hd)

theorem nested_of_plane (hS : Simple b G) (hτ : IsTour b G μ)
    (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f → IsBoundary (outerVertex (List.range b) ::ₘ G) f) :
    Nested b G μ := by
  sorry

end GaussianFoundations.Seed.PlanarityCertificateLabels
