import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d d' c : Port (ℕ ⊕ E)}
variable {v v' : List (Port (ℕ ⊕ E))} {ls : List ℕ}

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

lemma paired_counts (h : Paired (outerVertex ls ::ₘ G)) :
    (∀ d, Edged d → (allPorts G).count (mate d) = (allPorts G).count d) ∧
    ((∀ l, (.inl l, false) ∉ allPorts G) → ∀ l, (allPorts G).count (leg l) = ls.count l) := by
  let O : Multiset (Port (ℕ ⊕ E)) := outerVertex (E := E) ls
  have hcnt (p : Port (ℕ ⊕ E)) : O.count (mate p) + (allPorts G).count (mate p) =
      O.count p + (allPorts G).count p := by
    have hp := congrArg (Multiset.count (mate p)) h
    rw [Multiset.count_map_eq_count' _ _ mate_injective, allPorts_cons,
      Multiset.count_add, Multiset.count_add] at hp
    exact hp.symm
  have hzero (p : Port (ℕ ⊕ E)) (hp : p.1.isRight ∨ p.2 = true) : O.count p = 0 :=
    Multiset.count_eq_zero.2 fun hm => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hm)
      simp at hp
  refine ⟨fun d hd => by simpa [hzero (mate d) (.inl hd), hzero d (.inl hd)] using hcnt d, fun hl l => ?_⟩
  have hleg : O.count (.inl l, false) = ls.count l := by
    simpa [O, outerVertex, ← Multiset.map_coe] using
      Multiset.count_map_eq_count' (fun k => ((.inl k : ℕ ⊕ E), false)) (ls.reverse : Multiset ℕ)
        (fun _ _ e => by simpa using e) l
  simpa [leg, hzero (leg l) (.inr rfl), Multiset.count_eq_zero.2 (hl l), hleg] using hcnt (.inl l, false)

lemma Simple.of_paired (hb : 0 < b) (h : Paired (outerVertex (List.range b) ::ₘ G))
    (hn : (allPorts G).Nodup) (hl : ∀ l, (.inl l, false) ∉ allPorts G) : Simple b G :=
  ⟨hb, hn, fun hd he => by rwa [← Multiset.count_pos, (paired_counts h).1 _ he, Multiset.count_pos],
    @fun l s => match s with
      | false => by simp [hl]
      | true => by simp [← Multiset.count_pos, (paired_counts h).2 hl, -List.count_range, List.count_pos_iff]⟩

section
variable (hS : Simple b G)
include hS

lemma Simple.leg_mem {l : ℕ} (hl : l < b) : leg l ∈ allPorts G := hS.2.2.2.2 ⟨rfl, hl⟩

lemma vx_eq (hv : v ∈ G) (hd : d ∈ v) : vx G d = v :=
  have h := vx_spec (mem_ports hv hd)
  vertex_unique (Multiset.nodup_iff_count_le_one.1 hS.2.1 d) hv h.1 hd h.2

lemma eq_leg (hd : d ∈ allPorts G) (he : ¬ Edged d) : ∃ l < b, d = leg l := by
  obtain ⟨l | e, s⟩ := d
  · obtain ⟨rfl, h⟩ := hS.2.2.2.1 hd
    exact ⟨l, h, rfl⟩
  · exact absurd rfl he

lemma nx_spec (hv : v ∈ G) :
    v.rotate 1 = v.map (nx G) ∧
    ∀ {φ : Port (ℕ ⊕ E) → ZMod 2}, (∃ a, Turns φ a v a) ↔ ∀ d ∈ v, φ (nx G d) = φ (mate d) := by
  have hnd : v.Nodup := (Multiset.nodup_bind.1 hS.2.1).1 v hv
  have : LawfulBEq (ℕ ⊕ E) :=
    { rfl := fun {a} => by cases a <;> simp [BEq.beq, Sum.instBEq.beq]
      eq_of_beq := fun {a b} h => by cases a <;> cases b <;> simp_all [BEq.beq, Sum.instBEq.beq] }
  have hrot : v.rotate 1 = v.map (nx G) := List.ext_getElem (by simp) fun i hi _ => by
    rw [List.length_rotate] at hi
    simp [nx, vx_eq hS hv (List.getElem_mem hi), hnd.idxOf_getElem i hi, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)]
  have hturns (φ : Port (ℕ ⊕ E) → ZMod 2) (a c : ZMod 2) (u : List (Port (ℕ ⊕ E))) :
      Turns φ a u c ↔ u.map φ ++ [c] = a :: u.map fun d => φ (mate d) := by
    induction u generalizing a <;> simp [Turns, eq_comm, *]
  refine ⟨hrot, fun {φ} => ?_⟩
  rw [← List.map_inj_left, ← Function.comp_def φ (nx G), ← List.map_map, ← hrot]
  cases v <;> simp [Turns, hturns]

lemma forall_corners (hv : v ∈ G) {R : Port (ℕ ⊕ E) × Port (ℕ ⊕ E) → Prop} :
    (∀ p ∈ corners v, R p) ↔ ∀ d ∈ v, R (d, nx G d) := by
  rw [corners, (nx_spec hS hv).1, ← List.map_prod_left_eq_zip, List.forall_mem_map]

lemma sum_nx (hv : v ∈ G) (φ : Port (ℕ ⊕ E) → ZMod 2) : (v.map fun d => φ d + φ (nx G d)).sum = 0 := by
  rw [List.sum_map_add, CharTwo.add_eq_zero, ← Function.comp_def φ (nx G), ← List.map_map, ← (nx_spec hS hv).1]
  exact ((v.rotate_perm 1).map φ).sum_eq.symm

end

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

def Branch (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop :=
  Edged d ∧ ((μ d).up ∨ (μ (mate d)).up)

def Chord (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ¬ Branch μ d

def cross (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := if Branch μ d then mate d else d

def after (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := nx G (cross μ d)

@[simp] lemma branch_mate : Branch μ (mate d) ↔ Branch μ d := by simp [Branch, or_comm]
@[simp] lemma chord_mate : Chord μ (mate d) ↔ Chord μ d := by simp [Chord, Edged]
@[simp] lemma cross_cross : cross μ (cross μ d) = d := by by_cases h : Branch μ d <;> simp [cross, h]
@[simp] lemma after_cross : after G μ (cross μ d) = nx G d := by simp [after]

lemma map_cross (h : ∀ d, Edged d → (allPorts G).count (mate d) = (allPorts G).count d) :
    (allPorts G).map (cross μ) = allPorts G := by
  ext d
  conv_lhs => rw [← cross_cross (μ := μ) (d := d)]
  rw [Multiset.count_map_eq_count' _ _ (Function.Involutive.injective fun _ => cross_cross), cross]
  split_ifs with hb
  exacts [h d hb.1, rfl]

lemma of_up (hT : ∀ v ∈ G, TreeAt μ v) (hd : d ∈ allPorts G) (hu : (μ d).up) : Down μ d := by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  exact (((hT v hv).2.2.2.1 i hi).1 hu).1

def IsTour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop :=
  (μ (leg 0)).time = 0 ∧
  ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → (μ (after G μ d)).time = (μ d).time + 1

def opened (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset (Port (ℕ ⊕ E)) :=
  (allPorts G).toFinset.filter fun d => Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time

def passed (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset ℕ :=
  (range b).filter fun l => (μ (leg l)).time < t

def rise (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : ℤ :=
  if Chord μ d then if (μ d).time < (μ (mate d)).time then 1 else -1 else 0

@[simp] lemma mem_opened {t : ℕ} :
    d ∈ opened G μ t ↔ d ∈ allPorts G ∧ Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time := by
  simp [opened]

@[simp] lemma mem_passed {t l : ℕ} : l ∈ passed b μ t ↔ l < b ∧ (μ (leg l)).time < t := by simp [passed]

def Nested (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop :=
  (∀ d ∈ allPorts G, Chord μ d → (μ d).time < (μ (mate d)).time →
    opened G μ (μ (mate d)).time = insert d (opened G μ (μ d).time)) ∧
  (∀ l < b, opened G μ (μ (leg l)).time = ∅) ∧
  (∀ l < b, passed b μ (μ (leg l)).time = range l)

def colour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (g : ℕ ⊕ E → ZMod 2)
    (d : Port (ℕ ⊕ E)) : ZMod 2 :=
  ∑ c ∈ opened G μ (μ d).time, g c.1 + ∑ l ∈ passed b μ (μ d).time, g (.inl l)

private lemma outerVertex_succ (n : ℕ) :
    outerVertex (E := E) (List.range (n + 1)) = (.inl n, false) :: outerVertex (List.range n) := by
  simp [outerVertex, List.range_succ]

private lemma sum_outerVertex (f : ℕ ⊕ E → ZMod 2) :
    ∀ n, ((outerVertex (E := E) (List.range n)).map fun d => f d.1).sum = ∑ l ∈ range n, f (.inl l)
  | 0 => rfl
  | n + 1 => by
    rw [outerVertex_succ, List.map_cons, List.sum_cons, sum_outerVertex f n, sum_range_succ, add_comm]

section
variable (hS : Simple b G)
include hS

lemma cross_mem (hd : d ∈ allPorts G) : cross μ d ∈ allPorts G :=
  if h : Branch μ d then by simpa [cross, h] using hS.2.2.1 hd h.1 else by simp [cross, h, hd]

lemma map_after (μ : Port (ℕ ⊕ E) → Mark) : (allPorts G).map (after G μ) = allPorts G := by
  have hnx : (allPorts G).map (nx G) = allPorts G := by
    rw [allPorts, Multiset.map_bind]
    exact Multiset.bind_congr fun v hv => by simpa [← (nx_spec hS hv).1] using v.rotate_perm 1
  rw [show after G μ = nx G ∘ cross μ from rfl, ← Multiset.map_map, map_cross, hnx]
  intro d he
  have : mate d ∈ allPorts G ↔ d ∈ allPorts G :=
    ⟨fun h => by simpa using hS.2.2.1 h he, (hS.2.2.1 · he)⟩
  simp only [Multiset.count_eq_of_nodup hS.2.1, this]

lemma after_mem (hd : d ∈ allPorts G) : after G μ d ∈ allPorts G :=
  map_after hS μ ▸ Multiset.mem_map_of_mem (after G μ) hd

lemma after_surj (μ) (hd : d ∈ allPorts G) : ∃ c ∈ allPorts G, after G μ c = d := by
  rwa [← map_after hS μ, Multiset.mem_map] at hd

lemma after_inj (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G) : after G μ d = after G μ d' → d = d' :=
  Multiset.inj_on_of_nodup_map (by rw [map_after hS μ]; exact hS.2.1) _ hd _ hd'

section
variable (hT : ∀ v ∈ G, TreeAt μ v)
include hT

lemma tree_descend {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0))
    (h1 : ∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, p d → p d')
    (h2 : ∀ d ∈ allPorts G, (μ d).up → p (mate d) → p d) : ∀ d ∈ allPorts G, p d := fun d hd => by
  induction hn : (μ d).depth using Nat.strong_induction_on generalizing d with | h n ih =>
  obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
  rcases (hT v hv).2.2.2.2 with hleg | ⟨u, huv, hu⟩
  · exact h1 v hv _ hleg _ hdv h0
  · have ⟨he, hlt⟩ := of_up hT (mem_ports hv huv) hu
    rw [(hT v hv).1 _ huv _ hdv, hn] at hlt
    exact h1 v hv _ huv _ hdv (h2 u (mem_ports hv huv) hu (ih _ hlt _ (hS.2.2.1 (mem_ports hv huv) he) rfl))

lemma tree_linked : Linked G := by
  refine ⟨fun v hv h => by simpa [h] using (hT v hv).2.2.2.2, fun c hc d hd d' hd' h => ?_⟩
  have := tree_descend hS hT (p := fun d => c d.1 ↔ c (.inl 0)) Iff.rfl
    (fun v hv d hd d' hd' h => Iff.trans ⟨hc v hv d' hd' d hd, hc v hv d hd d' hd'⟩ h) fun _ _ _ h => h
  exact (this d' hd').2 ((this d hd).1 h)

lemma tree_acyclic (g : Port (ℕ ⊕ E) → ZMod 2) (h0 : ∀ d ∈ allPorts G, ¬ Branch μ d → g d = 0)
    (h1 : ∀ d, Branch μ d → g (mate d) = g d) (h2 : ∀ v ∈ G, (v.map g).sum = 0) :
    ∀ d ∈ allPorts G, g d = 0 := by
  by_contra! hne
  obtain ⟨d, hd, hmax⟩ := ((allPorts G).toFinset.filter (g · ≠ 0)).exists_max_image
    (fun d => (μ d).depth) (by obtain ⟨d, h⟩ := hne; exact ⟨d, by simpa using h⟩)
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd hmax
  obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd.1
  have hup (c) (hc : c ∈ v) (hgc : g c ≠ 0) : (μ c).up := by
    have hb : Branch μ c := by_contra fun h => hgc (h0 c (mem_ports hv hc) h)
    refine hb.2.resolve_right fun hu => ?_
    have hcm := hS.2.2.1 (mem_ports hv hc) hb.1
    have hlt := (hT v hv).1 c hc d hdv ▸ mate_mate c ▸ (of_up hT hcm hu).2
    exact not_le_of_gt hlt (hmax _ ⟨hcm, by rwa [h1 c hb]⟩)
  refine hd.2 ?_
  rw [← h2 v hv, ← List.sum_toFinset _ ((Multiset.nodup_bind.1 hS.2.1).1 v hv),
    Finset.sum_eq_single_of_mem d (by simpa)]
  intro c hc hne
  by_contra hgc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hc)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hdv
  have hi' := ((hT v hv).2.2.2.1 i hi).1 (hup _ (List.getElem_mem hi) hgc)
  have hj' := ((hT v hv).2.2.2.1 j hj).1 (hup _ (List.getElem_mem hj) hd.2)
  rcases lt_or_gt_of_ne (show i ≠ j from by rintro rfl; exact hne rfl) with hlt | hlt
  exacts [hj'.2 i hlt hi'.1, hi'.2 j hlt hj'.1]

lemma tree_reach : ∀ d ∈ allPorts G, ∃ k, (after G μ)^[k] (leg 0) = d := by
  let O := (allPorts G).toFinset.filter fun d => ∃ k, (after G μ)^[k] (leg 0) = d
  have hO (d) : d ∈ O ↔ d ∈ allPorts G ∧ ∃ k, (after G μ)^[k] (leg 0) = d := by simp [O]
  have hfwd (d) (h : d ∈ O) : after G μ d ∈ O := by
    obtain ⟨hd, k, rfl⟩ := (hO d).1 h
    exact (hO _).2 ⟨after_mem hS hd, k + 1, Function.iterate_succ_apply' ..⟩
  have hafter {a} (ha : a ∈ allPorts G) : after G μ a ∈ O ↔ a ∈ O :=
    ⟨fun h => by
      obtain ⟨c, hc, e⟩ := Finset.surjOn_of_injOn_of_card_le (s := O) (t := O) (after G μ) hfwd
        (fun a ha c hc => after_inj hS ((hO a).1 ha).1 ((hO c).1 hc).1) le_rfl h
      rwa [← after_inj hS ((hO c).1 hc).1 ha e], hfwd _⟩
  let χ (d) : ZMod 2 := if d ∈ O then 1 else 0
  have hχ := tree_acyclic hS hT (fun d => χ d + χ (cross μ d))
    (fun d _ h => by simp [cross, h, CharTwo.add_self_eq_zero])
    (fun d h => by simp [cross, h, add_comm]) fun v hv => by
      rw [← sum_nx hS hv χ]
      exact congrArg _ (List.map_congr_left fun d hd => by
        simp only [χ, ← after_cross (μ := μ), hafter (cross_mem hS (mem_ports hv hd))])
  have hsame (d) (hd : d ∈ allPorts G) : cross μ d ∈ O ↔ d ∈ O := by
    by_cases h : d ∈ O <;> simpa [χ, h] using CharTwo.add_eq_zero.1 (hχ d hd)
  refine fun d hd => ((hO d).1 (tree_descend hS hT (p := (· ∈ O))
    ((hO _).2 ⟨hS.leg_mem hS.1, 0, rfl⟩) ?_ ?_ d hd)).2
  · intro v hv d hd d' hd' hdo
    have hstep (i) (hi : i < v.length) : v[i] ∈ O ↔ v[0]'(by omega) ∈ O := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hlt := Nat.lt_of_succ_lt hi
        have hrot : v[i + 1] = nx G v[i] := by
          have e : (v.rotate 1)[i]'(by simpa) = (v.map (nx G))[i]'(by simpa) := by simp [(nx_spec hS hv).1]
          simpa [List.getElem_rotate, Nat.mod_eq_of_lt hi] using e
        rw [hrot, ← after_cross (μ := μ), hafter (cross_mem hS (mem_ports hv (List.getElem_mem hlt))),
          hsame _ (mem_ports hv (List.getElem_mem hlt)), ih hlt]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd'
    exact (hstep j hj).2 ((hstep i hi).1 hdo)
  · exact fun d hd hu h => by rwa [← hsame d hd, cross, if_pos ⟨(of_up hT hd hu).1, .inl hu⟩]

end

section
variable (hτ : IsTour b G μ)
include hτ

lemma tour_walk {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0))
    (h1 : ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → p d → p (after G μ d)) :
    ∀ d ∈ allPorts G, p d := fun d hd => by
  induction hn : (μ d).time using Nat.strong_induction_on generalizing d with | h n ih =>
  by_cases hleg : d = leg 0
  · exact hleg ▸ h0
  · obtain ⟨c, hc, rfl⟩ := after_surj hS μ hd
    exact h1 c hc hleg (ih _ (by rw [← hn, hτ.2 c hc hleg]; omega) c hc rfl)

lemma time_inj (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G) (h : (μ d).time = (μ d').time) : d = d' := by
  have := tour_walk hS hτ (p := fun d => (after G μ)^[(μ d).time] (leg 0) = d) (by simp [hτ.1])
    fun d hd hn ih => by rw [hτ.2 d hd hn, Function.iterate_succ_apply', ih]
  rw [← this d hd, h, this d' hd']

lemma time_last (hd : d ∈ allPorts G) (h : after G μ d = leg 0) :
    ∀ c ∈ allPorts G, (μ c).time ≤ (μ d).time :=
  tour_walk hS hτ (by simp [hτ.1]) fun c hc hn ih =>
    hτ.2 c hc hn ▸ lt_of_le_of_ne ih fun e => hn (by rwa [time_inj hS hτ hc hd e])

lemma sum_opened_after {A : Type} [AddCommGroup A] (g : ℕ ⊕ E → A) (hd : d ∈ allPorts G) :
    ∑ c ∈ opened G μ (μ (after G μ d)).time, g c.1 =
      ∑ c ∈ opened G μ (μ d).time, g c.1 + rise μ d • g d.1 := by
  have hstep : opened G μ (μ (after G μ d)).time = opened G μ ((μ d).time + 1) := by
    by_cases h : after G μ d = leg 0
    · rw [h, hτ.1, show opened G μ 0 = ∅ by simp [opened], eq_comm, eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨hcG, hch, _, hle⟩ := mem_opened.1 hc
      exact not_lt_of_ge (time_last hS hτ hd h _ (hS.2.2.1 hcG hch.1)) hle
    · rw [hτ.2 d hd h]
  have herase : (opened G μ ((μ d).time + 1)).erase d = (opened G μ (μ d).time).erase (mate d) := by
    ext c
    by_cases h1 : c = d
    · simp [h1]
    by_cases h2 : c = mate d
    · simp [h2]
    simp only [mem_erase, ne_eq, h1, h2, not_false_eq_true, true_and, mem_opened]
    refine and_congr_right fun hc => and_congr_right fun hh => ?_
    have := mt (time_inj hS hτ hc hd) h1
    have := mt (time_inj hS hτ (hS.2.2.1 hc hh.1) hd) fun e => h2 (by simp [← e])
    omega
  have hsplit (s : Finset (Port (ℕ ⊕ E))) (a : Port (ℕ ⊕ E)) :
      ∑ c ∈ s, g c.1 = ∑ c ∈ s.erase a, g c.1 + if a ∈ s then g a.1 else 0 := by
    by_cases h : a ∈ s <;> simp [sum_erase_eq_sub, erase_eq_of_notMem, h]
  rw [hstep, hsplit (opened G μ ((μ d).time + 1)) d, hsplit (opened G μ (μ d).time) (mate d),
    herase, mate_fst, add_assoc]
  congr 1
  by_cases hc : Chord μ d
  · have hne := mt (time_inj hS hτ (hS.2.2.1 hd hc.1) hd) (mate_ne d)
    by_cases hl : (μ d).time < (μ (mate d)).time
    · simp [rise, hd, hc, hl, hl.not_gt]
    · simp [rise, hS.2.2.1 hd hc.1, hc, hl, lt_of_le_of_ne (not_lt.1 hl) hne]
  · simp [rise, hc]

lemma passed_and_colour :
    (∀ {α : Type} (F : Finset ℕ → α), F (range b) = F ∅ → ∀ d ∈ allPorts G,
      F (passed b μ (μ (after G μ d)).time) = F (passed b μ ((μ d).time + 1))) ∧
    (∀ d ∈ allPorts G, Edged d → passed b μ ((μ d).time + 1) = passed b μ (μ d).time) ∧
    (∀ l < b, passed b μ ((μ (leg l)).time + 1) = insert l (passed b μ (μ (leg l)).time)) ∧
    (∀ {g : ℕ ⊕ E → ZMod 2}, ∑ l ∈ range b, g (.inl l) = 0 → ∀ d ∈ allPorts G,
      colour b G μ g (after G μ d) = colour b G μ g d + if Branch μ d then 0 else g d.1) := by
  have h1 {α : Type} (F : Finset ℕ → α) (hF : F (range b) = F ∅) (d) (hd : d ∈ allPorts G) :
      F (passed b μ (μ (after G μ d)).time) = F (passed b μ ((μ d).time + 1)) := by
    by_cases h : after G μ d = leg 0
    · rw [h, hτ.1, show passed b μ 0 = ∅ by simp [passed], ← hF, passed, filter_true_of_mem]
      exact fun l hl => Nat.lt_succ_of_le (time_last hS hτ hd h _ (hS.leg_mem (mem_range.1 hl)))
    · rw [hτ.2 d hd h]
  have hpsucc (d) (hd : d ∈ allPorts G) (l) (hne : leg l ≠ d) :
      l ∈ passed b μ ((μ d).time + 1) ↔ l ∈ passed b μ (μ d).time := by
    simp only [mem_passed]
    refine and_congr_right fun hl => ?_
    have := mt (time_inj hS hτ (d := leg l) (hS.leg_mem hl) hd) hne
    omega
  have h2 (d) (hd : d ∈ allPorts G) (he : Edged d) :
      passed b μ ((μ d).time + 1) = passed b μ (μ d).time :=
    ext fun l => hpsucc d hd l (by rintro rfl; simp [Edged] at he)
  have h3 (l) (hl : l < b) :
      passed b μ ((μ (leg l)).time + 1) = insert l (passed b μ (μ (leg l)).time) :=
    ext fun k => if h : k = l then by simp [h, hl]
      else by simp [h, hpsucc _ (hS.leg_mem hl) k (by simpa [leg])]
  refine ⟨h1, h2, h3, fun {g} hg d hd => ?_⟩
  rw [colour, colour, sum_opened_after hS hτ g hd,
    h1 (fun s => ∑ l ∈ s, g (.inl l)) (by simpa using hg) d hd]
  by_cases he : Edged d
  · rw [h2 d hd he]
    by_cases hb : Branch μ d <;> simp [rise, Chord, he, hb, add_right_comm]
  · obtain ⟨l, hl, rfl⟩ := eq_leg hS hd he
    rw [h3 l hl, sum_insert (by simp)]
    simp [rise, Chord, Branch, Edged]
    ring

private lemma colour_nx {g : ℕ ⊕ E → ZMod 2} (hg : ∑ l ∈ range b, g (.inl l) = 0)
    (hd : d ∈ allPorts G) : colour b G μ g (nx G d) =
      if Branch μ d then colour b G μ g (mate d) else colour b G μ g d + g d.1 := by
  have := after_cross (μ := μ) ▸ (passed_and_colour hS hτ).2.2.2 hg (cross μ d) (cross_mem hS hd)
  by_cases hb : Branch μ d <;> simpa [cross, hb] using this

theorem plane_of_nested (hT : ∀ v ∈ G, TreeAt μ v) (hN : Nested b G μ) (f : ℕ ⊕ E → ZMod 2)
    (hf : IsCycle (outerVertex (List.range b) ::ₘ G) f) :
    IsBoundary (outerVertex (List.range b) ::ₘ G) f := by
  have hfO : ∑ l ∈ range b, f (.inl l) = 0 :=
    (sum_outerVertex f b).symm.trans (hf.even _ (Multiset.mem_cons_self ..))
  let φ (d : Port (ℕ ⊕ E)) : ZMod 2 :=
    if d ∈ allPorts G then colour b G μ f d else colour b G μ f (mate d) + f d.1
  have hφ_in {d} (hd : d ∈ allPorts G) : φ d = colour b G μ f d := if_pos hd
  have hφ_out (l : ℕ) : φ (.inl l, false) = colour b G μ f (leg l) + f (.inl l) :=
    if_neg (by simp [hS.2.2.2])
  have hchord {c} (hc : c ∈ allPorts G) (hCc : Chord μ c) (hlt : (μ c).time < (μ (mate c)).time) :
      colour b G μ f (mate c) = colour b G μ f c + f c.1 := by
    have hpass : passed b μ (μ (mate c)).time = passed b μ (μ c).time := filter_congr fun l hl => by
      have hlb := mem_range.1 hl
      have hnot : c ∉ opened G μ (μ (leg l)).time := by simp [hN.2.1 l hlb]
      have := mt (time_inj hS hτ (d := leg l) (hS.leg_mem hlb) hc) (by rintro rfl; simp [Chord, Edged] at hCc)
      simp only [mem_opened, hc, hCc, true_and] at hnot
      omega
    rw [colour, colour, hpass, hN.1 c hc hCc hlt, sum_insert (by simp)]
    ring
  have hnb {d} (hd : d ∈ allPorts G) (hB : ¬ Branch μ d) : φ (mate d) = φ d + f d.1 := by
    rw [hφ_in hd]
    by_cases he : Edged d
    · have hm := hS.2.2.1 hd he
      rw [hφ_in hm]
      rcases lt_or_gt_of_ne (mt (time_inj hS hτ hm hd) (mate_ne d)) with hlt | hlt
      · simpa [CharTwo.add_cancel_right] using
          congrArg (· + f d.1) (hchord hm (chord_mate.2 ⟨he, hB⟩) (by simpa using hlt)).symm
      · exact hchord hd ⟨he, hB⟩ hlt
    · obtain ⟨l, _, rfl⟩ := eq_leg hS hd he
      exact hφ_out l
  have hnx {d} (hd : d ∈ allPorts G) : φ (nx G d) = φ (mate d) := by
    rw [hφ_in (after_cross (μ := μ) ▸ after_mem hS (cross_mem hS (μ := μ) hd)), colour_nx hS hτ hfO hd]
    split_ifs with hB
    · exact (hφ_in (hS.2.2.1 hd hB.1)).symm
    · rw [hnb hd hB, hφ_in hd]
  have hedge := tree_acyclic hS hT (fun d => f d.1 + (φ d + φ (mate d)))
    (fun d hd hB => by rw [hnb hd hB, CharTwo.add_cancel_left, CharTwo.add_self_eq_zero])
    (fun d _ => by simp [add_comm]) fun v hv => by
      rw [List.sum_map_add, hf.even v (Multiset.mem_cons_of_mem hv), zero_add, ← sum_nx hS hv φ]
      exact congrArg _ (List.map_congr_left fun d hd => by rw [hnx (mem_ports hv hd)])
  simp only [CharTwo.add_eq_zero] at hedge
  refine ⟨φ, fun d hd => ?_, Multiset.forall_mem_cons.2 ⟨⟨0, ?_⟩,
    fun v hv => (nx_spec hS hv).2.2 fun d hd => hnx (mem_ports hv hd)⟩⟩
  · rcases Multiset.mem_add.1 (allPorts_cons .. ▸ hd) with hd | hd
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hd)
      exact (hedge (leg l) (hS.leg_mem (by simpa using hl))).trans (add_comm ..)
    · exact hedge d hd
  · have hO (k) (hk : k ≤ b) : Turns φ (∑ i ∈ range k, f (.inl i)) (outerVertex (List.range k)) 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hl : colour b G μ f (leg k) = ∑ i ∈ range k, f (.inl i) := by
          simp [colour, hN.2.1 k hk, hN.2.2 k hk]
        exact outerVertex_succ k ▸ ⟨by rw [hφ_out, hl, sum_range_succ],
          by simpa [hφ_in (hS.leg_mem hk), hl] using ih (by omega)⟩
    simpa [hfO] using hO b le_rfl

private lemma colour_of_plane
    (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f →
      IsBoundary (outerVertex (List.range b) ::ₘ G) f)
    (g : ℕ ⊕ E → ZMod 2) (hg : ∑ l ∈ range b, g (.inl l) = 0) :
    (∀ d ∈ allPorts G, Chord μ d → colour b G μ g (mate d) = colour b G μ g d + g d.1) ∧
    (∀ l < b, colour b G μ g (leg l) = ∑ k ∈ range l, g (.inl k)) := by
  have htr (d) (hd : d ∈ allPorts G) : (d.1, true) ∈ allPorts G := by
    obtain ⟨l | e, _ | _⟩ := d
    exacts [absurd (hS.2.2.2.1 hd).1 (by simp), hd, hS.2.2.1 hd rfl, hd]
  let f (e : ℕ ⊕ E) : ZMod 2 :=
    if (e, true) ∈ allPorts G then
      if Branch μ (e, true) then colour b G μ g (e, true) + colour b G μ g (e, false) else g e
    else 0
  have hf1 {d} (hd : d ∈ allPorts G) :
      f d.1 = if Branch μ d then colour b G μ g d + colour b G μ g (mate d) else g d.1 := by
    obtain ⟨e, _ | _⟩ := d <;> simp [f, htr _ hd, Branch, Edged, or_comm, add_comm]
  have hf : IsCycle (outerVertex (List.range b) ::ₘ G) f := by
    refine ⟨Multiset.forall_mem_cons.2 ⟨?_, fun v hv => ?_⟩, fun d hd => if_neg fun h => hd ?_⟩
    · rw [sum_outerVertex, ← hg]
      exact sum_congr rfl fun l hl => by simpa [Branch, Edged] using hf1 (hS.leg_mem (mem_range.1 hl))
    · rw [← sum_nx hS hv (colour b G μ g)]
      refine congrArg _ (List.map_congr_left fun d hd => ?_)
      rw [hf1 (mem_ports hv hd), colour_nx hS hτ hg (mem_ports hv hd)]
      split_ifs <;> simp [CharTwo.add_cancel_left]
    · rw [allPorts_cons, Multiset.mem_add]
      obtain ⟨l | e, _ | _⟩ := d
      exacts [.inl (by simp [outerVertex, (hS.2.2.2.1 h).2]), .inr h, .inr (hS.2.2.1 h rfl), .inr h]
  obtain ⟨φ, hbd, hturns⟩ := hp f hf
  obtain ⟨⟨a, ha⟩, hturns⟩ := Multiset.forall_mem_cons.1 hturns
  have hnb {d} (hd : d ∈ allPorts G) (hB : ¬ Branch μ d) : φ (mate d) = φ d + g d.1 := by
    have := hbd d (allPorts_cons .. ▸ Multiset.mem_add.2 (.inr hd))
    rw [hf1 hd, if_neg hB] at this
    rw [this, CharTwo.add_cancel_left]
  have hφ : ∀ d ∈ allPorts G, colour b G μ g d = φ d - φ (leg 0) :=
    tour_walk hS hτ (by simp [colour, opened, passed, hτ.1]) fun d hd _ ih => by
      obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (cross_mem hS (μ := μ) hd)
      rw [(passed_and_colour hS hτ).2.2.2 hg d hd, ih, after,
        (nx_spec hS hv).2.1 (hturns v hv) _ hc, cross]
      split_ifs with hB
      · simp
      · rw [hnb hd hB]; ring
  have hturn (n) : ∀ a c, Turns φ a (outerVertex (List.range n)) c →
      ∀ l, l + 1 < n → φ (leg (l + 1)) = φ (mate (leg l)) :=
    Nat.rec (by simp) (fun n ih a c ht l hl => by
      rw [outerVertex_succ] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hlt | rfl
      · exact ih _ _ ht.2 l hlt
      · exact (outerVertex_succ l ▸ ht.2).1.symm) n
  refine ⟨fun d hd hc => by rw [hφ d hd, hφ _ (hS.2.2.1 hd hc.1), hnb hd hc.2]; ring, fun l hl => ?_⟩
  rw [hφ (leg l) (hS.leg_mem hl)]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [hturn b _ _ ha l hl, hnb (hS.leg_mem (by omega)) (by simp [Branch, Edged]),
      sum_range_succ, ← ih (by omega)]
    ring

theorem nested_of_plane
    (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f →
      IsBoundary (outerVertex (List.range b) ::ₘ G) f) : Nested b G μ := by
  have hone (c t) (hc : c ∈ opened G μ t) :
      (∀ d ∈ allPorts G, Chord μ d → d.1 ≠ c.1 →
        (c ∈ opened G μ (μ (mate d)).time ↔ c ∈ opened G μ (μ d).time)) ∧
      ∀ l < b, c ∉ opened G μ (μ (leg l)).time := by
    obtain ⟨_, hch, h1, h2⟩ := mem_opened.1 hc
    have hl (l : ℕ) : (Sum.inl l : ℕ ⊕ E) ≠ c.1 := fun e => by simpa [Edged, ← e] using hch.1
    have heq (d) : colour b G μ (fun e => if e = c.1 then 1 else 0) d =
        if c ∈ opened G μ (μ d).time then 1 else 0 := by
      simp only [colour, hl, ite_false, sum_const_zero, add_zero]
      rw [← sum_ite_eq' _ c fun _ => (1 : ZMod 2)]
      refine sum_congr rfl fun x hx => if_congr
        ⟨fun h => (eq_or_mate h).resolve_right fun e => by rw [e, mem_opened, mate_mate] at hx; omega,
          (· ▸ rfl)⟩ rfl rfl
    obtain ⟨hce, hcl⟩ := colour_of_plane hS hτ hp (fun e => if e = c.1 then 1 else 0) (by simp [hl])
    simp only [heq] at hce hcl
    refine ⟨fun d hd hdch hne => ?_, fun l h => by simpa [hl] using hcl l h⟩
    have := hce d hd hdch
    by_cases p : c ∈ opened G μ (μ d).time <;> simpa [hne, p] using this
  have hclosed (l) (hl : l < b) : opened G μ (μ (leg l)).time = ∅ :=
    eq_empty_of_forall_notMem fun c hc => (hone c _ hc).2 l hl hc
  refine ⟨fun d hd hch hlt => ext fun c => ?_, hclosed, fun l hl => ext fun k => ?_⟩
  · by_cases h : c = d
    · simp [h, hd, hch, hlt]
    have htest (t) (hc : c ∈ opened G μ t) := (hone c t hc).1 d hd hch fun e => by
      obtain rfl := (eq_or_mate e.symm).resolve_left h
      rw [mem_opened, mate_mate] at hc
      omega
    simp only [mem_insert, h, false_or]
    exact ⟨fun hc => (htest _ hc).1 hc, fun hc => (htest _ hc).2 hc⟩
  · rcases eq_or_ne l 0 with rfl | hl0
    · simp [hτ.1]
    have h0 : 0 ∈ passed b μ (μ (leg l)).time := mem_passed.2 ⟨hS.1, hτ.1.symm ▸ Nat.pos_of_ne_zero fun e =>
      hl0 (by simpa [leg] using time_inj hS hτ (hS.leg_mem hl) (hS.leg_mem hS.1) (e.trans hτ.1.symm))⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [h0]; omega
    by_cases hk : k < b
    · have := (colour_of_plane hS hτ hp
        (fun e => (if e = .inl k then 1 else 0) - if e = .inl 0 then 1 else 0)
        (by simp [hk, hS.1])).2 l hl
      simp [colour, hclosed l hl, h0, Nat.pos_of_ne_zero hl0] at this
      by_cases p : k < l <;> simpa [p] using this
    · simp [hk]; omega

end
end

end GaussianFoundations.Seed.PlanarityCertificateLabels
