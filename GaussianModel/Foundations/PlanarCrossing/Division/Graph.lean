import GaussianModel.Foundations.PlanarCrossing.Division.Defs

open Finset Classical

namespace GaussianFoundations.Seed.Division

/-! ### Surface wiring -/

section Wire

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

def Symm3 (G : Finset ℕ) (n : ℕ → ℕ → ℕ) : Prop :=
  (∀ v ∈ G, ∀ j < 3, n v j ∈ G) ∧
  ∀ F : ℕ → ℕ → ℕ, ∑ v ∈ G, ∑ j ∈ range 3, F v (n v j) = ∑ v ∈ G, ∑ j ∈ range 3, F (n v j) v

def Wire (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (n : ℕ → ℕ → ℕ) : Prop :=
  Symm3 G n ∧
  (∀ v ∈ G, ∀ j e b, (ports v)[j]? = some (.inr e, b) → (.inr e, !b) ∈ ports (n v j)) ∧
  ∀ v ∈ G, ∀ j, (∀ e b, (ports v)[j]? ≠ some (.inr e, b)) → n v j = v

lemma edge_mate {N : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ N)) {e : E} {b : Bool}
    (hd : (.inr e, b) ∈ allPorts N) : (.inr e, !b) ∈ allPorts N := by
  have hm : mate (.inr e, b) ∈ allPorts (outerVertex ls ::ₘ N) :=
    h ▸ Multiset.mem_map_of_mem _ (by simp [hd])
  simpa [outerVertex] using hm

lemma nodup_ports (h : OnSurface ports G ls γ) {v : ℕ} (hv : v ∈ G) : (ports v).Nodup :=
  (Multiset.nodup_bind.1 h.2.2.1).1 _ (Multiset.mem_map_of_mem _ hv)

lemma port_owner (h : OnSurface ports G ls γ) {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d}
    (du : d ∈ ports u) (dv : d ∈ ports v) : u = v := by
  by_contra ne
  have hnd := h.2.2.1
  rw [← Multiset.cons_erase (s := G.val) hv, Multiset.map_cons, allPorts_cons, Multiset.nodup_add] at hnd
  exact Multiset.disjoint_left.1 hnd.2.2 (Multiset.mem_coe.2 dv)
    (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ (mem_erase.2 ⟨ne, hu⟩), du⟩)

lemma wire_cases {n : ℕ → ℕ → ℕ} (hw : Wire ports G n) {v : ℕ} (hv : v ∈ G) (j : ℕ) :
    n v j = v ∨ ∃ e b, (ports v)[j]? = some (.inr e, b) ∧ (.inr e, !b) ∈ ports (n v j) := by
  by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
  · obtain ⟨e, b, he⟩ := ex
    exact .inr ⟨e, b, he, hw.2.1 v hv j e b he⟩
  · exact .inl (hw.2.2 v hv j ex)

theorem exists_wire (h : OnSurface ports G ls γ) : ∃ n, Wire ports G n := by
  have huniq : ∀ {p q : ℕ × ℕ} {d}, p.1 ∈ G → q.1 ∈ G →
      (ports p.1)[p.2]? = some d → (ports q.1)[q.2]? = some d → p = q := by
    rintro ⟨u, j⟩ ⟨v, k⟩ d hu hv hj hk
    obtain rfl : u = v := port_owner h hu hv (List.mem_of_getElem? hj) (List.mem_of_getElem? hk)
    rw [List.getElem?_eq_some_iff] at hj hk
    obtain ⟨hj, rfl⟩ := hj
    obtain ⟨hk, heq⟩ := hk
    exact Prod.ext rfl ((List.Nodup.getElem_inj_iff (nodup_ports h hu)).1 heq.symm)
  have hpair : ∀ p : ℕ × ℕ,
      (∃ e b, p.1 ∈ G ∧ (ports p.1)[p.2]? = some (.inr e, b)) →
      ∃ q : ℕ × ℕ, q.1 ∈ G ∧
        ∀ e b, (ports p.1)[p.2]? = some (.inr e, b) → (ports q.1)[q.2]? = some (.inr e, !b) := by
    rintro ⟨v, j⟩ ⟨e, b, hv, hj⟩
    have hm := edge_mate h.2.2.2.1
      (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hv, List.mem_of_getElem? hj⟩)
    obtain ⟨_, hu, hdu⟩ := mem_allPorts.1 hm
    obtain ⟨u, huG, rfl⟩ := Multiset.mem_map.1 hu
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hdu
    refine ⟨(u, k), huG, fun e' b' hj' => ?_⟩
    rw [hj] at hj'
    obtain ⟨rfl, rfl⟩ : e = e' ∧ b = b' := by simpa using hj'
    simp [hk, hget]
  let σ : ℕ × ℕ → ℕ × ℕ := fun p =>
    if hp : ∃ e b, p.1 ∈ G ∧ (ports p.1)[p.2]? = some (.inr e, b) then
      Classical.choose (hpair p hp)
    else p
  have hσ_edge : ∀ {p : ℕ × ℕ} {e b}, p.1 ∈ G → (ports p.1)[p.2]? = some (.inr e, b) →
      (σ p).1 ∈ G ∧ (ports (σ p).1)[(σ p).2]? = some (.inr e, !b) := by
    intro p e b hv hj
    have hp : ∃ e b, p.1 ∈ G ∧ (ports p.1)[p.2]? = some (.inr e, b) := ⟨e, b, hv, hj⟩
    have hspec := Classical.choose_spec (hpair p hp)
    rw [show σ p = Classical.choose (hpair p hp) from dif_pos hp]
    exact ⟨hspec.1, hspec.2 e b hj⟩
  have hσ_fix : ∀ {p : ℕ × ℕ}, ¬ (∃ e b, p.1 ∈ G ∧ (ports p.1)[p.2]? = some (.inr e, b)) →
      σ p = p := fun hpe => dif_neg hpe
  have hσ_mem : ∀ p ∈ G ×ˢ range 3, σ p ∈ G ×ˢ range 3 := by
    intro p hp
    by_cases hpe : ∃ e b, p.1 ∈ G ∧ (ports p.1)[p.2]? = some (.inr e, b)
    · obtain ⟨e, b, hv, hj⟩ := hpe
      obtain ⟨hu, hk⟩ := hσ_edge hv hj
      have hlt : (σ p).2 < (ports (σ p).1).length := (List.getElem?_eq_some_iff.1 hk).1
      exact mem_product.2 ⟨hu, mem_range.2 (lt_of_lt_of_le hlt (h.1 _ hu))⟩
    · exact (hσ_fix hpe).symm ▸ hp
  have hσ_inv : ∀ p, σ (σ p) = p := by
    intro p
    by_cases hpe : ∃ e b, p.1 ∈ G ∧ (ports p.1)[p.2]? = some (.inr e, b)
    · obtain ⟨e, b, hv, hj⟩ := hpe
      obtain ⟨hu, hk⟩ := hσ_edge hv hj
      obtain ⟨hw, hm⟩ := hσ_edge hu hk
      exact huniq hw hv (by simpa using hm) hj
    · rw [hσ_fix hpe, hσ_fix hpe]
  refine ⟨fun v j => (σ (v, j)).1,
    ⟨fun v hv j hj => (mem_product.1 (hσ_mem (v, j) (mem_product.2 ⟨hv, mem_range.2 hj⟩))).1,
      fun F => ?_⟩,
    fun v hv j e b hj => List.mem_of_getElem? (hσ_edge hv hj).2,
    fun v _ j hne => congrArg Prod.fst (hσ_fix fun ⟨e, b, _, hj⟩ => hne e b hj)⟩
  simp only [← Finset.sum_product']
  exact Finset.sum_bij (fun p _ => σ p) hσ_mem
    (fun _ _ _ _ heq => by simpa [hσ_inv] using congrArg σ heq)
    (fun p hp => ⟨σ p, hσ_mem p hp, hσ_inv p⟩)
    (fun p _ => by simp [hσ_inv])

end Wire

/-! ### Contraction rounds and rank histories -/

section Contraction

variable (G : Finset ℕ) (n : ℕ → ℕ → ℕ)

def link (c : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∑ v ∈ G, ∑ j ∈ range 3, if c v = A ∧ c (n v j) = B then 1 else 0

def classMass (g : ℕ) (c : ℕ → ℕ) (A : ℕ) : ℕ :=
  ∑ v ∈ G, if c v = A then 1 + g * ∑ j ∈ range 3, (if c (n v j) = A then 0 else 1) else 0

def rk (g N : ℕ) (c : ℕ → ℕ) (A : ℕ) : ℕ := classMass G n g c A * N + A

def cut (c : ℕ → ℕ) : ℕ :=
  ∑ v ∈ G, ∑ j ∈ range 3, if c (n v j) = c v then 0 else 1

def Conn (c : ℕ → ℕ) : Prop :=
  (∀ v ∈ G, c v ∈ G) ∧
  (∀ v ∈ G, c (c v) = c v) ∧
  ∀ P : ℕ → Prop, (∀ v ∈ G, ∀ j < 3, c (n v j) = c v → (P v ↔ P (n v j))) → ∀ v ∈ G, P v ↔ P (c v)

def Sparse (c : ℕ → ℕ) (γ : ℕ) : Prop :=
  ∀ T : Finset ℕ, ∑ A ∈ T, ∑ B ∈ T, (if A ≠ B ∧ 0 < link G n c A B then 1 else 0) ≤ 6 * (T.card + γ)

def IsMove (g N : ℕ) (c π : ℕ → ℕ) : Prop :=
  (∀ A ∈ G.image c, π A ∈ G.image c) ∧
  (∀ A ∈ G.image c, π (π A) = π A) ∧
  (∀ A ∈ G.image c, π A ≠ A → classMass G n g c A ≤ 12 * g * link G n c A (π A)) ∧
  (∀ A ∈ G.image c, rk G n g N c A ≤ rk G n g N c (π A)) ∧
  ∀ A ∈ G.image c, ∀ B ∈ G.image c, π B = B → classMass G n g c A ≤ 12 * g * link G n c A B →
    rk G n g N c B ≤ rk G n g N c (π A)

def Solves (p : Par) (r : ℕ → ℕ → ℕ) : Prop :=
  (∀ v ∈ G, r v 0 % 2 ^ p.a = v) ∧
  (∀ t < p.s, ∀ v ∈ G, Step (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t v) ∧
  ∀ v ∈ G, r v p.s < 2 ^ p.a

variable {G n} {g N : ℕ} {c π : ℕ → ℕ}

lemma link_comm (h : Symm3 G n) (c : ℕ → ℕ) (A B : ℕ) : link G n c A B = link G n c B A := by
  rw [link, h.2 fun u v => if c u = A ∧ c v = B then 1 else 0]
  simp only [link, and_comm]

lemma rk_mod {A : ℕ} (hA : A < N) : rk G n g N c A % N = A := by
  simp [rk, Nat.mod_eq_of_lt hA]

lemma sum_link (h : Symm3 G n) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ v ∈ G, ∑ j ∈ range 3, F (c v) (c (n v j)) =
      ∑ A ∈ G.image c, ∑ B ∈ G.image c, link G n c A B * F A B := by
  calc
    ∑ v ∈ G, ∑ j ∈ range 3, F (c v) (c (n v j))
      = ∑ v ∈ G, ∑ j ∈ range 3, ∑ A ∈ G.image c, ∑ B ∈ G.image c,
          if c v = A ∧ c (n v j) = B then F A B else 0 := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun j hj => ?_
        have hv' : c v ∈ G.image c := mem_image_of_mem c hv
        have hn' : c (n v j) ∈ G.image c := mem_image_of_mem c (h.1 v hv j (mem_range.1 hj))
        have hB : ∀ A, (∑ B ∈ G.image c, if c v = A ∧ c (n v j) = B then F A B else 0) =
            if c v = A then F A (c (n v j)) else 0 := fun A => by
          by_cases hA : c v = A <;> simp [hA, hn']
        simp [hB, hv']
    _ = ∑ v ∈ G, ∑ A ∈ G.image c, ∑ B ∈ G.image c, ∑ j ∈ range 3,
          if c v = A ∧ c (n v j) = B then F A B else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun A _ => sum_comm
    _ = ∑ A ∈ G.image c, ∑ B ∈ G.image c, ∑ v ∈ G, ∑ j ∈ range 3,
          if c v = A ∧ c (n v j) = B then F A B else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun A _ => sum_comm
    _ = ∑ A ∈ G.image c, ∑ B ∈ G.image c, link G n c A B * F A B := by
        simp only [link, sum_mul, ite_mul, one_mul, zero_mul]

lemma classMass_eq (h : Symm3 G n) (g : ℕ) (c : ℕ → ℕ) {A : ℕ} (hA : A ∈ G.image c) :
    classMass G n g c A =
      #{v ∈ G | c v = A} + g * ∑ B ∈ G.image c, if B = A then 0 else link G n c A B := by
  have h1 : ∀ v,
      (if c v = A then 1 + g * ∑ j ∈ range 3, (if c (n v j) = A then 0 else 1) else 0) =
      (if c v = A then 1 else 0) +
        g * ∑ j ∈ range 3, if c v = A ∧ c (n v j) ≠ A then 1 else 0 := fun v => by
    by_cases hv : c v = A <;> simp [hv, ite_not]
  rw [classMass]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter]
  congr 2
  symm
  have hlink : ∀ B, (if B = A then 0 else link G n c A B) =
      ∑ v ∈ G, ∑ j ∈ range 3,
        if c (n v j) = B then (if c v = A ∧ c (n v j) ≠ A then 1 else 0) else 0 := fun B => by
    rw [link]
    trans ∑ v ∈ G, ∑ j ∈ range 3, if B = A then 0 else if c v = A ∧ c (n v j) = B then 1 else 0
    · by_cases hB : B = A <;> simp [hB]
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
  simp_rw [hlink]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hmem : c (n v j) ∈ G.image c := mem_image_of_mem c (h.1 v hv j (mem_range.1 hj))
  simp [hmem]

lemma exists_move (hN : ∀ A ∈ G.image c, A < N) : ∃ π, IsMove G n g N c π := by
  let r := rk G n g N c
  let E (A B : ℕ) : Prop := classMass G n g c A ≤ 12 * g * link G n c A B
  have hker : ∀ S : Finset ℕ, ∃ F ⊆ S, ∀ A ∈ S, A ∈ F ↔ ∀ B ∈ F, E A B → r B ≤ r A := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, subset_rfl, by simp⟩
      · obtain ⟨x, hxS, hx⟩ := exists_min_image S r hne
        obtain ⟨F', hF'S, hF'⟩ := ih (S.erase x) (erase_ssubset hxS)
        by_cases hP : ∀ B ∈ F', E x B → r B ≤ r x
        · refine ⟨insert x F', insert_subset hxS (hF'S.trans (erase_subset x S)), fun A hA => ?_⟩
          by_cases hAx : A = x
          · subst hAx
            refine ⟨fun _ B hB hE => ?_, fun _ => mem_insert_self _ _⟩
            rcases mem_insert.1 hB with rfl | hB'
            · exact le_rfl
            · exact hP B hB' hE
          · rw [mem_insert, or_iff_right hAx, hF' A (mem_erase.2 ⟨hAx, hA⟩)]
            refine ⟨fun h B hB hE => ?_, fun h B hB => h B (mem_insert_of_mem hB)⟩
            rcases mem_insert.1 hB with rfl | hB'
            · exact hx A hA
            · exact h B hB' hE
        · refine ⟨F', hF'S.trans (erase_subset x S), fun A hA => ?_⟩
          by_cases hAx : A = x
          · subst hAx
            exact ⟨fun h => absurd (mem_erase.1 (hF'S h)).1 (not_not.2 rfl), fun h => absurd h hP⟩
          · exact hF' A (mem_erase.2 ⟨hAx, hA⟩)
  obtain ⟨F, hFS, hF⟩ := hker (G.image c)
  let D (A : ℕ) : Finset ℕ := insert A (F.filter fun B => r A < r B ∧ E A B)
  let π (A : ℕ) : ℕ := (exists_max_image (D A) r (insert_nonempty A _)).choose
  have hπ_mem : ∀ A, π A ∈ D A := fun A =>
    (exists_max_image (D A) r (insert_nonempty A _)).choose_spec.1
  have hπ_max : ∀ A, ∀ B ∈ D A, r B ≤ r (π A) := fun A =>
    (exists_max_image (D A) r (insert_nonempty A _)).choose_spec.2
  have hfix : ∀ A ∈ G.image c, π A = A ↔ A ∈ F := fun A hA => by
    constructor
    · intro hπA
      refine (hF A hA).2 fun B hBF hE => ?_
      by_contra hlt
      have := hπ_max A B (mem_insert_of_mem (mem_filter.2 ⟨hBF, by omega, hE⟩))
      rw [hπA] at this
      omega
    · intro hAF
      rcases mem_insert.1 (hπ_mem A) with h | h
      · exact h
      · obtain ⟨hBF, hlt, hE⟩ := mem_filter.1 h
        have := (hF A hA).1 hAF (π A) hBF hE
        omega
  refine ⟨π, fun A hA => ?_, fun A hA => ?_, fun A hA hne => ?_, fun A hA => ?_,
    fun A hA B hB hπB hE => ?_⟩
  · rcases mem_insert.1 (hπ_mem A) with h | h
    · exact h.symm ▸ hA
    · exact hFS (mem_filter.1 h).1
  · rcases mem_insert.1 (hπ_mem A) with h | h
    · rw [h, h]
    · exact (hfix (π A) (hFS (mem_filter.1 h).1)).2 (mem_filter.1 h).1
  · rcases mem_insert.1 (hπ_mem A) with h | h
    · exact absurd h hne
    · exact (mem_filter.1 h).2.2
  · exact hπ_max A A (mem_insert_self A _)
  · by_cases hlt : r A < r B
    · exact hπ_max A B (mem_insert_of_mem (mem_filter.2 ⟨(hfix B hB).1 hπB, hlt, hE⟩))
    · exact le_trans (le_of_not_gt hlt) (hπ_max A A (mem_insert_self A _))

lemma move_props (h : Symm3 G n) (hm : IsMove G n g N c π) (hN : ∀ A ∈ G.image c, A < N) :
    (Conn G n c → Conn G n (π ∘ c)) ∧
    (∀ B, classMass G n g (π ∘ c) B ≤ 13 * classMass G n g c B) ∧
    ∀ {t : ℕ} {r : ℕ → ℕ → ℕ}, (∀ v, r v t = rk G n g N c (c v)) →
      (∀ v ∈ G, r v (t + 1) % N = π (c v)) →
      ∀ v ∈ G, Step g N G r (fun v j => r (n v j)) t v := by
  obtain ⟨hπ_mem, hπ_idem, hπ_ne, hπ_le, hπ_max⟩ := hm
  have hpos : ∀ A ∈ G.image c, 1 ≤ classMass G n g c A := fun A hA => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
    rw [classMass]
    exact le_trans (by simp) (single_le_sum (fun _ _ => Nat.zero_le _) hv)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun P hP v hv => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := mem_image.1 (hπ_mem _ (mem_image_of_mem c hv))
      simpa [← hw'] using hc1 w hw
    · obtain ⟨w, hw, hw'⟩ := mem_image.1 (hπ_mem _ (mem_image_of_mem c hv))
      simp only [Function.comp_apply]
      rw [← hw', hc2 w hw, hw', hπ_idem _ (mem_image_of_mem c hv)]
    · have hPc : ∀ u ∈ G, P u ↔ P (c u) :=
        hc3 P fun u hu j hj heq => hP u hu j hj (by simp [heq])
      have hcv : c v ∈ G.image c := mem_image_of_mem c hv
      by_cases hfix : π (c v) = c v
      · simpa [hfix] using hPc v hv
      · have hlink : link G n c (c v) (π (c v)) ≠ 0 := fun h0 => by
          simpa [h0] using (hpos _ hcv).trans (hπ_ne _ hcv hfix)
        obtain ⟨u, hu, hju⟩ := exists_ne_zero_of_sum_ne_zero hlink
        obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hju
        obtain ⟨hcu, hcn⟩ := (ite_ne_right_iff.1 hne).1
        have hstep := hP u hu j (mem_range.1 hj) (by simp [hcu, hcn, hπ_idem _ hcv])
        have hnu := hPc _ (h.1 u hu j (mem_range.1 hj))
        have hu' := hPc u hu
        have hv' := hPc v hv
        simp only [Function.comp_apply, hcu, hcn] at hu' hnu ⊢
        tauto
  · intro B
    by_cases hB : B ∈ G.image (π ∘ c)
    swap
    · have : classMass G n g (π ∘ c) B = 0 :=
        sum_eq_zero fun v hv => if_neg fun heq => hB (mem_image.2 ⟨v, hv, heq⟩)
      omega
    obtain ⟨v₀, hv₀, hv₀B⟩ := mem_image.1 hB
    have hB_mem : B ∈ G.image c := hv₀B ▸ hπ_mem _ (mem_image_of_mem c hv₀)
    have hπB : π B = B := hv₀B ▸ hπ_idem _ (mem_image_of_mem c hv₀)
    calc classMass G n g (π ∘ c) B
        ≤ ∑ v ∈ G, ∑ A ∈ G.image c, if c v = A then
            (if π A = B then 1 + g * ∑ j ∈ range 3, (if c (n v j) = A then 0 else 1) else 0)
          else 0 := by
          refine sum_le_sum fun v hv => ?_
          simp only [sum_ite_eq, mem_image_of_mem c hv, ↓reduceIte, Function.comp_apply]
          split_ifs with hcv
          · gcongr with j _
            split_ifs <;> simp_all
          · exact le_rfl
      _ = ∑ A ∈ G.image c, if π A = B then classMass G n g c A else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun A _ => by by_cases hA : π A = B <;> simp [hA, classMass]
      _ ≤ ∑ A ∈ G.image c, ((if A = B then classMass G n g c B else 0) +
            12 * g * (if A = B then 0 else link G n c B A)) := by
          refine sum_le_sum fun A hA => ?_
          by_cases hAB : A = B
          · subst hAB; simp [hπB]
          · by_cases hπA : π A = B
            · simpa [hAB, hπA, link_comm h c A B] using
                hπ_ne A hA fun heq => hAB (heq.symm.trans hπA)
            · simp [hAB, hπA]
      _ = classMass G n g c B +
            12 * (g * ∑ A ∈ G.image c, if A = B then 0 else link G n c B A) := by
          rw [sum_add_distrib, ← mul_sum, mul_assoc]
          simp [hB_mem]
      _ ≤ 13 * classMass G n g c B := by
          have := classMass_eq h g c hB_mem
          omega
  · intro t r ht ht1 v hv
    have hmod : ∀ u ∈ G, r u t % N = c u := fun u hu => by
      rw [ht, rk_mod (hN _ (mem_image_of_mem c hu))]
    have hmass : ∀ A, mass g N G r (fun u j => r (n u j)) t A = classMass G n g c A := fun A =>
      sum_congr rfl fun u hu => by
        rw [hmod u hu, sum_congr rfl fun j hj => by rw [hmod _ (h.1 u hu j (mem_range.1 hj))]]
    have hpull : ∀ A C, C ∈ G.image c → π C = C →
        pull N G r (fun u j => r (n u j)) t A (rk G n g N c C) = link G n c A C :=
      fun A C hC hπC => sum_congr rfl fun u hu => by
        rw [hmod u hu]
        by_cases hcu : c u = A
        · simp only [hcu, ↓reduceIte, true_and]
          refine sum_congr rfl fun j hj => if_congr ⟨fun ⟨heq, _⟩ => ?_, fun heq => ?_⟩ rfl rfl
          · have := congrArg (· % N) heq
            rwa [hmod _ (h.1 u hu j (mem_range.1 hj)), rk_mod (hN C hC)] at this
          · exact ⟨by rw [ht, heq],
              by rw [ht1 _ (h.1 u hu j (mem_range.1 hj)), heq, hπC, rk_mod (hN C hC)]⟩
        · simp [hcu]
    have hcv : c v ∈ G.image c := mem_image_of_mem c hv
    have hπcv : π (c v) ∈ G.image c := hπ_mem _ hcv
    refine ⟨?_, rk G n g N c (π (c v)), ?_, by rw [ht1 v hv, rk_mod (hN _ hπcv)], ?_⟩
    · rw [hmass, hmod v hv, ht v, rk, add_comm,
        Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt (hN _ hcv)),
        Nat.div_eq_of_lt (hN _ hcv), zero_add]
    · by_cases hfix : π (c v) = c v
      · exact Or.inl (by rw [ht v, hfix])
      · rw [Choice, hmass, hmod v hv, hpull _ _ hπcv (hπ_idem _ hcv)]
        exact Or.inr (hπ_ne _ hcv hfix)
    · rintro B' (rfl | hch)
      · rw [ht v]; exact hπ_le _ hcv
      · rw [hmass, hmod v hv] at hch
        have hne0 : pull N G r (fun u j => r (n u j)) t (c v) B' ≠ 0 := fun h0 => by
          simpa [h0] using (hpos _ hcv).trans hch
        obtain ⟨u, hu, hju⟩ := exists_ne_zero_of_sum_ne_zero hne0
        obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero (ite_ne_right_iff.1 hju).2
        obtain ⟨hB', hB'mod⟩ := (ite_ne_right_iff.1 hne).1
        have hnu : n u j ∈ G := h.1 u hu j (mem_range.1 hj)
        have hC' : c (n u j) ∈ G.image c := mem_image_of_mem c hnu
        have hB'eq : B' = rk G n g N c (c (n u j)) := hB'.symm.trans (ht _)
        have hπC' : π (c (n u j)) = c (n u j) := by
          rw [← ht1 _ hnu, hB'mod, hB'eq, rk_mod (hN _ hC')]
        rw [hB'eq, hpull _ _ hC' hπC'] at hch
        exact hB'eq ▸ hπ_max _ hcv _ hC' hπC' hch

lemma move_cut_le (h : Symm3 G n) (hm : IsMove G n g N c π) (hN : ∀ A ∈ G.image c, A < N)
    {γ Q : ℕ} (hs : Sparse G n c γ) (hQ : ∀ A, classMass G n g c A ≤ Q) :
    24 * (g * cut G n (π ∘ c)) ≤ 23 * (g * cut G n c) + (G.card + γ * Q) := by
  let V := G.image c
  let R := V.filter fun A => π A = A
  let M := V.filter fun A => π A ≠ A
  let L := link G n c
  let m := classMass G n g c
  let e A B := if A ≠ B ∧ 0 < L A B then 1 else 0
  let P := ∑ A ∈ M, L A (π A)
  let DM := ∑ A ∈ M, ∑ B ∈ V, if B ≠ A then L A B else 0
  let CRR := ∑ A ∈ R, ∑ B ∈ R, if B ≠ A then L A B else 0
  have hL : ∀ A B, L A B = L B A := link_comm h c
  have hcut_eq : cut G n c = ∑ A ∈ V, ∑ B ∈ V, if B ≠ A then L A B else 0 := by
    simpa [cut, V, L, mul_ite, ite_not] using sum_link h c (fun A B => if B = A then 0 else 1)
  have hcut_pi : cut G n (π ∘ c) = ∑ A ∈ V, ∑ B ∈ V, if π B ≠ π A then L A B else 0 := by
    simpa [cut, V, L, Function.comp, mul_ite, ite_not] using
      sum_link h c (fun A B => if π B = π A then 0 else 1)
  have hmass : ∑ A ∈ R, m A ≤ G.card + g * cut G n c := by
    calc ∑ A ∈ R, m A
        ≤ ∑ A ∈ V, m A := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ v ∈ G, (1 + g * ∑ j ∈ range 3, if c (n v j) = c v then 0 else 1) := by
          simp only [m, classMass]
          rw [sum_comm]
          exact sum_congr rfl fun v hv => by simp [V, mem_image_of_mem c hv]
      _ = G.card + g * cut G n c := by simp [cut, sum_add_distrib, mul_sum]
  have hdrop : cut G n (π ∘ c) + 2 * P ≤ cut G n c := by
    have hp1 : P = ∑ A ∈ V, ∑ B ∈ V, if π A ≠ A ∧ B = π A then L A B else 0 := by
      simp only [P, M, sum_filter]
      exact sum_congr rfl fun A hA => by by_cases hne : π A ≠ A <;> simp [hne, V, hm.1 A hA]
    have hp2 : P = ∑ A ∈ V, ∑ B ∈ V, if π B ≠ B ∧ A = π B then L A B else 0 := by
      rw [hp1, sum_comm]
      exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by rw [hL B A]
    rw [hcut_eq, hcut_pi, two_mul]
    nth_rw 1 [hp1]
    rw [hp2]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    have hAA := hm.2.1 A hA
    have hBB := hm.2.1 B hB
    split_ifs <;> grind
  have hM : g * DM ≤ 12 * (g * P) := by
    rw [← mul_assoc, mul_sum, mul_sum]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨hAV, hne⟩ := mem_filter.1 hA
    have hle : g * ∑ B ∈ V, (if B ≠ A then L A B else 0) ≤ m A := by
      simp only [m, classMass_eq h g c hAV, V, L, ite_not]
      exact Nat.le_add_left _ _
    exact hle.trans (hm.2.2.1 A hAV hne)
  have hdecomp : cut G n c ≤ CRR + 2 * DM := by
    have hRM : (∑ A ∈ R, ∑ B ∈ M, if B ≠ A then L A B else 0) ≤ DM := by
      rw [sum_comm]
      refine sum_le_sum fun B _ => (sum_le_sum_of_subset (filter_subset _ _)).trans_eq ?_
      exact sum_congr rfl fun A _ => by rw [hL A B]; split_ifs <;> simp_all
    have hsplit : cut G n c = CRR + (∑ A ∈ R, ∑ B ∈ M, if B ≠ A then L A B else 0) + DM := by
      rw [hcut_eq, ← sum_filter_add_sum_filter_not V (fun A => π A = A)]
      congr 1
      simp_rw [← sum_filter_add_sum_filter_not V (fun B => π B = B), sum_add_distrib]
      rfl
    omega
  have hrange : ∀ k ≤ Q, (∑ i ∈ range Q, if i < k then 1 else 0) = k := fun k hk => by
    rw [← card_filter, show (range Q).filter (· < k) = range k by
      ext i; simp only [mem_filter, mem_range]; omega, card_range]
  have hpair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → 12 * g * L A B ≤ min (m A) (m B) := by
    have hdir : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → rk G n g N c A ≤ rk G n g N c B →
        12 * g * L A B ≤ min (m A) (m B) := by
      intro A hA B hB hne hle
      obtain ⟨hAV, hπA⟩ := mem_filter.1 hA
      obtain ⟨hBV, hπB⟩ := mem_filter.1 hB
      have h1 : 12 * g * L A B < m A := not_le.1 fun hmle => hne <| by
        have := congrArg (· % N) (le_antisymm hle (hπA ▸ hm.2.2.2.2 A hAV B hBV hπB hmle))
        rwa [rk_mod (hN A hAV), rk_mod (hN B hBV)] at this
      have h2 : m A ≤ m B := Nat.le_of_lt_succ <| Nat.lt_of_mul_lt_mul_right <|
        show m A * N < (m B + 1) * N by
          have := hN B hBV
          simp only [rk, m, add_mul, one_mul] at hle ⊢
          omega
      exact le_min h1.le (h1.le.trans h2)
    intro A hA B hB hne
    rcases le_total (rk G n g N c A) (rk G n g N c B) with hle | hle
    · exact hdir A hA B hB hne hle
    · rw [min_comm, hL A B]
      exact hdir B hB A hA hne.symm hle
  have hRR : 12 * (g * CRR) ≤ 6 * (∑ A ∈ R, m A + γ * Q) := by
    calc 12 * (g * CRR)
        = ∑ A ∈ R, ∑ B ∈ R, if B ≠ A then 12 * g * L A B else 0 := by
          simp only [CRR, ← mul_assoc, mul_sum, mul_ite, mul_zero]
      _ ≤ ∑ A ∈ R, ∑ B ∈ R, min (m A) (m B) * e A B := by
          refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
          by_cases hBA : B = A
          · simp [hBA]
          · by_cases hpos : 0 < L A B
            · simpa [e, hBA, Ne.symm hBA, hpos] using hpair A hA B hB (Ne.symm hBA)
            · simp [hBA, show L A B = 0 by omega]
      _ = ∑ A ∈ R, ∑ k ∈ range Q, ∑ B ∈ R, if k < m A ∧ k < m B then e A B else 0 := by
          refine sum_congr rfl fun A _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun B _ => ?_
          rw [← hrange (min (m A) (m B)) (le_trans (min_le_left _ _) (hQ A)), sum_mul]
          exact sum_congr rfl fun k _ => by simp [lt_min_iff, ite_mul]
      _ = ∑ k ∈ range Q, ∑ A ∈ R.filter (k < m ·), ∑ B ∈ R.filter (k < m ·), e A B := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          simp only [sum_filter]
          exact sum_congr rfl fun A _ => by by_cases hk : k < m A <;> simp [hk, ite_and]
      _ ≤ ∑ k ∈ range Q, 6 * ((R.filter (k < m ·)).card + γ) := sum_le_sum fun k _ => hs _
      _ = 6 * ((∑ k ∈ range Q, (R.filter (k < m ·)).card) + γ * Q) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm Q γ]
      _ = 6 * (∑ A ∈ R, m A + γ * Q) := by
          congr 2
          simp_rw [card_filter]
          rw [sum_comm]
          exact sum_congr rfl fun A _ => hrange _ (hQ A)
  have hdrop' : g * cut G n (π ∘ c) + 2 * (g * P) ≤ g * cut G n c := by
    simpa [mul_add, mul_left_comm] using Nat.mul_le_mul_left g hdrop
  have hdecomp' : g * cut G n c ≤ g * CRR + 2 * (g * DM) := by
    simpa [mul_add, mul_left_comm] using Nat.mul_le_mul_left g hdecomp
  omega

theorem solves_unique (h : Symm3 G n) {p : Par} {r r' : ℕ → ℕ → ℕ}
    (hr : Solves G n p r) (hr' : Solves G n p r') :
    ∀ v ∈ G, ∀ t ≤ p.s, r v t = r' v t := by
  let g := 2 ^ p.k
  let N := 2 ^ p.a
  have hmass : ∀ {t}, (∀ v ∈ G, r v t % N = r' v t % N) →
      ∀ A, mass g N G r (fun v j => r (n v j)) t A =
        mass g N G r' (fun v j => r' (n v j)) t A := by
    intro t hm A
    refine sum_congr rfl fun y hy => ?_
    have hsum : (∑ j ∈ range 3, if r (n y j) t % N = A then 0 else 1) =
        ∑ j ∈ range 3, if r' (n y j) t % N = A then 0 else 1 :=
      sum_congr rfl fun j hj => by rw [hm (n y j) (h.1 y hy j (mem_range.1 hj))]
    rw [hm y hy, hsum]
  have heq : ∀ {t}, t < p.s → (∀ v ∈ G, r v t % N = r' v t % N) →
      ∀ v ∈ G, r v t = r' v t := by
    intro t ht hm v hv
    have hdiv : r v t / N = r' v t / N := by
      rw [(hr.2.1 t ht v hv).1, (hr'.2.1 t ht v hv).1, hm v hv, hmass hm]
    rw [← Nat.div_add_mod (r v t) N, ← Nat.div_add_mod (r' v t) N, hdiv, hm v hv]
  have hstep : ∀ {t}, t < p.s → (∀ v ∈ G, r v t % N = r' v t % N) →
      ∀ v ∈ G, r v (t + 1) % N = r' v (t + 1) % N := by
    intro t ht hm v hv
    have hrt := heq ht hm
    by_contra hne
    let S := G.filter fun u => r u (t + 1) % N ≠ r' u (t + 1) % N
    obtain ⟨x, hxS, hxmax⟩ := exists_max_image S (fun u => r u t) ⟨v, mem_filter.2 ⟨hv, hne⟩⟩
    obtain ⟨hxG, hxne⟩ := mem_filter.1 hxS
    have hchoice : ∀ B, r x t < B →
        (Choice g N G r (fun v j => r (n v j)) t x B ↔
          Choice g N G r' (fun v j => r' (n v j)) t x B) := by
      intro B hlt
      have hpull : pull N G r (fun v j => r (n v j)) t (r x t % N) B =
          pull N G r' (fun v j => r' (n v j)) t (r' x t % N) B := by
        refine sum_congr rfl fun y hy => if_congr (by rw [hm y hy, hm x hxG])
          (sum_congr rfl fun j hj => ?_) rfl
        have hwG : n y j ∈ G := h.1 y hy j (mem_range.1 hj)
        have hiff : (r (n y j) t = B ∧ r (n y j) (t + 1) % N = B % N) ↔
            (r' (n y j) t = B ∧ r' (n y j) (t + 1) % N = B % N) := by
          rw [hrt (n y j) hwG]
          refine and_congr_right fun hwB => ?_
          have hweq : r (n y j) (t + 1) % N = r' (n y j) (t + 1) % N := by
            by_contra hwn
            have := hxmax (n y j) (mem_filter.2 ⟨hwG, hwn⟩)
            rw [hrt (n y j) hwG, hwB] at this
            omega
          rw [hweq]
        simp [hiff]
      unfold Choice
      rw [hpull, hrt x hxG, hmass hm]
    obtain ⟨B, hCB, hmodB, hmaxB⟩ := (hr.2.1 t ht x hxG).2
    obtain ⟨B', hCB', hmodB', hmaxB'⟩ := (hr'.2.1 t ht x hxG).2
    have hgeB : r x t ≤ B := hmaxB _ (Or.inl rfl)
    have hgeB' : r x t ≤ B' := hrt x hxG ▸ hmaxB' _ (Or.inl rfl)
    have hle1 : B ≤ B' := if hlt : r x t < B then hmaxB' B ((hchoice B hlt).1 hCB) else by omega
    have hle2 : B' ≤ B := if hlt : r x t < B' then hmaxB B' ((hchoice B' hlt).2 hCB') else by omega
    exact hxne (by rw [hmodB, hmodB', le_antisymm hle1 hle2])
  have hmod : ∀ t ≤ p.s, ∀ v ∈ G, r v t % N = r' v t % N := by
    intro t
    induction t with
    | zero => intro _ v hv; rw [hr.1 v hv, hr'.1 v hv]
    | succ t ih => intro ht; exact hstep (by omega) (ih (by omega))
  intro v hv t ht
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact heq hlt (hmod t ht) v hv
  · rw [← Nat.mod_eq_of_lt (hr.2.2 v hv), ← Nat.mod_eq_of_lt (hr'.2.2 v hv)]
    exact hmod p.s le_rfl v hv

theorem exists_history (h : Symm3 G n) {p : Par} {γ : ℕ}
    (hG : ∀ v ∈ G, v < 2 ^ p.a) (hs : ∀ c, Conn G n c → Sparse G n c γ) :
    ∃ r, Solves G n p r ∧
      (∀ v ∈ G, ∀ t, r v t < 2 ^ p.d) ∧
      (∀ v ∈ G, ∀ t ≤ p.s, r v t % 2 ^ p.a ∈ G ∧ r (r v t % 2 ^ p.a) p.s = r v p.s) ∧
      Conn G n (r · p.s) ∧
      (∀ A, #{v ∈ G | r v p.s = A} ≤ p.Q) ∧
      2 ^ p.k * cut G n (r · p.s) ≤ 2 * G.card + γ * p.Q := by
  let g := 2 ^ p.k
  let N := 2 ^ p.a
  let next (f : ℕ → ℕ) : ℕ → ℕ :=
    if hN : ∀ A ∈ G.image f, A < N then (exists_move (G := G) (n := n) (g := g) hN).choose else id
  let c : ℕ → ℕ → ℕ := fun t => Nat.rec id (fun _ f => next f ∘ f) t
  have hlt : ∀ {f}, Conn G n f → ∀ A ∈ G.image f, A < N := fun hf A hA => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
    exact hG _ (hf.1 v hv)
  have hmove : ∀ {f}, Conn G n f → IsMove G n g N f (next f) := fun hf => by
    dsimp only [next]; rw [dif_pos (hlt hf)]
    exact (exists_move (G := G) (n := n) (g := g) (hlt hf)).choose_spec
  have hc : ∀ t, Conn G n (c t) := fun t => by
    induction t with
    | zero => exact ⟨fun _ hv => hv, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
    | succ t ih => exact (move_props h (hmove ih) (hlt ih)).1 ih
  have hsum3 : ∀ (f : ℕ → ℕ) (a : ℕ), (∑ j ∈ range 3, if f j = a then 0 else 1) ≤ 3 := fun f a =>
    (sum_le_sum fun j _ => show (if f j = a then 0 else 1) ≤ 1 by split_ifs <;> omega).trans (by simp)
  have h4g : 2 ^ (p.k + 2) = 4 * g := by dsimp [g]; rw [pow_add]; ring
  have hmass : ∀ t A, classMass G n g (c t) A ≤ 13 ^ t * 2 ^ (p.k + 2) := fun t => by
    induction t with
    | zero =>
      intro A
      rw [pow_zero, one_mul, classMass]
      change (∑ v ∈ G, if v = A then 1 + g * ∑ j ∈ range 3, (if n v j = A then 0 else 1) else 0) ≤ _
      rw [Finset.sum_ite_eq']
      split_ifs
      · have := hsum3 (n A) A
        have : 1 ≤ g := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · exact Nat.zero_le _
    | succ t ih =>
      intro A
      have := (move_props h (hmove (hc t)) (hlt (hc t))).2.1 A
      have := ih A
      rw [pow_succ]; linarith
  have hmass_Q : ∀ t ≤ p.s, ∀ A, classMass G n g (c t) A ≤ p.Q := fun t ht A =>
    calc classMass G n g (c t) A
        ≤ 13 ^ t * 2 ^ (p.k + 2) := hmass t A
      _ ≤ 13 ^ p.s * 2 ^ (p.k + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht)
      _ ≤ p.Q := by
          rw [Par.Q, Par.s, pow_mul, pow_mul, ← mul_pow]
          exact Nat.pow_le_pow_left (by norm_num) _
  let r (v t : ℕ) : ℕ := if t < p.s then rk G n g N (c t) (c t v) else c p.s v
  have hr_end : ∀ v, r v p.s = c p.s v := fun _ => if_neg (lt_irrefl _)
  have hr_mod : ∀ {v t}, v ∈ G → t ≤ p.s → r v t % N = c t v := fun {v t} hv ht => by
    rcases lt_or_eq_of_le ht with hlt' | rfl
    · simp only [r, hlt', ↓reduceIte]; exact rk_mod (hG _ ((hc t).1 v hv))
    · rw [hr_end]; exact Nat.mod_eq_of_lt (hG _ ((hc p.s).1 v hv))
  have hmono : ∀ {t m u v}, t ≤ m → c t u = c t v → c m u = c m v := fun htm huv =>
    Nat.le_induction huv (fun _ _ ih => congrArg (next _) ih) _ htm
  let M := G.card + γ * p.Q
  have hcut_rec : ∀ t ≤ p.s,
      24 ^ t * (g * cut G n (c t)) + 23 ^ t * M ≤ 23 ^ t * (g * cut G n (c 0)) + 24 ^ t * M := fun t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hstep : 24 * (g * cut G n (c (t + 1))) ≤ 23 * (g * cut G n (c t)) + M :=
        move_cut_le h (hmove (hc t)) (hlt (hc t)) (hs (c t) (hc t)) (hmass_Q t (by omega))
      rw [pow_succ, pow_succ]
      linarith [Nat.mul_le_mul_left (24 ^ t) hstep, Nat.mul_le_mul_left 23 (ih (by omega))]
  refine ⟨r,
    ⟨fun v hv => hr_mod hv (Nat.zero_le _),
     fun t ht => (move_props h (hmove (hc t)) (hlt (hc t))).2.2
       (fun _ => if_pos ht) (fun _ hv => hr_mod hv ht),
     fun v hv => by rw [hr_end]; exact hG _ ((hc p.s).1 v hv)⟩,
    fun v hv t => ?_,
    fun v hv t ht => ⟨by rw [hr_mod hv ht]; exact (hc t).1 v hv, by
      rw [hr_mod hv ht, hr_end, hr_end]; exact hmono ht ((hc t).2.1 v hv)⟩,
    by rw [funext hr_end]; exact hc p.s,
    fun A => ?_, ?_⟩
  · by_cases ht : t < p.s
    · simp only [r, ht, ↓reduceIte, rk]
      have := hmass_Q t (le_of_lt ht) (c t v)
      have : c t v < N := hG _ ((hc t).1 v hv)
      have : 1 ≤ p.Q := Nat.one_le_pow _ _ (by omega)
      have : 2 ^ p.d = 2 * p.Q * N := by rw [Par.d, Par.Q, pow_add, pow_add, pow_one]; ring
      nlinarith
    · simp only [r, ht, ↓reduceIte]
      exact lt_of_lt_of_le (hG _ ((hc p.s).1 v hv))
        (Nat.pow_le_pow_right (by omega) (by dsimp [Par.d]; omega))
  · rw [Finset.card_filter]
    exact (sum_le_sum fun v _ => by rw [hr_end]; split_ifs <;> omega).trans (hmass_Q p.s le_rfl A)
  · rw [funext hr_end]
    have hcut0 : g * cut G n (c 0) ≤ 2 ^ (p.k + 2) * G.card := by
      have hc0 : cut G n (c 0) ≤ 3 * G.card := by
        simpa [cut, mul_comm] using sum_le_sum (s := G) fun v _ => hsum3 (fun j => c 0 (n v j)) (c 0 v)
      nlinarith
    have hpow : 2 ^ (p.k + 2) * 23 ^ p.s ≤ 24 ^ p.s := by
      rw [Par.s, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) _
    have hinit : 23 ^ p.s * (g * cut G n (c 0)) ≤ 24 ^ p.s * G.card :=
      calc 23 ^ p.s * (g * cut G n (c 0))
          ≤ 23 ^ p.s * (2 ^ (p.k + 2) * G.card) := Nat.mul_le_mul_left _ hcut0
        _ = 2 ^ (p.k + 2) * 23 ^ p.s * G.card := by ring
        _ ≤ 24 ^ p.s * G.card := Nat.mul_le_mul_right _ hpow
    have h24 : 24 ^ p.s * (g * cut G n (c p.s)) ≤ 24 ^ p.s * (2 * G.card + γ * p.Q) := by
      have := hcut_rec p.s le_rfl
      have hM : 24 ^ p.s * (2 * G.card + γ * p.Q) = 24 ^ p.s * G.card + 24 ^ p.s * M := by
        dsimp [M]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h24 (Nat.pow_pos (a := 24) (by omega))

end Contraction

/-! ### Elementary `ZMod 2` Euler sparsity -/

section Euler

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

lemma exists_small_span {σ M : Type} [Fintype σ] [AddCommGroup M] (h2 : ∀ m : M, m + m = 0)
    (Φ : Set (σ → ZMod 2))
    (hΦ : ∀ op : ZMod 2 → ZMod 2 → ZMod 2, ∀ φ ∈ Φ, ∀ ψ ∈ Φ, (fun i => op (φ i) (ψ i)) ∈ Φ)
    (δ : (σ → ZMod 2) →+ M) (h3 : ∀ φ ∈ Φ, δ φ ≠ 0 → 3 ≤ #{i | φ i ≠ 0}) (U : Finset σ) :
    ∃ B : Finset M, 3 * #B ≤ #U ∧
      ∀ φ ∈ Φ, (∀ i, φ i ≠ 0 → i ∈ U) → ∃ S ⊆ B, δ φ = ∑ b ∈ S, b := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hex : ∃ k, ∃ a ∈ Φ, (∀ i, a i ≠ 0 → i ∈ U) ∧ δ a ≠ 0 ∧ #{i | a i ≠ 0} = k
    · obtain ⟨a, haΦ, haU, haδ, hacard⟩ := Nat.find_spec hex
      let A : Finset σ := univ.filter fun i => a i ≠ 0
      have hAU : A ⊆ U := fun i hi => haU i (mem_filter.1 hi).2
      have hA3 : 3 ≤ #A := h3 a haΦ haδ
      have hcard : #(U \ A) + #A = #U := card_sdiff_add_card_eq_card hAU
      have hssub : U \ A ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun heq => by
        rw [heq] at hcard; omega⟩
      obtain ⟨B', hB'card, hB'span⟩ := ih (U \ A) hssub
      refine ⟨insert (δ a) B', ?_, fun φ hφΦ hφU => ?_⟩
      · have := card_insert_le (δ a) B'
        omega
      · let φ₁ : σ → ZMod 2 := fun i => φ i * a i
        let φ₂ : σ → ZMod 2 := fun i => φ i * (1 + a i)
        have hφ₁Φ : φ₁ ∈ Φ := hΦ (· * ·) φ hφΦ a haΦ
        have hφ₂Φ : φ₂ ∈ Φ := hΦ (fun x y => x * (1 + y)) φ hφΦ a haΦ
        have hsplit : φ = φ₁ + φ₂ := funext fun i => by
          rcases h01 (a i) with h | h <;> simp [φ₁, φ₂, h, h11]
        have hφ₂U : ∀ i, φ₂ i ≠ 0 → i ∈ U \ A := fun i hi => by
          refine mem_sdiff.2 ⟨hφU i fun h0 => hi (by simp [φ₂, h0]), fun hiA => ?_⟩
          rcases h01 (a i) with h | h
          · exact (mem_filter.1 hiA).2 h
          · exact hi (by simp [φ₂, h, h11])
        obtain ⟨S', hS'B', hS'⟩ := hB'span φ₂ hφ₂Φ hφ₂U
        let A₁ : Finset σ := univ.filter fun i => φ₁ i ≠ 0
        have hA₁A : A₁ ⊆ A := fun i hi =>
          mem_filter.2 ⟨mem_univ i, fun h0 => (mem_filter.1 hi).2 (by simp [φ₁, h0])⟩
        by_cases hEq : A₁ = A
        · have hφ₁a : φ₁ = a := funext fun i => by
            have hiff : φ₁ i ≠ 0 ↔ a i ≠ 0 := by
              simpa [A₁, A] using Finset.ext_iff.1 hEq i
            rcases h01 (φ₁ i) with h | h <;> rcases h01 (a i) with h' | h' <;> simp_all
          have hδφ : δ φ = δ a + ∑ b ∈ S', b := by rw [hsplit, map_add, hφ₁a, hS']
          by_cases hmem : δ a ∈ S'
          · refine ⟨S'.erase (δ a), (erase_subset _ _).trans (hS'B'.trans (subset_insert _ _)), ?_⟩
            rw [hδφ, ← add_sum_erase S' (fun b => b) hmem, ← add_assoc, h2, zero_add]
          · refine ⟨insert (δ a) S', insert_subset_insert (δ a) hS'B', ?_⟩
            rw [hδφ, sum_insert hmem]
        · have hδφ₁ : δ φ₁ = 0 := by
            by_contra hne
            have hlt : #A₁ < #A := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hA₁A, hEq⟩)
            exact Nat.find_min hex (hacard ▸ hlt)
              ⟨φ₁, hφ₁Φ, fun i hi => hAU (hA₁A (mem_filter.2 ⟨mem_univ i, hi⟩)), hne, rfl⟩
          refine ⟨S', hS'B'.trans (subset_insert _ _), ?_⟩
          rw [hsplit, map_add, hδφ₁, zero_add, hS']
    · refine ⟨∅, by simp, fun φ hφΦ hφU => ⟨∅, subset_rfl, ?_⟩⟩
      simp only [sum_empty]
      by_contra hne
      exact hex ⟨#{i | φ i ≠ 0}, φ, hφΦ, hφU, hne, rfl⟩

lemma another_port (h : OnSurface ports G ls γ) {φ : Port (L ⊕ E) → ZMod 2}
    (hφ : ∀ v ∈ G, ∃ a, Turns φ a (ports v) a) {c : ℕ → ℕ} {cl : Port (L ⊕ E) → ℕ}
    (hcl : ∀ v ∈ G, ∀ d ∈ ports v, cl d = c v) {d} (hd : d ∈ allPorts (G.val.map ports))
    (h1 : φ d ≠ φ (mate d)) (h2 : cl (mate d) ≠ cl d) :
    ∃ d' ∈ allPorts (G.val.map ports), d' ≠ d ∧ cl d' = cl d ∧ φ d' ≠ φ (mate d') ∧
      ¬ (mate d' ∈ allPorts (G.val.map ports) ∧ cl (mate d') = cl d') := by
  have h11 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  have hadd_zero : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := fun x y =>
    ⟨fun h => by rw [← add_zero x, ← h11 y, ← add_assoc, h, zero_add], fun h => h ▸ h11 x⟩
  have hturns : ∀ a b l, Turns φ a l b → (l.map fun x => φ x + φ (mate x)).sum = a + b := by
    intro a b l
    induction l generalizing a with
    | nil => rintro rfl; exact (h11 a).symm
    | cons x l ih =>
      rintro ⟨rfl, hl⟩
      simp only [List.map_cons, List.sum_cons, ih _ hl]
      rw [add_assoc, ← add_assoc (φ (mate x)), h11, zero_add]
  let f : Port (L ⊕ E) → ZMod 2 := fun x => φ x + φ (mate x)
  let P : Finset (Port (L ⊕ E)) := ⟨allPorts (G.val.map ports), h.2.2.1⟩
  let PA : Finset (Port (L ⊕ E)) := P.filter fun x => cl x = cl d
  have hPA : ∑ x ∈ PA, f x = 0 := by
    rw [sum_filter]
    have hsum : ∑ x ∈ P, (if cl x = cl d then f x else 0) =
        ∑ v ∈ G, ((ports v).map fun x => if cl x = cl d then f x else 0).sum := by
      show ((allPorts (G.val.map ports)).map _).sum = (G.val.map _).sum
      simp [allPorts, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]
    rw [hsum]
    refine sum_eq_zero fun v hv => ?_
    by_cases hcv : c v = cl d
    · obtain ⟨a, ha⟩ := hφ v hv
      have hmap : ((ports v).map fun x => if cl x = cl d then f x else 0) = (ports v).map f :=
        List.map_congr_left fun x hx => by simp [hcl v hv x hx, hcv]
      rw [hmap, hturns a a _ ha, h11]
    · exact List.sum_eq_zero fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        simp [hcl v hv x hx, hcv]
  let I : Finset (Port (L ⊕ E)) := PA.filter fun x => mate x ∈ PA
  let Out : Finset (Port (L ⊕ E)) := PA.filter fun x => mate x ∉ PA
  have hI : ∑ x ∈ I, f x = 0 := by
    rw [← sum_filter_add_sum_filter_not I (fun x => x.2 = true)]
    have heq : ∑ x ∈ I.filter (fun x => x.2 = true), f x =
        ∑ x ∈ I.filter (fun x => ¬ x.2 = true), f x :=
      sum_bij (fun x _ => mate x)
        (fun x hx => by
          simp only [mem_filter, I] at hx ⊢
          exact ⟨⟨hx.1.2, by simpa using hx.1.1⟩, by simp [hx.2]⟩)
        (fun _ _ _ _ heq => mate_injective heq)
        (fun x hx => ⟨mate x, by
          simp only [mem_filter, I] at hx ⊢
          exact ⟨⟨hx.1.2, by simpa using hx.1.1⟩, by cases h2 : x.2 <;> simp_all⟩,
          mate_mate x⟩)
        (fun x _ => by simp [f, add_comm])
    rw [heq]
    exact h11 _
  have hOut : ∑ x ∈ Out, f x = 0 := by
    have hsplit : ∑ x ∈ I, f x + ∑ x ∈ Out, f x = ∑ x ∈ PA, f x :=
      sum_filter_add_sum_filter_not PA (fun x => mate x ∈ PA) f
    rw [hI, zero_add, hPA] at hsplit
    exact hsplit
  have hdOut : d ∈ Out := by
    simp [Out, PA, P, hd, h2]
  have hne : ∑ x ∈ Out.erase d, f x ≠ 0 := by
    intro h0
    have hsum := add_sum_erase Out f hdOut
    rw [h0, add_zero, hOut] at hsum
    exact h1 ((hadd_zero _ _).1 hsum)
  obtain ⟨d', hd', hfd'⟩ := exists_ne_zero_of_sum_ne_zero hne
  simp only [mem_erase, Out, PA, P, mem_filter] at hd'
  refine ⟨d', hd'.2.1.1, hd'.1, hd'.2.1.2, fun heq => hfd' ((hadd_zero _ _).2 heq), ?_⟩
  rintro ⟨hm, hcl'⟩
  exact hd'.2.2 ⟨hm, hcl'.trans hd'.2.1.2⟩

lemma exists_pair_chain (h : OnSurface ports G ls γ) {n : ℕ → ℕ → ℕ} (hw : Wire ports G n)
    {c : ℕ → ℕ} (hc : Conn G n c) {cl : Port (L ⊕ E) → ℕ}
    (hcl : ∀ v ∈ G, ∀ d ∈ ports v, cl d = c v) {A B : ℕ} (hlt : A < B) (hpos : 0 < link G n c A B) :
    ∃ (d : Port (L ⊕ E)) (f : L ⊕ E → ZMod 2),
      d ∈ allPorts (G.val.map ports) ∧ mate d ∈ allPorts (G.val.map ports) ∧
      cl d = A ∧ cl (mate d) = B ∧
      (∀ v ∈ G, ((ports v).map fun x => f x.1).sum = (if v = A then 1 else 0) + (if v = B then 1 else 0)) ∧
      ∀ x, ¬ (x ∈ allPorts (G.val.map ports) ∧ mate x ∈ allPorts (G.val.map ports) ∧ cl (mate x) = cl x) →
        f x.1 = if x.1 = d.1 then 1 else 0 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> rfl
  let bd (f : L ⊕ E → ZMod 2) (v : ℕ) : ZMod 2 := ((ports v).map fun x => f x.1).sum
  let δ (p : Port (L ⊕ E)) : L ⊕ E → ZMod 2 := fun z => if z = p.1 then 1 else 0
  have hbd_add : ∀ f₁ f₂ v, bd (f₁ + f₂) v = bd f₁ v + bd f₂ v := fun f₁ f₂ v => by
    dsimp only [bd]
    induction ports v with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Pi.add_apply, add_add_add_comm]
  have hfst : ∀ {x p : Port (L ⊕ E)}, x.1 = p.1 → x = p ∨ x = mate p := by
    rintro ⟨x₁, x₂⟩ ⟨p₁, p₂⟩ rfl
    cases x₂ <;> cases p₂ <;> simp [mate]
  have hbd_edge : ∀ {p v₁ v₂}, v₁ ∈ G → v₂ ∈ G → p ∈ ports v₁ → mate p ∈ ports v₂ →
      ∀ v ∈ G, bd (δ p) v = (if v = v₁ then 1 else 0) + (if v = v₂ then 1 else 0) := by
    intro p v₁ v₂ hv₁ hv₂ hp₁ hp₂ v hv
    have hlist : ∀ l : List (Port (L ⊕ E)), l.Nodup →
        (l.map fun x => δ p x.1).sum =
          (if p ∈ l then 1 else 0) + (if mate p ∈ l then 1 else 0) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        obtain ⟨hat, ht⟩ := List.nodup_cons.1 hl
        rw [List.map_cons, List.sum_cons, ih ht]
        by_cases hap : a = p
        · subst hap; simp [δ, hat, mate_ne]
        · by_cases ham : a = mate p
          · subst ham; simp [δ, hat, (mate_ne p).symm, add_comm]
          · simp [δ, show a.1 ≠ p.1 from fun h1 => (hfst h1).elim hap ham,
              hap, ham, Ne.symm hap, Ne.symm ham]
    rw [show bd (δ p) v = _ from hlist (ports v) (nodup_ports h hv)]
    simp [show p ∈ ports v ↔ v = v₁ from ⟨fun h' => port_owner h hv hv₁ h' hp₁, (· ▸ hp₁)⟩,
      show mate p ∈ ports v ↔ v = v₂ from ⟨fun h' => port_owner h hv hv₂ h' hp₂, (· ▸ hp₂)⟩]
  let IntPort (x : Port (L ⊕ E)) : Prop :=
    x ∈ allPorts (G.val.map ports) ∧ mate x ∈ allPorts (G.val.map ports) ∧ cl (mate x) = cl x
  let Reach (u w : ℕ) : Prop :=
    ∃ g, (∀ v ∈ G, bd g v = (if v = u then 1 else 0) + (if v = w then 1 else 0)) ∧
      ∀ x, ¬ IntPort x → g x.1 = 0
  have hreach : ∀ u ∈ G, Reach u (c u) := fun u hu =>
    (hc.2.2 (Reach u) (fun v hv j hj hcv => by
      rcases wire_cases hw hv j with hself | ⟨e, b, he, hme⟩
      · rw [hself]
      · let p : Port (L ⊕ E) := (.inr e, b)
        have hnv : n v j ∈ G := hw.1.1 v hv j hj
        have hp1 : p ∈ ports v := List.mem_of_getElem? he
        have hp2 : mate p ∈ ports (n v j) := hme
        have hp_all := mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hv, hp1⟩
        have hmp_all := mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hnv, hp2⟩
        have hclp : cl (mate p) = cl p := by rw [hcl _ hnv _ hp2, hcl _ hv _ hp1, hcv]
        have hδ : ∀ x, ¬ IntPort x → δ p x.1 = 0 := fun x hx =>
          if_neg fun h1 => hx <| by
            rcases hfst h1 with rfl | rfl
            · exact ⟨hp_all, hmp_all, hclp⟩
            · exact ⟨hmp_all, by simpa using hp_all, by simpa using hclp.symm⟩
        have hstep : ∀ {a b'},
            (∀ w ∈ G, bd (δ p) w = (if w = a then 1 else 0) + (if w = b' then 1 else 0)) →
            Reach u a → Reach u b' := by
          rintro a b' hbd ⟨g, hg, hgs⟩
          refine ⟨g + δ p, fun w hwG => ?_, fun x hx => by simp [hgs x hx, hδ x hx]⟩
          rw [hbd_add, hg w hwG, hbd w hwG, add_assoc,
            ← add_assoc (if w = a then (1 : ZMod 2) else 0), h2, zero_add]
        have hbd := hbd_edge hv hnv hp1 hp2
        exact ⟨hstep hbd, hstep fun w hwG => (hbd w hwG).trans (add_comm _ _)⟩) u hu).1
      ⟨0, fun v _ => by simp [bd, List.sum_eq_zero, h2], fun _ _ => rfl⟩
  obtain ⟨u, hu, hju⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hju
  obtain ⟨hcu, hcn⟩ := (ite_ne_right_iff.1 hne).1
  have hnv : n u j ∈ G := hw.1.1 u hu j (mem_range.1 hj)
  obtain ⟨e, b, he, hme⟩ :=
    (wire_cases hw hu j).resolve_left fun heq => hlt.ne (hcu.symm.trans (heq ▸ hcn))
  let d : Port (L ⊕ E) := (.inr e, b)
  have hd1 : d ∈ ports u := List.mem_of_getElem? he
  obtain ⟨g₁, hg₁, hg₁s⟩ := hreach u hu
  obtain ⟨g₂, hg₂, hg₂s⟩ := hreach (n u j) hnv
  refine ⟨d, δ d + g₁ + g₂,
    mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hu, hd1⟩,
    mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hnv, hme⟩,
    (hcl u hu d hd1).trans hcu,
    (hcl (n u j) hnv (mate d) hme).trans hcn,
    fun v hv => ?_,
    fun x hx => by simp [δ, hg₁s x hx, hg₂s x hx]⟩
  change bd (δ d + g₁ + g₂) v = _
  rw [hbd_add, hbd_add, hbd_edge hu hnv hd1 hme v hv, hg₁ v hv, hg₂ v hv, hcu, hcn]
  have hcancel : ∀ x y a b : ZMod 2, ((x + y) + (x + a)) + (y + b) = a + b := fun x y a b => by
    rw [show ((x + y) + (x + a)) + (y + b) = (x + x) + (y + y) + (a + b) by ac_rfl, h2, h2,
      zero_add, zero_add]
  exact hcancel ..

/-- Elementary `ZMod 2` fiber-counting Euler bound: `2 ^ #P ≤ 2 ^ (#T + γ + #B)` with `3 * #B ≤ 2 * #P`. -/
private lemma three_support (h : OnSurface ports G ls γ) {c : ℕ → ℕ} {cl : Port (L ⊕ E) → ℕ}
    (hcl : ∀ v ∈ G, ∀ x ∈ ports v, cl x = c v) {P : Finset (ℕ × ℕ)} (hPlt : ∀ p ∈ P, p.1 < p.2)
    {d : P → Port (L ⊕ E)} (hd : ∀ p, d p ∈ allPorts (G.val.map ports))
    (hmd : ∀ p, mate (d p) ∈ allPorts (G.val.map ports))
    (hcld : ∀ p, cl (d p) = p.1.1) (hclmd : ∀ p, cl (mate (d p)) = p.1.2)
    {φ : Port (L ⊕ E) → ZMod 2} (hφt : ∀ v ∈ G, ∃ a, Turns φ a (ports v) a)
    (hφe : ∀ x ∈ allPorts (G.val.map ports),
      ¬ (mate x ∈ allPorts (G.val.map ports) ∧ cl (mate x) = cl x) →
      (∀ p : P, x.1 ≠ (d p).1) → φ x = φ (mate x))
    {p : P} (hp : φ (d p) ≠ φ (mate (d p))) :
    3 ≤ #{i : P × Bool | φ (if i.2 then mate (d i.1) else d i.1) ≠ 0} := by
  have hfst : ∀ {x y : Port (L ⊕ E)}, x.1 = y.1 → x = y ∨ x = mate y := by
    rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ hxy <;> simp_all [mate]
  have hstep : ∀ {x}, (x = d p ∨ x = mate (d p)) → x ∈ allPorts (G.val.map ports) →
      φ x ≠ φ (mate x) → cl (mate x) ≠ cl x →
      ∃ q : P, q ≠ p ∧ (cl x = q.1.1 ∨ cl x = q.1.2) ∧ φ (d q) ≠ φ (mate (d q)) := by
    intro x hxp hx hφx hclx
    obtain ⟨x', hx', hx'ne, hcl', hφ', hni'⟩ := another_port h hφt hcl hx hφx hclx
    have ⟨q, hq⟩ : ∃ q : P, x'.1 = (d q).1 :=
      by_contra fun hall => hφ' (hφe x' hx' hni' fun q heq => hall ⟨q, heq⟩)
    rcases hfst hq with rfl | rfl
    · refine ⟨q, fun hqp => ?_, Or.inl (hcl'.symm.trans (hcld q)), hφ'⟩
      subst hqp; rcases hxp with rfl | rfl
      · exact hx'ne rfl
      · exact hclx (by simpa using hcl')
    · refine ⟨q, fun hqp => ?_, Or.inr (hcl'.symm.trans (hclmd q)), by simpa using hφ'.symm⟩
      subst hqp; rcases hxp with rfl | rfl
      · exact hclx hcl'
      · exact hx'ne rfl
  have hplt := hPlt p.1 p.2
  obtain ⟨q₁, hq₁p, hq₁cl, hq₁φ⟩ := hstep (Or.inl rfl) (hd p) hp (by rw [hcld, hclmd]; omega)
  obtain ⟨q₂, hq₂p, hq₂cl, hq₂φ⟩ :=
    hstep (Or.inr rfl) (hmd p) (by simpa using hp.symm) (by rw [mate_mate, hcld, hclmd]; omega)
  have hq₁₂ : q₁ ≠ q₂ := by
    rintro rfl; rw [hcld] at hq₁cl; rw [hclmd] at hq₂cl
    have := hPlt q₁.1 q₁.2
    exact hq₁p (Subtype.ext (Prod.ext (by omega) (by omega)))
  calc 3 = #({p, q₁, q₂} : Finset P) := by simp [hq₁p.symm, hq₂p.symm, hq₁₂]
    _ ≤ #{i : P × Bool | φ (if i.2 then mate (d i.1) else d i.1) ≠ 0} :=
      card_le_card_of_surjOn Prod.fst fun r hr => by
        have hφr : φ (d r) ≠ φ (mate (d r)) := by
          simp only [mem_coe, mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> assumption
        by_cases h0 : φ (d r) = 0
        · exact ⟨(r, true), by simp [h0 ▸ hφr.symm], rfl⟩
        · exact ⟨(r, false), by simp [h0], rfl⟩

private lemma zmod2_fiber_bound {α β : Type} [Fintype α] [Fintype β] [AddCommGroup β]
    (hβ2 : ∀ y : β, y + y = 0) (K : (α → ZMod 2) → β) (hK : ∀ x y, K (x + y) = K x + K y)
    (B : Finset (α → ZMod 2)) (hker : ∀ x, K x = 0 → ∃ S ⊆ B, x = ∑ b ∈ S, b) :
    2 ^ Fintype.card α ≤ Fintype.card β * 2 ^ #B := by
  let rep : β → (α → ZMod 2) := fun y => if hy : ∃ x, K x = y then hy.choose else 0
  have hsurj : Function.Surjective fun z : β × B.powerset => rep z.1 + ∑ b ∈ z.2.1, b := fun x => by
    have hex : ∃ x', K x' = K x := ⟨x, rfl⟩
    have hrep : K (rep (K x)) = K x := by
      rw [show rep (K x) = hex.choose from dif_pos hex]
      exact hex.choose_spec
    obtain ⟨S, hSB, hS⟩ := hker (x + rep (K x)) (by rw [hK, hrep, hβ2])
    refine ⟨(K x, ⟨S, mem_powerset.2 hSB⟩), ?_⟩
    ext i
    change rep (K x) i + (∑ b ∈ S, b) i = x i
    have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> rfl
    rw [← hS, Pi.add_apply, add_comm (x i), ← add_assoc, h2, zero_add]
  have hle := Fintype.card_le_of_surjective _ hsurj
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, ZMod.card,
    Finset.card_powerset] using hle

/-- Elementary `ZMod 2` fiber-counting Euler bound: `2 ^ #P ≤ 2 ^ (#T + γ + #B)` with `3 * #B ≤ 2 * #P`. -/

theorem sparse (h : OnSurface ports G ls γ) {n : ℕ → ℕ → ℕ} (hw : Wire ports G n)
    (c : ℕ → ℕ) (hc : Conn G n c) : Sparse G n c γ := by
  intro T
  have h11 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  have hadd0 : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := fun x y =>
    ⟨fun hxy => by rw [← add_zero x, ← h11 y, ← add_assoc, hxy, zero_add], fun hxy => hxy ▸ h11 x⟩
  have hfst : ∀ {x y : Port (L ⊕ E)}, x.1 = y.1 → x = y ∨ x = mate y := by
    rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ hxy <;> simp_all [mate]
  let P : Finset (ℕ × ℕ) := (T ×ˢ T).filter fun p => p.1 < p.2 ∧ 0 < link G n c p.1 p.2
  have hsum_eq : ∑ A ∈ T, ∑ B ∈ T, (if A ≠ B ∧ 0 < link G n c A B then 1 else 0) = 2 * #P := by
    have hsplit : ∀ A B, (if A ≠ B ∧ 0 < link G n c A B then (1 : ℕ) else 0) =
        (if A < B ∧ 0 < link G n c A B then 1 else 0) +
        (if B < A ∧ 0 < link G n c B A then 1 else 0) := fun A B => by
      rw [link_comm hw.1 c B A]; split_ifs <;> omega
    simp_rw [hsplit, sum_add_distrib]
    rw [sum_comm (s := T) (f := fun A B => if B < A ∧ 0 < link G n c B A then 1 else 0),
      ← two_mul, ← sum_product', ← card_filter]
  rw [hsum_eq]
  let cl : Port (L ⊕ E) → ℕ := fun x => if hx : ∃ v ∈ G, x ∈ ports v then c hx.choose else 0
  have hcl : ∀ v ∈ G, ∀ x ∈ ports v, cl x = c v := fun v hv x hx => by
    have hex : ∃ u ∈ G, x ∈ ports u := ⟨v, hv, hx⟩
    rw [show cl x = c hex.choose from dif_pos hex]
    exact congrArg c (port_owner h hex.choose_spec.1 hv hex.choose_spec.2 hx)
  choose d f hd hmd hcld hclmd hfv hfsupp using fun p : P =>
    exists_pair_chain h hw hc hcl (mem_filter.1 p.2).2.1 (mem_filter.1 p.2).2.2
  have hd_inj : ∀ {p q : P}, (d p).1 = (d q).1 → p = q := fun {p q} heq => by
    have hplt := (mem_filter.1 p.2).2.1
    have hqlt := (mem_filter.1 q.2).2.1
    rcases hfst heq with h' | h'
    · exact Subtype.ext (Prod.ext (by rw [← hcld p, ← hcld q, h']) (by rw [← hclmd p, ← hclmd q, h']))
    · have h1 : p.1.1 = q.1.2 := by rw [← hcld p, h', hclmd q]
      have h2 : p.1.2 = q.1.1 := by rw [← hclmd p, h', mate_mate, hcld q]
      omega
  let portOf : P × Bool → Port (L ⊕ E) := fun i => if i.2 then mate (d i.1) else d i.1
  let Φ : Set ((P × Bool) → ZMod 2) := {ψ | ∃ φ, (∀ v ∈ G, ∃ a, Turns φ a (ports v) a) ∧
    (∀ x ∈ allPorts (G.val.map ports), ¬ (mate x ∈ allPorts (G.val.map ports) ∧ cl (mate x) = cl x) →
      (∀ p : P, x.1 ≠ (d p).1) → φ x = φ (mate x)) ∧ ψ = fun i => φ (portOf i)}
  let δ : ((P × Bool) → ZMod 2) →+ (P → ZMod 2) :=
    { toFun := fun ψ p => ψ (p, false) + ψ (p, true)
      map_zero' := by ext p; simp
      map_add' := fun _ _ => by ext p; simp; abel }
  have hturns : ∀ (op : ZMod 2 → ZMod 2 → ZMod 2) {φ₁ φ₂ : Port (L ⊕ E) → ZMod 2} {a₁ a₂ b₁ b₂ l},
      Turns φ₁ a₁ l b₁ → Turns φ₂ a₂ l b₂ → Turns (fun x => op (φ₁ x) (φ₂ x)) (op a₁ a₂) l (op b₁ b₂) := by
    intro op φ₁ φ₂ a₁ a₂ b₁ b₂ l
    induction l generalizing a₁ a₂ with
    | nil => rintro rfl rfl; rfl
    | cons _ _ ih => rintro ⟨rfl, h₁⟩ ⟨rfl, h₂⟩; exact ⟨rfl, ih h₁ h₂⟩
  have hΦ : ∀ op : ZMod 2 → ZMod 2 → ZMod 2, ∀ ψ₁ ∈ Φ, ∀ ψ₂ ∈ Φ,
      (fun i => op (ψ₁ i) (ψ₂ i)) ∈ Φ := by
    rintro op _ ⟨φ₁, ht₁, he₁, rfl⟩ _ ⟨φ₂, ht₂, he₂, rfl⟩
    refine ⟨fun x => op (φ₁ x) (φ₂ x), fun v hv => ?_, fun x hx hni hne => ?_, rfl⟩
    · obtain ⟨a₁, ha₁⟩ := ht₁ v hv
      obtain ⟨a₂, ha₂⟩ := ht₂ v hv
      exact ⟨op a₁ a₂, hturns op ha₁ ha₂⟩
    · dsimp only
      rw [he₁ x hx hni hne, he₂ x hx hni hne]
  have h3 : ∀ ψ ∈ Φ, δ ψ ≠ 0 → 3 ≤ #{i : P × Bool | ψ i ≠ 0} := by
    rintro _ ⟨φ, hφt, hφe, rfl⟩ hδ
    have ⟨p, hp⟩ : ∃ p : P, φ (d p) ≠ φ (mate (d p)) :=
      by_contra fun hall => hδ (funext fun p => (hadd0 _ _).2 (by_contra fun hne => hall ⟨p, hne⟩))
    exact three_support h hcl (fun _ hp => (mem_filter.1 hp).2.1) hd hmd hcld hclmd hφt hφe hp
  obtain ⟨B, hBcard, hBspan⟩ := exists_small_span (fun m => funext fun p => h11 (m p))
    Φ hΦ δ h3 (univ : Finset (P × Bool))
  have hB3 : 3 * #B ≤ 2 * #P := by
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm] using hBcard
  obtain ⟨Λ, hΛ⟩ := h.2.2.2.2
  let F : (P → ZMod 2) → (L ⊕ E → ZMod 2) := fun α w => ∑ p : P, α p * f p w
  let bd : (P → ZMod 2) → (T → ZMod 2) := fun α t =>
    ∑ p : P, α p * ((if t.1 = p.1.1 then 1 else 0) + (if t.1 = p.1.2 then 1 else 0))
  let K : (P → ZMod 2) → (T → ZMod 2) × (Fin γ → ZMod 2) := fun α => (bd α, Λ (F α))
  have hK_add : ∀ α₁ α₂, K (α₁ + α₂) = K α₁ + K α₂ := fun α₁ α₂ => by
    have hF : F (α₁ + α₂) = F α₁ + F α₂ := funext fun w => by
      simp only [F, Pi.add_apply, add_mul, sum_add_distrib]
    exact Prod.ext
      (funext fun t => by simp only [K, bd, Pi.add_apply, Prod.fst_add, add_mul, sum_add_distrib])
      (by simp only [K, Prod.snd_add, hF, map_add])
  have hker : ∀ α, K α = 0 → ∃ S ⊆ B, α = ∑ b ∈ S, b := by
    intro α hK0
    have hcyc : IsCycle (G.val.map ports) (F α) := by
      refine ⟨fun u hu => ?_, fun x hx => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hu
        have hlist : ∀ l : List (Port (L ⊕ E)),
            (l.map fun x => F α x.1).sum = ∑ p : P, α p * (l.map fun x => f p x.1).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, F, ← sum_add_distrib, ← mul_add]
        rw [hlist]
        simp_rw [hfv _ v hv]
        by_cases hvT : v ∈ T
        · exact congrFun (congrArg Prod.fst hK0) ⟨v, hvT⟩
        · refine sum_eq_zero fun p _ => ?_
          have hpT := mem_product.1 (mem_filter.1 p.2).1
          simp [show v ≠ p.1.1 from fun e => hvT (e ▸ hpT.1),
            show v ≠ p.1.2 from fun e => hvT (e ▸ hpT.2)]
      · refine sum_eq_zero fun p _ => ?_
        have hne : x.1 ≠ (d p).1 := fun heq => by
          rcases hfst heq with rfl | rfl
          · exact hx (hd p)
          · exact hx (hmd p)
        rw [hfsupp p x fun hm => hx hm.1, if_neg hne, mul_zero]
    obtain ⟨φ, hφ_eq, hφ_turns⟩ := hΛ (F α) hcyc (congrArg Prod.snd hK0)
    have hψΦ : (fun i => φ (portOf i)) ∈ Φ :=
      ⟨φ, fun v hv => hφ_turns _ (Multiset.mem_map_of_mem _ hv), fun x hx hni hne =>
        (hadd0 _ _).1 ((hφ_eq x hx).symm.trans <| sum_eq_zero fun p _ => by
          rw [hfsupp p x fun hm => hni ⟨hm.2.1, hm.2.2⟩, if_neg (hne p), mul_zero]), rfl⟩
    have hδα : δ (fun i => φ (portOf i)) = α := funext fun p => by
      have hplt := (mem_filter.1 p.2).2.1
      have hni : ¬ (d p ∈ allPorts (G.val.map ports) ∧ mate (d p) ∈ allPorts (G.val.map ports) ∧
          cl (mate (d p)) = cl (d p)) := fun hm => by rw [hcld p, hclmd p] at hm; omega
      change φ (d p) + φ (mate (d p)) = α p
      rw [← hφ_eq (d p) (hd p)]
      simp only [F, hfsupp _ (d p) hni]
      rw [sum_eq_single p (fun q _ hqp => by
          simp [show (d p).1 ≠ (d q).1 from fun e => hqp (hd_inj e).symm])
        (fun h => absurd (mem_univ p) h)]
      simp
    simpa [hδα] using hBspan _ hψΦ fun _ _ => mem_univ _
  have hle := zmod2_fiber_bound (fun y => Prod.ext (funext fun _ => h11 _) (funext fun _ => h11 _))
    K hK_add B hker
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card,
    ← pow_add] at hle
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
  omega

end Euler

end GaussianFoundations.Seed.Division
