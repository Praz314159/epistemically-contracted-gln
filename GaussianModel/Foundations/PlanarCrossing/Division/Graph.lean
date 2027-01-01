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

lemma mem_ports {W : Type} {f : ℕ → List (Port W)} {d : Port W} :
    d ∈ allPorts (G.val.map f) ↔ ∃ v ∈ G, d ∈ f v := by
  simp [mem_allPorts]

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
    ((mem_ports (G := G.erase v)).2 ⟨u, mem_erase.2 ⟨ne, hu⟩, du⟩)

lemma wire_cases {n : ℕ → ℕ → ℕ} (hw : Wire ports G n) {v : ℕ} (hv : v ∈ G) (j : ℕ) :
    n v j = v ∨ ∃ e b, (ports v)[j]? = some (.inr e, b) ∧ (.inr e, !b) ∈ ports (n v j) := by
  by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
  · obtain ⟨e, b, he⟩ := ex
    exact .inr ⟨e, b, he, hw.2.1 v hv j e b he⟩
  · exact .inl (hw.2.2 v hv j ex)

theorem exists_wire (h : OnSurface ports G ls γ) : ∃ n, Wire ports G n := by
  have hplace {u v i j : ℕ} {d} (hu : u ∈ G) (hv : v ∈ G)
      (du : (ports u)[i]? = some d) (dv : (ports v)[j]? = some d) : u = v ∧ i = j := by
    obtain rfl := port_owner h hu hv (List.mem_of_getElem? du) (List.mem_of_getElem? dv)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 du
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 dv
    exact ⟨rfl, (nodup_ports h hu).getElem_inj_iff.1 e.symm⟩
  have hpair (v) (hv : v ∈ G) (j : ℕ) : ∃ u ∈ G, ∃ i : ℕ,
      (∀ e b, (ports v)[j]? = some (.inr e, b) → (ports u)[i]? = some (.inr e, !b)) ∧
      ((∀ e b, (ports v)[j]? ≠ some (.inr e, b)) → u = v ∧ i = j) := by
    by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
    · obtain ⟨e, b, he⟩ := ex
      obtain ⟨u, hu, m⟩ := mem_ports.1 (edge_mate h.2.2.2.1 (mem_ports.2 ⟨v, hv, List.mem_of_getElem? he⟩))
      obtain ⟨i, hi⟩ := List.getElem?_of_mem m
      exact ⟨u, hu, i, fun _ _ e' => by cases he.symm.trans e'; exact hi, fun no => (no _ _ he).elim⟩
    · exact ⟨v, hv, j, fun e b he => (ex e b he).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose! n hmem m hedge hidle using hpair
  let f (x : ℕ × ℕ) := (n x.1 x.2, m x.1 x.2)
  have hinv (x) (hx : x ∈ G ×ˢ range 3) : f x ∈ G ×ˢ range 3 ∧ f (f x) = x := by
    obtain ⟨v, j⟩ := x
    simp only [f, mem_product, mem_range, Prod.mk.injEq] at hx ⊢
    by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
    · obtain ⟨e, b, he⟩ := ex
      have hn := hmem v hx.1 j
      have e1 := hedge v hx.1 j e b he
      exact ⟨⟨hn, (List.getElem?_eq_some_iff.1 e1).1.trans_le (h.1 _ hn)⟩,
        hplace (hmem _ hn _) hx.1 (hedge _ hn _ _ _ e1) (by simpa using he)⟩
    · simp [hidle v hx.1 j ex, hx]
  refine ⟨n, ⟨fun v hv j _ => hmem v hv j, fun F => ?_⟩,
    fun v hv j e b he => List.mem_of_getElem? (hedge v hv j e b he),
    fun v hv j no => (hidle v hv j no).1⟩
  rw [← sum_product', ← sum_product']
  exact sum_nbij' f f (fun x hx => (hinv x hx).1) (fun x hx => (hinv x hx).1)
    (fun x hx => (hinv x hx).2) (fun x hx => (hinv x hx).2)
    fun x hx => congrArg (fun y : ℕ × ℕ => F y.1 (n x.1 x.2)) (hinv x hx).2.symm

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

private lemma link_pos {A B : ℕ} :
    0 < link G n c A B ↔ ∃ v ∈ G, ∃ j < 3, c v = A ∧ c (n v j) = B := by
  simp only [link, Finset.sum_pos_iff, mem_range]
  grind

private lemma classMass_pos {A : ℕ} (hA : A ∈ G.image c) : 0 < classMass G n g c A := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact Finset.sum_pos_iff.2 ⟨v, hv, by simp⟩

lemma rk_mod {A : ℕ} (hA : A < N) : rk G n g N c A % N = A := by
  simp [rk, Nat.mod_eq_of_lt hA]

private lemma rk_inj {A B : ℕ} (hA : A < N) (hB : B < N)
    (heq : rk G n g N c A = rk G n g N c B) : A = B := by
  rw [← rk_mod (G := G) (n := n) (g := g) (c := c) hA, heq, rk_mod hB]

private lemma mass_eq (h : Symm3 G n) {r : ℕ → ℕ → ℕ} {t : ℕ} (hr : ∀ v ∈ G, r v t % N = c v) (A : ℕ) :
    mass g N G r (fun v j => r (n v j)) t A = classMass G n g c A :=
  sum_congr rfl fun v hv => by
    dsimp only
    rw [hr v hv, sum_congr rfl fun j hj => by rw [hr _ (h.1 v hv j (mem_range.1 hj))]]

lemma sum_link (h : Symm3 G n) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ v ∈ G, ∑ j ∈ range 3, F (c v) (c (n v j)) =
      ∑ A ∈ G.image c, ∑ B ∈ G.image c, link G n c A B * F A B := by
  simp only [link, sum_mul, ite_mul, one_mul, zero_mul, ite_and]
  simp_rw [sum_comm (s := G.image c) (t := G), sum_comm (s := G.image c) (t := range 3)]
  exact sum_congr rfl fun v hv => sum_congr rfl fun j hj => by
    simp [mem_image_of_mem c hv, mem_image_of_mem c (h.1 v hv j (mem_range.1 hj))]

lemma classMass_eq (h : Symm3 G n) (g : ℕ) (c : ℕ → ℕ) {A : ℕ} (hA : A ∈ G.image c) :
    classMass G n g c A =
      #{v ∈ G | c v = A} + g * ∑ B ∈ G.image c, if B = A then 0 else link G n c A B := by
  have := sum_link h c fun A' B => if A' = A then (if B = A then 0 else 1) else 0
  simp only [mul_ite, mul_zero, mul_one, ← ite_sum_zero, sum_ite_eq', ite_eq_left hA] at this
  rw [← this, card_filter, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by split_ifs <;> simp

lemma exists_move (hN : ∀ A ∈ G.image c, A < N) : ∃ π, IsMove G n g N c π := by
  let ρ := rk G n g N c
  let R (A B : ℕ) := classMass G n g c A ≤ 12 * g * link G n c A B
  have hker : ∀ S : Finset ℕ, ∃ K ⊆ S, ∀ A ∈ S, A ∈ K ↔ ∀ B ∈ K, R A B → ρ B ≤ ρ A := fun S => by
    induction S using Finset.induction_on_min_value ρ with
    | empty => exact ⟨∅, by simp⟩
    | insert a S ha hmin ih =>
      obtain ⟨K, hK, h⟩ := ih
      by_cases hs : ∀ B ∈ K, R a B → ρ B ≤ ρ a
      · exact ⟨insert a K, insert_subset_insert _ hK, by grind⟩
      · exact ⟨K, hK.trans (subset_insert _ _), by grind⟩
  obtain ⟨K, hK, h⟩ := hker (G.image c)
  choose π h1 h2 using fun A => exists_max_image (insert A (K.filter (R A))) ρ (insert_nonempty _ _)
  simp only [mem_insert, mem_filter] at h1 h2
  have hstay (A) (hA : A ∈ K) : π A = A := (h1 A).elim id fun e =>
    rk_inj (hN _ (hK e.1)) (hN _ (hK hA)) (le_antisymm ((h A (hK hA)).1 hA _ e.1 e.2) (h2 _ _ (.inl rfl)))
  refine ⟨π, fun A hA => (h1 A).elim (fun e => e.symm ▸ hA) fun e => hK e.1,
    fun A _ => (h1 A).elim (fun e => by simp [e]) fun e => hstay _ e.1,
    fun A _ e => ((h1 A).resolve_left e).2, fun A _ => h2 _ _ (.inl rfl),
    fun A _ B hB e l => h2 _ _ (.inr ⟨(h B hB).2 fun C hC l' => by simpa [e] using h2 B C (.inr ⟨hC, l'⟩), l⟩)⟩

lemma move_props (h : Symm3 G n) (hm : IsMove G n g N c π) (hN : ∀ A ∈ G.image c, A < N) :
    (Conn G n c → Conn G n (π ∘ c)) ∧
    (∀ B, classMass G n g (π ∘ c) B ≤ 13 * classMass G n g c B) ∧
    ∀ {t : ℕ} {r : ℕ → ℕ → ℕ}, (∀ v, r v t = rk G n g N c (c v)) →
      (∀ v ∈ G, r v (t + 1) % N = π (c v)) →
      ∀ v ∈ G, Step g N G r (fun v j => r (n v j)) t v := by
  obtain ⟨hmem, hidem, hleans, hle, hbest⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hc1, hc2, hc3⟩
    have key (v) (hv : v ∈ G) : π (c v) ∈ G ∧ c (π (c v)) = π (c v) := by
      obtain ⟨u, hu, e⟩ := mem_image.1 (hmem _ (mem_image_of_mem c hv))
      exact e ▸ ⟨hc1 u hu, hc2 u hu⟩
    refine ⟨fun v hv => (key v hv).1, fun v hv => by simp [(key v hv).2, hidem _ (mem_image_of_mem c hv)],
      fun P hP v hv => ?_⟩
    have old := hc3 P fun u hu j hj e => hP u hu j hj (congrArg π e)
    have hA := mem_image_of_mem c hv
    by_cases e : π (c v) = c v
    · simpa [e] using old v hv
    obtain ⟨u, hu, j, hj, e1, e2⟩ := link_pos.1
      (Nat.pos_of_mul_pos_left ((classMass_pos hA).trans_le (hleans _ hA e)))
    rw [old v hv, Function.comp, ← e2, ← e1, ← old u hu, ← old _ (h.1 u hu j hj)]
    exact hP u hu j hj (by simp [e1, e2, hidem _ hA])
  · intro B
    by_cases hB : B ∈ G.image c
    · calc classMass G n g (π ∘ c) B
          ≤ ∑ A ∈ G.image c, if π A = B then classMass G n g c A else 0 := by
            simp only [classMass, ite_sum_zero]; rw [sum_comm]
            refine sum_le_sum fun v hv => le_trans ?_
              (single_le_sum (fun _ _ => Nat.zero_le _) (mem_image_of_mem c hv))
            simp only [Function.comp, ite_true]
            split_ifs with e
            · gcongr with j; grind
            · rfl
        _ ≤ ∑ A ∈ G.image c, ((if A = B then classMass G n g c B else 0) +
              12 * g * if A = B then 0 else link G n c B A) :=
            sum_le_sum fun A hA => by have := hleans A hA; rw [link_comm h c B A]; grind
        _ ≤ _ := by
            rw [sum_add_distrib, sum_ite_eq', ite_eq_left hB, ← mul_sum, mul_assoc]
            linarith [classMass_eq h g c hB]
    · rw [classMass, sum_eq_zero fun v hv =>
        if_neg fun e : (π ∘ c) v = B => hB (e ▸ hmem _ (mem_image_of_mem c hv))]
      exact Nat.zero_le _
  · intro t r h0 h1 v hv
    have nm (u) (hu : u ∈ G) : r u t % N = c u := by rw [h0, rk_mod (hN _ (mem_image_of_mem c hu))]
    have hp (A B) (hB : B ∈ G.image c) :
        pull N G r (fun u j => r (n u j)) t A (rk G n g N c B) = if π B = B then link G n c A B else 0 := by
      simp only [pull, link, ite_sum_zero]
      refine sum_congr rfl fun u hu => sum_congr rfl fun j hj => ?_
      have hn := h.1 u hu j (mem_range.1 hj)
      have := rk_inj (G := G) (n := n) (g := g) (c := c) (hN _ (mem_image_of_mem c hn)) (hN B hB)
      rw [nm u hu]; simp only [h0, h1 _ hn, rk_mod (hN B hB)]; clear * - this; grind
    have hA := mem_image_of_mem c hv
    have hB := hmem _ hA
    simp only [Step, Choice, mass_eq h nm, nm v hv]
    refine ⟨?_, rk G n g N c (π (c v)), ?_, by rw [h1 v hv, rk_mod (hN _ hB)], ?_⟩
    · rw [h0, rk, add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt (hN _ hA)),
        Nat.div_eq_of_lt (hN _ hA), zero_add]
    · rw [hp _ _ hB, ite_eq_left (hidem _ hA), h0]
      exact (eq_or_ne (π (c v)) (c v)).imp (congrArg _) (hleans _ hA)
    · rintro B (rfl | l)
      · exact h0 v ▸ hle _ hA
      have pos := Nat.pos_of_mul_pos_left ((classMass_pos hA).trans_le l)
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ G, r u t = B := by
        by_contra no
        refine pos.ne' (sum_eq_zero fun u hu => ite_eq_right_iff.2 fun _ =>
          sum_eq_zero fun j hj => ite_eq_right fun e => no ⟨_, h.1 u hu j (mem_range.1 hj), e.1⟩)
      have hC := mem_image_of_mem c hu
      rw [h0, hp _ _ hC] at pos l
      split_ifs at pos l with e
      · exact h0 u ▸ hbest _ hA _ hC e l
      · omega

lemma move_cut_le (h : Symm3 G n) (hm : IsMove G n g N c π) (hN : ∀ A ∈ G.image c, A < N)
    {γ Q : ℕ} (hs : Sparse G n c γ) (hQ : ∀ A, classMass G n g c A ≤ Q) :
    24 * (g * cut G n (π ∘ c)) ≤ 23 * (g * cut G n c) + (G.card + γ * Q) := by
  let V := G.image c; let m := classMass G n g c; let L := link G n c
  have hcut (f : ℕ → ℕ) : cut G n (f ∘ c) = ∑ A ∈ V, ∑ B ∈ V, if f B = f A then 0 else L A B := by
    simpa only [mul_ite, mul_zero, mul_one, cut, Function.comp] using
      sum_link h c fun A B => if f B = f A then 0 else 1
  have e0 : cut G n c = ∑ A ∈ V, ∑ B ∈ V, if B = A then 0 else L A B := hcut id
  have em : ∑ A ∈ V, m A = G.card + g * cut G n c := by
    rw [sum_congr rfl fun A => classMass_eq h g c, sum_add_distrib, ← card_eq_sum_card_image, ← mul_sum, e0]
  have hlayer (x : ℕ) (hx : x ≤ Q) : ∑ l ∈ range Q, (if l < x then 1 else 0) = x := by
    rw [← card_filter, show (range Q).filter (· < x) = range x by ext; simp; omega, card_range]
  have light : ∑ A ∈ V, ∑ B ∈ V, (if A ≠ B ∧ 0 < L A B then min (m A) (m B) else 0) ≤
      6 * (G.card + g * cut G n c + γ * Q) := by
    calc _ = ∑ l ∈ range Q, ∑ A ∈ V with l < m A, ∑ B ∈ V with l < m B,
            if A ≠ B ∧ 0 < L A B then 1 else 0 := by
          simp only [sum_filter, ite_sum_zero]
          rw [sum_comm (s := range Q)]
          refine sum_congr rfl fun A _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun B _ => ?_
          by_cases hR : A ≠ B ∧ 0 < L A B
          · rw [← hlayer (min (m A) (m B)) ((min_le_left _ _).trans (hQ A))]
            simp [hR, lt_min_iff, ite_and]
          · simp [hR]
      _ ≤ ∑ l ∈ range Q, 6 * ((V.filter (l < m ·)).card + γ) := sum_le_sum fun l _ => hs _
      _ = _ := by
          simp only [← mul_sum, sum_add_distrib, card_filter]
          rw [sum_comm, sum_congr rfl fun A _ => hlayer _ (hQ A), em]
          simp [mul_comm]
  let σ (A B : ℕ) := if π A = B then (if π A = A then 0 else L A B) else 0
  let μ (A B : ℕ) := if π A = A then 0 else if B = A then 0 else L A B
  have h1 : cut G n (π ∘ c) + ∑ A ∈ V, ∑ B ∈ V, (σ A B + σ B A) ≤ cut G n c := by
    simp only [hcut π, e0, ← sum_add_distrib]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    have i1 := hm.2.1 A hA; have i2 := hm.2.1 B hB
    simp only [σ, L, link_comm h c B A]; clear * - i1 i2; grind
  have h2 : g * ∑ A ∈ V, ∑ B ∈ V, μ A B ≤ 12 * g * ∑ A ∈ V, ∑ B ∈ V, σ A B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun A hA => ?_
    by_cases e : π A = A
    · simp [μ, e]
    · simp only [σ, μ, V, ite_eq_right e, sum_ite_eq, hm.1 A hA, ite_true]
      refine le_trans ?_ (hm.2.2.1 A hA e)
      rw [classMass_eq h g c hA]; exact Nat.le_add_left ..
  have h3 : 12 * g * cut G n c ≤ 12 * g * ∑ A ∈ V, ∑ B ∈ V, (μ A B + μ B A) +
      ∑ A ∈ V, ∑ B ∈ V, if A ≠ B ∧ 0 < L A B then min (m A) (m B) else 0 := by
    simp only [e0, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    by_cases hR : A ≠ B ∧ 0 < L A B
    · rw [ite_eq_right hR.1.symm, ite_eq_left hR]
      by_cases st : π A = A ∧ π B = B
      · have b1 := hm.2.2.2.2 A hA B hB st.2
        have b2 := hm.2.2.2.2 B hB A hA st.1
        rw [st.1] at b1; rw [st.2, link_comm h c B A] at b2
        have ne := mt (rk_inj (G := G) (n := n) (g := g) (c := c) (hN B hB) (hN A hA)) hR.1.symm
        have mono (X Y) (hX : X < N) (l : m X < m Y) : rk G n g N c X < rk G n g N c Y := by
          simp only [rk, m]; nlinarith
        have m1 := mono A B (hN A hA); have m2 := mono B A (hN B hB)
        refine le_add_left ?_
        dsimp only [m, L] at *; clear * - b1 b2 ne m1 m2; omega
      · refine le_add_right (Nat.mul_le_mul_left _ ?_)
        simp only [μ, L, link_comm h c B A]; clear * - st hR; grind
    · rcases (show B = A ∨ L A B = 0 by omega) with rfl | h0
      · simp
      · simp [h0]
  simp only [sum_add_distrib] at h1 h3
  rw [sum_comm (f := fun A B => σ B A)] at h1; rw [sum_comm (f := fun A B => μ B A)] at h3
  linarith [Nat.mul_le_mul_left g h1]

theorem solves_unique (h : Symm3 G n) {p : Par} {r r' : ℕ → ℕ → ℕ}
    (hr : Solves G n p r) (hr' : Solves G n p r') :
    ∀ v ∈ G, ∀ t ≤ p.s, r v t = r' v t := by
  let g := 2 ^ p.k; let N := 2 ^ p.a
  let nb := fun v j => r (n v j); let nb' := fun v j => r' (n v j)
  have hstep {t} (ht : t < p.s) (e : ∀ v ∈ G, r v t % N = r' v t % N) :
      ∀ v ∈ G, r v t = r' v t ∧ r v (t + 1) % N = r' v (t + 1) % N := by
    have hm (A) : mass g N G r nb t A = mass g N G r' nb' t A :=
      (mass_eq h e A).trans (mass_eq h (fun _ _ => rfl) A).symm
    have e1 (v) (hv : v ∈ G) : r v t = r' v t := Nat.ext_div_mod (n := N)
      (by rw [(hr.2.1 t ht v hv).1, (hr'.2.1 t ht v hv).1, hm, e v hv]) (e v hv)
    refine fun v hv => ⟨e1 v hv, ?_⟩
    by_contra bad
    obtain ⟨v, hv, top⟩ := exists_max_image (G.filter fun v => r v (t + 1) % N ≠ r' v (t + 1) % N)
      (r · t) ⟨v, mem_filter.2 ⟨hv, bad⟩⟩
    obtain ⟨hv, bad⟩ := mem_filter.1 hv
    have key (B) (hB : r v t ≤ B) : Choice g N G r nb t v B ↔ Choice g N G r' nb' t v B := by
      obtain rfl | hB := hB.eq_or_lt
      · exact iff_of_true (.inl rfl) (.inl (e1 v hv))
      have hp (A) : pull N G r nb t A B = pull N G r' nb' t A B :=
        sum_congr rfl fun u hu => if_congr (by rw [e u hu])
          (sum_congr rfl fun j hj => if_congr (by
            have hn := h.1 u hu j (mem_range.1 hj)
            dsimp only [nb, nb']; rw [← e1 _ hn]
            exact and_congr_right fun eB => by
              rw [show r (n u j) (t + 1) % N = r' (n u j) (t + 1) % N from
                by_contra fun ne => (top _ (mem_filter.2 ⟨hn, ne⟩)).not_gt (eB ▸ hB)]) rfl rfl) rfl
      rw [Choice, Choice, hp, hm, e1 v hv]
    obtain ⟨B, c1, n1, m1⟩ := (hr.2.1 t ht v hv).2
    obtain ⟨B', c2, n2, m2⟩ := (hr'.2.1 t ht v hv).2
    exact bad (by rw [n1, n2, le_antisymm (m2 B ((key B (m1 _ (.inl rfl))).1 c1))
      (m1 B' ((key B' (m2 _ (.inl (e1 v hv)))).2 c2))])
  have hmod (t) (ht : t ≤ p.s) : ∀ v ∈ G, r v t % N = r' v t % N := by
    induction t with
    | zero => exact fun v hv => by rw [hr.1 v hv, hr'.1 v hv]
    | succ t ih => exact fun v hv => (hstep ht (ih (by omega)) v hv).2
  intro v hv t ht
  obtain rfl | lt := ht.eq_or_lt
  · simpa only [N, Nat.mod_eq_of_lt (hr.2.2 v hv), Nat.mod_eq_of_lt (hr'.2.2 v hv)] using hmod _ ht v hv
  · exact (hstep lt (hmod t ht) v hv).1

theorem exists_history (h : Symm3 G n) {p : Par} {γ : ℕ}
    (hG : ∀ v ∈ G, v < 2 ^ p.a) (hs : ∀ c, Conn G n c → Sparse G n c γ) :
    ∃ r, Solves G n p r ∧
      (∀ v ∈ G, ∀ t, r v t < 2 ^ p.d) ∧
      (∀ v ∈ G, ∀ t ≤ p.s, r v t % 2 ^ p.a ∈ G ∧ r (r v t % 2 ^ p.a) p.s = r v p.s) ∧
      Conn G n (r · p.s) ∧
      (∀ A, #{v ∈ G | r v p.s = A} ≤ p.Q) ∧
      2 ^ p.k * cut G n (r · p.s) ≤ 2 * G.card + γ * p.Q := by
  have hN {c} (hc : Conn G n c) : ∀ A ∈ G.image c, A < 2 ^ p.a :=
    forall_mem_image.2 fun v hv => hG _ (hc.1 v hv)
  choose! π hπ using fun c (hc : Conn G n c) => exists_move (G := G) (n := n) (g := 2 ^ p.k) (hN hc)
  obtain ⟨c, c0, cs⟩ : ∃ c : ℕ → ℕ → ℕ, c 0 = id ∧ ∀ t, c (t + 1) = π (c t) ∘ c t :=
    ⟨fun t => Nat.rec id (fun _ f => π f ∘ f) t, rfl, fun _ => rfl⟩
  have hc (t) : Conn G n (c t) := by
    induction t with
    | zero => rw [c0]; exact ⟨fun _ hv => hv, fun _ _ => rfl, fun _ _ _ _ => .rfl⟩
    | succ t ih => exact cs t ▸ (move_props h (hπ _ ih) (hN ih)).1 ih
  have hmp (t) := move_props h (hπ _ (hc t)) (hN (hc t))
  have three (P : ℕ → Prop) [DecidablePred P] : ∑ j ∈ range 3, (if P j then 0 else 1) ≤ 3 :=
    sum_le_card_nsmul (range 3) _ 1 fun _ _ => by split_ifs <;> simp
  have grow (t A) : classMass G n (2 ^ p.k) (c t) A ≤ 2 ^ (p.k + 2 + 4 * t) := by
    induction t with
    | zero =>
      simp only [c0, classMass, id, sum_ite_eq', mul_zero, add_zero, pow_add]
      split_ifs <;> nlinarith [three (n A · = A), Nat.two_pow_pos p.k]
    | succ t ih =>
      have := (hmp t).2.1 A
      rw [cs, mul_add, ← add_assoc, pow_add]; omega
  have hQ (t) (ht : t ≤ p.s) (A) : classMass G n (2 ^ p.k) (c t) A ≤ p.Q :=
    (grow t A).trans (Nat.pow_le_pow_right two_pos (by rw [Par.s] at ht; omega))
  have shrink (t) (ht : t ≤ p.s) : 24 ^ t * (2 ^ p.k * cut G n (c t)) ≤
      23 ^ t * 2 ^ (p.k + 2) * G.card + 24 ^ t * (G.card + γ * p.Q) := by
    induction t with
    | zero =>
      have : cut G n (c 0) ≤ G.card * 3 := sum_le_card_nsmul _ _ 3 fun v _ => three _
      refine le_add_right ?_; rw [pow_add]; nlinarith [Nat.two_pow_pos p.k]
    | succ t ih =>
      have := Nat.mul_le_mul_left (24 ^ t)
        (move_cut_le h (hπ _ (hc t)) (hN (hc t)) (hs _ (hc t)) (hQ t (by omega)))
      rw [cs, pow_succ 24, pow_succ 23]; linarith [ih (by omega)]
  have lt (t v) (hv : v ∈ G) : c t v < 2 ^ p.a := hG _ ((hc t).1 v hv)
  let r (v t : ℕ) : ℕ := if t < p.s then rk G n (2 ^ p.k) (2 ^ p.a) (c t) (c t v) else c t v
  have nm (t v) (hv : v ∈ G) : r v t % 2 ^ p.a = c t v := by
    dsimp only [r]; split_ifs
    exacts [rk_mod (lt t v hv), Nat.mod_eq_of_lt (lt t v hv)]
  have rs (v) : r v p.s = c p.s v := if_neg (lt_irrefl _)
  refine ⟨r, ⟨fun v hv => by rw [nm 0 v hv, c0, id], fun t ht => (hmp t).2.2
    (fun _ => if_pos ht) fun v hv => by rw [nm (t + 1) v hv, cs]; rfl, fun v hv => rs v ▸ lt p.s v hv⟩,
    fun v hv t => ?_, fun v hv t ht => ?_, by simpa only [rs] using hc p.s, fun A => ?_, ?_⟩
  · dsimp only [r]; rw [Par.d, pow_succ, pow_add, ← Par.Q, rk]
    have pos : 0 < p.Q := Nat.two_pow_pos _
    split_ifs with ht
    · nlinarith [hQ t ht.le (c t v), lt t v hv]
    · nlinarith [lt t v hv]
  · rw [nm t v hv, rs, rs]
    refine ⟨(hc t).1 v hv, ?_⟩
    generalize p.s = s at ht
    induction s, ht using Nat.le_induction with
    | base => exact (hc t).2.1 v hv
    | succ s _ ih => simp only [cs, Function.comp, ih]
  · rw [card_filter]; exact (sum_le_sum fun v _ => by rw [rs]; split_ifs <;> simp).trans (hQ _ le_rfl A)
  · have hpow : 23 ^ p.s * 2 ^ (p.k + 2) ≤ 24 ^ p.s := by
      rw [Par.s, pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
    exact Nat.le_of_mul_le_mul_left
      (by simp only [rs]; linarith [shrink _ le_rfl, Nat.mul_le_mul_right G.card hpow])
      (pow_pos (by norm_num : 0 < 24) p.s)

end Contraction

/-! ### Elementary `ZMod 2` Euler sparsity -/

section Euler

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

private lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert
private lemma z2_self (a : ZMod 2) : a + a = 0 := by decide +revert
private lemma z2_tri (a b c : ZMod 2) : (a + b) + (b + c) = a + c := by decide +revert

private lemma port_eq_or_mate {W : Type} {x y : Port W} (e : x.1 = y.1) : x = y ∨ x = mate y := by
  rcases x with ⟨_, _ | _⟩ <;> rcases y with ⟨_, _ | _⟩ <;> simpa [mate] using e

lemma exists_small_span {σ M : Type} [Fintype σ] [AddCommGroup M] (h2 : ∀ m : M, m + m = 0)
    (Φ : Set (σ → ZMod 2))
    (hΦ : ∀ op : ZMod 2 → ZMod 2 → ZMod 2, ∀ φ ∈ Φ, ∀ ψ ∈ Φ, (fun i => op (φ i) (ψ i)) ∈ Φ)
    (δ : (σ → ZMod 2) →+ M) (h3 : ∀ φ ∈ Φ, δ φ ≠ 0 → 3 ≤ #{i | φ i ≠ 0}) (U : Finset σ) :
    ∃ B : Finset M, 3 * #B ≤ #U ∧
      ∀ φ ∈ Φ, (∀ i, φ i ≠ 0 → i ∈ U) → ∃ S ⊆ B, δ φ = ∑ b ∈ S, b := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases! split : ∃ χ ∈ Φ, ∃ i ∈ U, ∃ j ∈ U, χ i = 0 ∧ χ j ≠ 0
    · obtain ⟨χ, hχ, i, hi, j, hj, ei, ej⟩ := split
      obtain ⟨B, b1, b2⟩ := ih (U.filter (χ · = 0)) (filter_ssubset.2 ⟨j, hj, ej⟩)
      obtain ⟨C, c1, c2⟩ := ih (U.filter (¬ χ · = 0)) (filter_ssubset.2 ⟨i, hi, not_not.2 ei⟩)
      refine ⟨B ∪ C, by linarith [card_union_le B C, card_filter_add_card_filter_not (s := U) (χ · = 0)],
        fun φ hφ hU => ?_⟩
      let φ₁ : σ → ZMod 2 := fun k => if χ k = 0 then φ k else 0
      let φ₂ : σ → ZMod 2 := fun k => if χ k = 0 then 0 else φ k
      obtain ⟨S₁, hS₁, e1⟩ := b2 φ₁ (hΦ (fun a b => if b = 0 then a else 0) φ hφ χ hχ) (by grind)
      obtain ⟨S₂, hS₂, e2⟩ := c2 φ₂ (hΦ (fun a b => if b = 0 then 0 else a) φ hφ χ hχ) (by grind)
      have hsplit : φ₁ + φ₂ = φ := funext fun k => by simp only [Pi.add_apply, φ₁, φ₂]; split_ifs <;> simp
      refine ⟨symmDiff S₁ S₂, symmDiff_subset_union.trans (union_subset_union hS₁ hS₂), ?_⟩
      rw [← hsplit, map_add, e1, e2, Finset.symmDiff_def,
        ← sum_sdiff (inter_subset_left (s₁ := S₁) (s₂ := S₂)),
        ← sum_sdiff (inter_subset_right (s₁ := S₁) (s₂ := S₂)),
        sdiff_inter_self_left, sdiff_inter_self_right,
        add_add_add_comm, h2, add_zero, sum_union disjoint_sdiff_sdiff]
    by_cases! ex : ∃ χ ∈ Φ, (∀ i, χ i ≠ 0 → i ∈ U) ∧ δ χ ≠ 0
    · obtain ⟨χ, hχ, hχU, ne⟩ := ex
      let b := δ fun i => if i ∈ U then 1 else 0
      refine ⟨{b}, (h3 χ hχ ne).trans (card_le_card (by grind)), fun φ hφ hU => ?_⟩
      obtain rfl | ne := eq_or_ne φ 0
      · exact ⟨∅, empty_subset _, by simp⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
      refine ⟨{b}, subset_rfl, (sum_singleton id b).symm ▸ congrArg δ (funext fun i => ?_)⟩
      split_ifs with hi
      · exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ fun e => hj (split φ hφ i hi j (hU j hj) e)
      · exact by_contra fun e => hi (hU i e)
    · exact ⟨∅, by simp, fun φ hφ hU => ⟨∅, subset_rfl, by simp [ex φ hφ hU]⟩⟩

lemma another_port (h : OnSurface ports G ls γ) {φ : Port (L ⊕ E) → ZMod 2}
    (hφ : ∀ v ∈ G, ∃ a, Turns φ a (ports v) a) {c : ℕ → ℕ} {cl : Port (L ⊕ E) → ℕ}
    (hcl : ∀ v ∈ G, ∀ d ∈ ports v, cl d = c v) {d} (hd : d ∈ allPorts (G.val.map ports))
    (h1 : φ d ≠ φ (mate d)) (h2 : cl (mate d) ≠ cl d) :
    ∃ d' ∈ allPorts (G.val.map ports), d' ≠ d ∧ cl d' = cl d ∧ φ d' ≠ φ (mate d') ∧
      ¬ (mate d' ∈ allPorts (G.val.map ports) ∧ cl (mate d') = cl d') := by
  by_contra! no
  have hturns : ∀ {v : List (Port (L ⊕ E))} {a b}, Turns φ a v b →
      (v.map fun x => φ x + φ (mate x)).sum = a + b := fun {v} => by
    induction v with
    | nil => rintro a b rfl; exact (z2_self a).symm
    | cons x v ih => rintro a b ⟨rfl, hv⟩; rw [List.map_cons, List.sum_cons, ih hv, z2_tri]
  let S := ((G.filter (c · = cl d)).biUnion fun v => (ports v).toFinset).filter fun x => φ x ≠ φ (mate x)
  have mem (x) : x ∈ S ↔ x ∈ allPorts (G.val.map ports) ∧ cl x = cl d ∧ φ x ≠ φ (mate x) := by
    simp only [S, mem_filter, mem_biUnion, List.mem_toFinset, mem_ports]; grind
  have s0 : ∑ x ∈ S, (φ x + φ (mate x)) = 0 := by
    rw [sum_filter, sum_biUnion fun u hu v hv ne => disjoint_left.2 fun x a b =>
      ne (port_owner h (mem_filter.1 hu).1 (mem_filter.1 hv).1 (List.mem_toFinset.1 a) (List.mem_toFinset.1 b))]
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨a, ha⟩ := hφ v (mem_filter.1 hv).1
    rw [sum_congr rfl fun x _ => ite_eq_left_iff.2 fun n => ((zmod2_add_eq_zero _ _).2 (not_not.1 n)).symm,
      List.sum_toFinset _ (nodup_ports h (mem_filter.1 hv).1), hturns ha, z2_self]
  have s1 : ∑ x ∈ S.erase d, (φ x + φ (mate x)) = 0 := by
    refine sum_involution (fun x _ => mate x) (fun x _ => (zmod2_add_eq_zero _ _).2 (by simp [add_comm]))
      (fun x _ _ => mate_ne x) (fun x hx => ?_) fun x _ => mate_mate x
    simp only [mem_erase, mem, mate_mate] at hx ⊢
    obtain ⟨a, b⟩ := no x hx.2.1 hx.1 hx.2.2.1 hx.2.2.2
    exact ⟨fun e => h2 (by rw [← e, mate_mate, b]), a, b.trans hx.2.2.1, hx.2.2.2.symm⟩
  rw [← add_sum_erase _ _ ((mem d).2 ⟨hd, rfl, h1⟩), s1, add_zero, zmod2_add_eq_zero] at s0
  exact h1 s0

private def bd {W : Type} (ports : ℕ → List (Port W)) (f : W → ZMod 2) (v : ℕ) : ZMod 2 :=
  ((ports v).map fun x => f x.1).sum

private lemma bd_add (h : OnSurface ports G ls γ) (f₁ f₂ : L ⊕ E → ZMod 2) {v} (hv : v ∈ G) :
    bd ports (f₁ + f₂) v = bd ports f₁ v + bd ports f₂ v := by
  simp only [bd, ← List.sum_toFinset _ (nodup_ports h hv), Pi.add_apply, sum_add_distrib]

private lemma bd_single (h : OnSurface ports G ls γ) {p : Port (L ⊕ E)} {v₁ v₂ : ℕ}
    (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G) (hp₁ : p ∈ ports v₁) (hp₂ : mate p ∈ ports v₂) {v} (hv : v ∈ G) :
    bd ports (Pi.single p.1 1) v = (if v = v₁ then 1 else 0) + (if v = v₂ then 1 else 0) := by
  have e (y : Port (L ⊕ E)) : (Pi.single p.1 1 : L ⊕ E → ZMod 2) y.1 =
      (if y = p then 1 else 0) + if y = mate p then 1 else 0 := by
    rcases y with ⟨_, _ | _⟩ <;> rcases p with ⟨_, _ | _⟩ <;> simp [Pi.single_apply]
  rw [bd, ← List.sum_toFinset _ (nodup_ports h hv), sum_congr rfl fun y _ => e y, sum_add_distrib]
  simp [show p ∈ ports v ↔ v = v₁ from ⟨fun m => port_owner h hv hv₁ m hp₁, (· ▸ hp₁)⟩,
    show mate p ∈ ports v ↔ v = v₂ from ⟨fun m => port_owner h hv hv₂ m hp₂, (· ▸ hp₂)⟩]

private lemma zmod2_fiber_bound {α β : Type} [Fintype α] [Fintype β] [AddCommGroup β]
    (K : (α → ZMod 2) →+ β) (B : Finset (α → ZMod 2))
    (hker : ∀ x, K x = 0 → ∃ S ⊆ B, x = ∑ b ∈ S, b) :
    2 ^ Fintype.card α ≤ Fintype.card β * 2 ^ #B := by
  let rep (y : β) : α → ZMod 2 := if hy : ∃ x, K x = y then hy.choose else 0
  have hsurj : Function.Surjective fun z : β × B.powerset => rep z.1 + ∑ b ∈ z.2.1, b := fun x => by
    have hrep : K (rep (K x)) = K x := by
      have hex : ∃ x', K x' = K x := ⟨x, rfl⟩
      simpa [rep, hex] using hex.choose_spec
    obtain ⟨S, hSB, hS⟩ := hker (x - rep (K x)) (by rw [map_sub, hrep, sub_self])
    exact ⟨(K x, ⟨S, mem_powerset.2 hSB⟩), by dsimp only; rw [← hS, add_sub_cancel]⟩
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, ZMod.card, card_powerset] using
    Fintype.card_le_of_surjective _ hsurj

/-- Elementary `ZMod 2` fiber-counting Euler bound: `2 ^ #P ≤ 2 ^ (#T + γ + #B)` with `3 * #B ≤ 2 * #P`. -/
theorem sparse (h : OnSurface ports G ls γ) {n : ℕ → ℕ → ℕ} (hw : Wire ports G n)
    (c : ℕ → ℕ) (hc : Conn G n c) : Sparse G n c γ := by
  intro T
  let AP := allPorts (G.val.map ports)
  let P : Finset (ℕ × ℕ) := (T ×ˢ T).filter fun p => p.1 < p.2 ∧ 0 < link G n c p.1 p.2
  have hsum_eq : ∑ A ∈ T, ∑ B ∈ T, (if A ≠ B ∧ 0 < link G n c A B then 1 else 0) = 2 * #P := by
    let F (A B : ℕ) := if A < B ∧ 0 < link G n c A B then 1 else 0
    have hsplit (A B) : (if A ≠ B ∧ 0 < link G n c A B then 1 else 0) = F A B + F B A := by
      simp only [F, link_comm hw.1 c B A]; split_ifs <;> omega
    simp_rw [hsplit, sum_add_distrib]
    rw [sum_comm (s := T) (f := fun A B => F B A), ← two_mul, ← sum_product', ← card_filter]
  rw [hsum_eq]
  choose! o ho1 ho2 using fun d => (mem_ports (G := G) (f := ports) (d := d)).1
  let cl : Port (L ⊕ E) → ℕ := c ∘ o
  have hcl (v) (hv : v ∈ G) (x) (hx : x ∈ ports v) : cl x = c v :=
    have m := mem_ports.2 ⟨v, hv, hx⟩; congrArg c (port_owner h (ho1 x m) hv (ho2 x m) hx)
  let IntPort (x : Port (L ⊕ E)) := x ∈ AP ∧ mate x ∈ AP ∧ cl (mate x) = cl x
  let Reach (u w : ℕ) :=
    ∃ g, (∀ v ∈ G, bd ports g v = (if v = u then 1 else 0) + (if v = w then 1 else 0)) ∧
      ∀ x, ¬ IntPort x → g x.1 = 0
  have hreach (u) (hu : u ∈ G) : Reach u (c u) :=
    (hc.2.2 (Reach u) (fun v hv j hj hcv => by
      rcases wire_cases hw hv j with hself | ⟨e, b, he, hme⟩
      · rw [hself]
      let p : Port (L ⊕ E) := (.inr e, b)
      have hnv := hw.1.1 v hv j hj
      have hp1 : p ∈ ports v := List.mem_of_getElem? he
      have hp2 : mate p ∈ ports (n v j) := hme
      have hδ (x) (hx : ¬ IntPort x) : (Pi.single p.1 1 : L ⊕ E → ZMod 2) x.1 = 0 :=
        Pi.single_eq_of_ne (fun e' : x.1 = p.1 => hx <| by
          rcases port_eq_or_mate e' with rfl | rfl <;>
            simp [IntPort, AP, mem_ports.2 ⟨v, hv, hp1⟩, mem_ports.2 ⟨_, hnv, hp2⟩,
              hcl v hv _ hp1, hcl _ hnv _ hp2, hcv]) 1
      have hstep {a b'}
          (hb : ∀ w ∈ G, bd ports (Pi.single p.1 1) w = (if w = a then 1 else 0) + (if w = b' then 1 else 0))
          (hr : Reach u a) : Reach u b' :=
        let ⟨g, hg, hgs⟩ := hr
        ⟨g + Pi.single p.1 1, fun w hw => by rw [bd_add h _ _ hw, hg w hw, hb w hw, z2_tri],
          fun x hx => by simp [hgs x hx, hδ x hx]⟩
      have hbd (w) (hw : w ∈ G) := bd_single h hv hnv hp1 hme hw
      exact ⟨hstep hbd, hstep fun w hw => (hbd w hw).trans (add_comm _ _)⟩) u hu).1
      ⟨0, fun v _ => by simp [bd, z2_self], fun _ _ => rfl⟩
  have hpair (p : P) : ∃ d f, d ∈ AP ∧ mate d ∈ AP ∧ cl d = p.1.1 ∧ cl (mate d) = p.1.2 ∧
      (∀ v ∈ G, bd ports f v = (if v = p.1.1 then 1 else 0) + (if v = p.1.2 then 1 else 0)) ∧
      ∀ x, ¬ IntPort x → f x.1 = if x.1 = d.1 then 1 else 0 := by
    obtain ⟨u, hu, j, hj, hcu, hcn⟩ := link_pos.1 (mem_filter.1 p.2).2.2
    obtain ⟨e, b, he, hme⟩ := (wire_cases hw hu j).resolve_left fun e' =>
      (mem_filter.1 p.2).2.1.ne (hcu.symm.trans (e' ▸ hcn))
    let d : Port (L ⊕ E) := (.inr e, b)
    have hd1 : d ∈ ports u := List.mem_of_getElem? he
    have hnv := hw.1.1 u hu j hj
    obtain ⟨g₁, hg₁, hg₁s⟩ := hreach u hu
    obtain ⟨g₂, hg₂, hg₂s⟩ := hreach (n u j) hnv
    refine ⟨d, Pi.single d.1 1 + g₁ + g₂, mem_ports.2 ⟨u, hu, hd1⟩, mem_ports.2 ⟨_, hnv, hme⟩,
      (hcl u hu d hd1).trans hcu, (hcl _ hnv (mate d) hme).trans hcn, fun v hv => ?_,
      fun x hx => by simp [Pi.single_apply, hg₁s x hx, hg₂s x hx]⟩
    rw [bd_add h _ _ hv, bd_add h _ _ hv, bd_single h hu hnv hd1 hme hv, hg₁ v hv, hg₂ v hv, hcu, hcn,
      add_comm (if v = u then (1 : ZMod 2) else 0), z2_tri,
      add_comm (if v = n u j then (1 : ZMod 2) else 0), z2_tri]
  choose d f hd hmd hcld hclmd hfv hfsupp using hpair
  have hlt (p : P) : p.1.1 < p.1.2 := (mem_filter.1 p.2).2.1
  have hd_inj {p q : P} (heq : (d p).1 = (d q).1) : p = q := by
    have hp := hlt p; have hq := hlt q; have a1 := hcld p; have a2 := hclmd p
    rcases port_eq_or_mate heq with e | e <;> simp only [e, mate_mate, hcld q, hclmd q] at a1 a2
    exacts [Subtype.ext (Prod.ext a1.symm a2.symm), by omega]
  let side (i : P × Bool) : Port (L ⊕ E) := if i.2 then mate (d i.1) else d i.1
  let Φ : Set ((P × Bool) → ZMod 2) := {ψ | ∃ φ, (∀ v ∈ G, ∃ a, Turns φ a (ports v) a) ∧
    (∀ x ∈ AP, ¬ IntPort x → (∀ p : P, x.1 ≠ (d p).1) → φ x = φ (mate x)) ∧ ψ = fun i => φ (side i)}
  let δ : ((P × Bool) → ZMod 2) →+ (P → ZMod 2) :=
    AddMonoidHom.mk' (fun ψ p => ψ (p, false) + ψ (p, true)) fun _ _ => funext fun _ => add_add_add_comm ..
  have hΦ (op : ZMod 2 → ZMod 2 → ZMod 2) : ∀ ψ₁ ∈ Φ, ∀ ψ₂ ∈ Φ, (fun i => op (ψ₁ i) (ψ₂ i)) ∈ Φ := by
    have ht : ∀ {φ₁ φ₂ : Port (L ⊕ E) → ZMod 2} {a₁ a₂ b₁ b₂} {l : List (Port (L ⊕ E))},
        Turns φ₁ a₁ l b₁ → Turns φ₂ a₂ l b₂ →
        Turns (fun x => op (φ₁ x) (φ₂ x)) (op a₁ a₂) l (op b₁ b₂) := fun {φ₁ φ₂ a₁ a₂ b₁ b₂ l} => by
      induction l generalizing a₁ a₂ with
      | nil => exact congrArg₂ op
      | cons _ _ ih => exact fun h₁ h₂ => ⟨congrArg₂ op h₁.1 h₂.1, ih h₁.2 h₂.2⟩
    rintro _ ⟨φ₁, t₁, e₁, rfl⟩ _ ⟨φ₂, t₂, e₂, rfl⟩
    exact ⟨fun x => op (φ₁ x) (φ₂ x), fun v hv => ⟨_, ht (t₁ v hv).choose_spec (t₂ v hv).choose_spec⟩,
      fun x hx hni hne => by dsimp only; rw [e₁ x hx hni hne, e₂ x hx hni hne], rfl⟩
  have h3 : ∀ ψ ∈ Φ, δ ψ ≠ 0 → 3 ≤ #{i : P × Bool | ψ i ≠ 0} := by
    rintro _ ⟨φ, hφt, hφe, rfl⟩ hδ
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hδ
    replace hp : φ (d p) ≠ φ (mate (d p)) := fun e => hp ((zmod2_add_eq_zero _ _).2 e)
    have hstep (b : Bool) : ∃ q : P, q ≠ p ∧
        (cl (side (p, b)) = q.1.1 ∨ cl (side (p, b)) = q.1.2) ∧ φ (d q) ≠ φ (mate (d q)) := by
      have hclne : cl (mate (side (p, b))) ≠ cl (side (p, b)) := by
        cases b <;> simp [side, hcld, hclmd, (hlt p).ne, (hlt p).ne']
      obtain ⟨x', hx', hx'ne, hcl', hφ', hni'⟩ := another_port h hφt hcl
        (by cases b; exacts [hd p, hmd p]) (by cases b <;> simp [side, hp, hp.symm]) hclne
      obtain ⟨q, hq⟩ : ∃ q : P, x'.1 = (d q).1 :=
        by_contra fun hall => hφ' (hφe x' hx' (fun hi => hni' ⟨hi.2.1, hi.2.2⟩) fun q e => hall ⟨q, e⟩)
      have hqp : q ≠ p := fun e => by
        rw [e] at hq
        rcases port_eq_or_mate (by cases b <;> simpa [side] using hq : x'.1 = (side (p, b)).1) with rfl | rfl
        exacts [hx'ne rfl, hclne hcl']
      rcases port_eq_or_mate hq with rfl | rfl
      exacts [⟨q, hqp, .inl (hcl'.symm.trans (hcld q)), hφ'⟩,
        ⟨q, hqp, .inr (hcl'.symm.trans (hclmd q)), by simpa using hφ'.symm⟩]
    obtain ⟨q₁, hq₁p, hq₁cl, hq₁φ⟩ := hstep false
    obtain ⟨q₂, hq₂p, hq₂cl, hq₂φ⟩ := hstep true
    have hmem (r : P) (hr : φ (d r) ≠ φ (mate (d r))) :
        r ∈ image Prod.fst {i : P × Bool | φ (side i) ≠ 0} := by
      by_cases h0 : φ (d r) = 0
      · exact mem_image.2 ⟨(r, true), by simp [side, h0 ▸ hr.symm], rfl⟩
      · exact mem_image.2 ⟨(r, false), by simp [side, h0], rfl⟩
    refine le_trans (two_lt_card.2 ⟨p, hmem p hp, q₁, hmem q₁ hq₁φ, q₂, hmem q₂ hq₂φ,
      hq₁p.symm, hq₂p.symm, ?_⟩) card_image_le
    rintro rfl
    simp only [side, Bool.false_eq_true, ↓reduceIte, hcld, hclmd] at hq₁cl hq₂cl
    have := hlt p; have := hlt q₁
    exact hq₁p (Subtype.ext (Prod.ext (by omega) (by omega)))
  obtain ⟨B, hBcard, hBspan⟩ := exists_small_span (M := P → ZMod 2)
    (fun _ => funext fun _ => z2_self _) Φ hΦ δ h3 (univ : Finset (P × Bool))
  have hB3 : 3 * #B ≤ 2 * #P := by
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm] using hBcard
  obtain ⟨Λ, hΛ⟩ := h.2.2.2.2
  let F (α : P → ZMod 2) (w : L ⊕ E) : ZMod 2 := ∑ p : P, α p * f p w
  let K : (P → ZMod 2) →+ (T → ZMod 2) × (Fin γ → ZMod 2) := AddMonoidHom.mk'
    (fun α => (fun t => ∑ p : P, α p * ((if t.1 = p.1.1 then 1 else 0) + (if t.1 = p.1.2 then 1 else 0)), Λ (F α)))
    fun α₁ α₂ => by
      have hF : F (α₁ + α₂) = F α₁ + F α₂ := funext fun _ => by simp [F, add_mul, sum_add_distrib]
      exact Prod.ext (funext fun _ => by simp [add_mul, sum_add_distrib]) (by simp [hF])
  have hker (α) (hK0 : K α = 0) : ∃ S ⊆ B, α = ∑ b ∈ S, b := by
    have hcyc : IsCycle (G.val.map ports) (F α) := by
      refine ⟨fun u hu => ?_, fun x hx => sum_eq_zero fun p _ => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hu
        rw [← List.sum_toFinset _ (nodup_ports h hv)]
        simp_rw [F, sum_comm (s := (ports v).toFinset), ← mul_sum, List.sum_toFinset _ (nodup_ports h hv)]
        simp_rw [show ∀ p, ((ports v).map fun x => f p x.1).sum = _ from fun p => hfv p v hv]
        by_cases hvT : v ∈ T
        · exact congrFun (congrArg Prod.fst hK0) ⟨v, hvT⟩
        · refine sum_eq_zero fun p _ => ?_
          have hpT := mem_product.1 (mem_filter.1 p.2).1
          simp [show v ≠ p.1.1 from fun e => hvT (e ▸ hpT.1), show v ≠ p.1.2 from fun e => hvT (e ▸ hpT.2)]
      · rw [hfsupp p x fun hm => hx hm.1, if_neg fun e : x.1 = (d p).1 =>
          (port_eq_or_mate e).elim (fun e' => hx (e' ▸ hd p)) (fun e' => hx (e' ▸ hmd p)), mul_zero]
    obtain ⟨φ, hφ_eq, hφ_turns⟩ := hΛ (F α) hcyc (congrArg Prod.snd hK0)
    have hψΦ : (fun i => φ (side i)) ∈ Φ :=
      ⟨φ, fun v hv => hφ_turns _ (Multiset.mem_map_of_mem _ hv), fun x hx hni hne =>
        (zmod2_add_eq_zero _ _).1 ((hφ_eq x hx).symm.trans <| sum_eq_zero fun p _ => by
          rw [hfsupp p x hni, if_neg (hne p), mul_zero]), rfl⟩
    have hδα : δ (fun i => φ (side i)) = α := funext fun p => by
      have hni : ¬ IntPort (d p) := fun hm => (hlt p).ne (hcld p ▸ hclmd p ▸ hm.2.2.symm)
      change φ (d p) + φ (mate (d p)) = α p
      rw [← hφ_eq (d p) (hd p)]
      dsimp only [F]
      rw [sum_eq_single p
        (fun q _ hqp => by rw [hfsupp q _ hni, if_neg fun e => hqp (hd_inj e).symm, mul_zero])
        (fun hm => absurd (mem_univ p) hm), hfsupp p _ hni, if_pos rfl, mul_one]
    rw [← hδα]
    exact hBspan _ hψΦ fun _ _ => mem_univ _
  have hle := zmod2_fiber_bound K B hker
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card, ← pow_add] at hle
  linarith [hB3, (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle]

end Euler

end GaussianFoundations.Seed.Division
