import GaussianModel.Foundations.PlanarCrossing.Division.Graph
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Finset Classical

namespace GaussianFoundations.Seed.Division

/-! ### Bit-field piece encoding and canonical division -/

lemma fld_succ (w y i : ℕ) : fld w y (i + 1) = fld w (y / 2 ^ w) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, ← pow_add, mul_add_one, add_comm]

section Pieces

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {ls : List L} {γ : ℕ}
variable {p : Par} {G : Finset ℕ} {n r : ℕ → ℕ → ℕ} {f : ℕ → ℕ}

def Labels (p : Par) (G : Finset ℕ) (n : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ v ∈ G, f v < 2 ^ (p.hb * 5)) ∧
  (∀ v ∈ G, p.vert (f v) = v) ∧
  ∀ v ∈ G, ∀ j < 3, fld p.hb (f v) j = fld p.hb (f (n v j)) 3

def pieces (p : Par) (G : Finset ℕ) (r : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Finset (Finset ℕ) :=
  (G.image (r · p.s)).image fun A => (G.filter (r · p.s = A)).image f

lemma labels_inj (h : Labels p G n f) : Set.InjOn f G := Set.LeftInvOn.injOn h.2.1

lemma labels_mem (h : Labels p G n f) {v A : ℕ} (hv : v ∈ G) :
    f v ∈ (G.filter (r · p.s = A)).image f ↔ r v p.s = A := by
  simp only [mem_image, mem_filter]
  exact ⟨fun ⟨u, hu, e⟩ => labels_inj h hu.1 hv e ▸ hu.2, fun e => ⟨v, ⟨hv, e⟩, rfl⟩⟩

lemma labels_val (h : Labels p G n f) (r : ℕ → ℕ → ℕ) (A : ℕ) :
    ((G.filter (r · p.s = A)).image f).val = (G.filter (r · p.s = A)).val.map f :=
  image_val_of_injOn ((labels_inj h).mono (filter_subset _ _))

lemma sum_pieces {M : Type} [AddCommMonoid M] (h : Labels p G n f) (r : ℕ → ℕ → ℕ) (F : Finset ℕ → M) :
    ∑ X ∈ pieces p G r f, F X = ∑ A ∈ G.image (r · p.s), F ((G.filter (r · p.s = A)).image f) := by
  refine sum_image fun A hA B _ e => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact (labels_mem h hv).1 ((Finset.ext_iff.1 e _).1 ((labels_mem h hv).2 rfl))

lemma bind_pieces (h : Labels p G n f) (r : ℕ → ℕ → ℕ) :
    (pieces p G r f).val.bind Finset.val = G.val.map f := by
  have hsing (S : Finset ℕ) : S.val.map f = ∑ v ∈ S, {f v} := (Multiset.bind_singleton _ f).symm
  refine (sum_pieces h r Finset.val).trans ?_
  simp only [labels_val h, hsing]
  exact sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem (r · p.s) hv) _

lemma exists_labels (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (hG : ∀ v ∈ G, v < 2 ^ p.a)
    (hr : ∀ v ∈ G, ∀ t, r v t < 2 ^ p.d) :
    ∃ f, Labels p G n f ∧ ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t := by
  have hpack : ∀ m w (a : ℕ → ℕ), (∀ i < m, a i < 2 ^ w) →
      (∑ i ∈ range m, a i * 2 ^ (w * i)) < 2 ^ (w * m) ∧
      ∀ i < m, fld w (∑ k ∈ range m, a k * 2 ^ (w * k)) i = a i := by
    intro m
    induction m with
    | zero => intro w a _; simp
    | succ m ih =>
      intro w a ha
      obtain ⟨hlt, hfld⟩ := ih w (fun k => a (k + 1)) fun k hk => ha (k + 1) (Nat.succ_lt_succ hk)
      set S := ∑ k ∈ range m, a (k + 1) * 2 ^ (w * k)
      have hsum : (∑ k ∈ range (m + 1), a k * 2 ^ (w * k)) = a 0 + 2 ^ w * S := by
        rw [Finset.sum_range_succ', mul_zero, pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.mul_succ, pow_add]
        ring
      have h0 : a 0 < 2 ^ w := ha 0 (Nat.zero_lt_succ m)
      rw [hsum]
      refine ⟨?_, fun i hi => ?_⟩
      · calc a 0 + 2 ^ w * S < 2 ^ w * (S + 1) := by
              rw [mul_add_one, add_comm]; exact Nat.add_lt_add_left h0 _
          _ ≤ 2 ^ w * 2 ^ (w * m) := Nat.mul_le_mul_left _ hlt
          _ = 2 ^ (w * (m + 1)) := by rw [← pow_add, Nat.mul_succ, add_comm]
      · cases i with
        | zero => simp [fld, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
        | succ i =>
          rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
          exact hfld i (Nat.lt_of_succ_lt_succ hi)
  let H (v : ℕ) : ℕ := ∑ t ∈ range (p.s + 1), r v t * 2 ^ (p.d * t)
  have hH : ∀ v ∈ G, H v < 2 ^ p.hb ∧ ∀ t ≤ p.s, fld p.d (H v) t = r v t := fun v hv => by
    obtain ⟨hlt, hfld⟩ := hpack (p.s + 1) p.d (r v) fun t _ => hr v hv t
    exact ⟨hlt, fun t ht => hfld t (Nat.lt_succ_of_le ht)⟩
  let field (v i : ℕ) : ℕ := if i < 3 then H (n v i) else if i = 3 then H v else v
  let f (v : ℕ) : ℕ := ∑ i ∈ range 5, field v i * 2 ^ (p.hb * i)
  have ha_le : p.a ≤ p.hb :=
    le_trans (by dsimp [Par.d]; omega) (Nat.le_mul_of_pos_right p.d (Nat.succ_pos _))
  have hf : ∀ v ∈ G, f v < 2 ^ (p.hb * 5) ∧ ∀ i < 5, fld p.hb (f v) i = field v i := fun v hv =>
    hpack 5 p.hb (field v) fun i _ => by
      dsimp only [field]
      split_ifs with h1 h2
      · exact (hH _ (hn v hv i h1)).1
      · exact (hH v hv).1
      · exact lt_of_lt_of_le (hG v hv) (Nat.pow_le_pow_right (by norm_num) ha_le)
  refine ⟨f, ⟨fun v hv => (hf v hv).1, fun v hv => ?_, fun v hv j hj => ?_⟩, fun v hv t ht => ?_⟩
  · simpa [Par.vert, field] using (hf v hv).2 4 (by omega)
  · rw [(hf v hv).2 j (by omega), (hf (n v j) (hn v hv j hj)).2 3 (by omega)]
    simp [field, hj]
  · rw [Par.own, Par.nb, (hf v hv).2 3 (by omega)]
    simpa [field] using (hH v hv).2 t ht

lemma labels_step_iff (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (h : Labels p G n f)
    (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t) {X : Finset ℕ} (hX : X ⊆ G.image f)
    {t v : ℕ} (ht : t < p.s) (hv : v ∈ G) (hx : f v ∈ X)
    (all : ∀ u ∈ G, r u t % 2 ^ p.a = r v t % 2 ^ p.a → f u ∈ X) :
    Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (f v) ↔
      Step (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t v := by
  have hnb : ∀ u ∈ G, ∀ j < 3, ∀ m ≤ p.s, p.nb (f u) j m = r (n u j) m := by
    intro u hu j hj m hm
    rw [Par.nb, h.2.2 u hu j hj]
    exact hr (n u j) (hn u hu j hj) m hm
  have hsum : ∀ (φ ψ : ℕ → ℕ), (∀ u ∈ G, φ (f u) = ψ u) →
      (∑ y ∈ X, if p.own y t % 2 ^ p.a = r v t % 2 ^ p.a then φ y else 0) =
        ∑ u ∈ G, if r u t % 2 ^ p.a = r v t % 2 ^ p.a then ψ u else 0 := by
    intro φ ψ hφ
    rw [sum_subset hX fun y hy hyX => ?_, sum_image fun _ hu _ hw => labels_inj h hu hw]
    · exact sum_congr rfl fun u hu => by rw [hr u hu t ht.le, hφ u hu]
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      exact if_neg fun heq => hyX (all u hu (hr u hu t ht.le ▸ heq))
  have hmass : mass (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (r v t % 2 ^ p.a) =
      mass (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t (r v t % 2 ^ p.a) :=
    hsum _ _ fun u hu => by
      congr 2
      exact sum_congr rfl fun j hj => by rw [hnb u hu j (mem_range.1 hj) t ht.le]
  have hpull : ∀ B, pull (2 ^ p.a) X p.own p.nb t (r v t % 2 ^ p.a) B =
      pull (2 ^ p.a) G r (fun v j => r (n v j)) t (r v t % 2 ^ p.a) B := fun B =>
    hsum _ _ fun u hu => sum_congr rfl fun j hj => by
      rw [hnb u hu j (mem_range.1 hj) t ht.le, hnb u hu j (mem_range.1 hj) (t + 1) ht]
  simp only [Step, Choice, hr v hv t ht.le, hr v hv (t + 1) ht, hmass, hpull]

private lemma eq_of_fld_eq {m w x y : ℕ} (hx : x < 2 ^ (w * m)) (hy : y < 2 ^ (w * m))
    (hxy : ∀ i < m, fld w x i = fld w y i) : x = y := by
  induction m generalizing x y with
  | zero =>
    simp at hx hy
    omega
  | succ m ih =>
    have hdiv : ∀ z < 2 ^ (w * (m + 1)), z / 2 ^ w < 2 ^ (w * m) := fun z hz =>
      (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [Nat.mul_succ, pow_add] at hz)
    have hq : x / 2 ^ w = y / 2 ^ w := ih (hdiv x hx) (hdiv y hy) fun i hi => by
      rw [← fld_succ, ← fld_succ]
      exact hxy (i + 1) (Nat.succ_lt_succ hi)
    have hmod : x % 2 ^ w = y % 2 ^ w := by simpa [fld] using hxy 0 (Nat.zero_lt_succ m)
    rw [← Nat.div_add_mod x (2 ^ w), ← Nat.div_add_mod y (2 ^ w), hq, hmod]

private lemma vert_inj_of_cover {Y : Multiset ℕ} (cover : Y.map p.vert = G.val)
    {y₁ y₂ : ℕ} (h₁ : y₁ ∈ Y) (h₂ : y₂ ∈ Y) (heq : p.vert y₁ = p.vert y₂) : y₁ = y₂ := by
  by_contra hne
  have hnd : (Y.map p.vert).Nodup := cover.symm ▸ G.nodup
  rw [← Multiset.cons_erase h₁, Multiset.map_cons, Multiset.nodup_cons] at hnd
  exact hnd.1 (heq ▸ Multiset.mem_map_of_mem _ ((Multiset.mem_erase_of_ne (Ne.symm hne)).2 h₂))

private lemma paired_fld_eq (hs : OnSurface ports G ls γ) (hw : Wire ports G n)
    {Y : Multiset ℕ} (cover : Y.map p.vert = G.val)
    (paired : Paired (outerVertex ls ::ₘ Y.map (p.labelledPorts ports)))
    {y y' j : ℕ} (hy : y ∈ Y) (hy' : y' ∈ Y) (hj : j < 3)
    (he : ∃ e b, (ports (p.vert y))[j]? = some (.inr e, b)) (hv' : p.vert y' = n (p.vert y) j) :
    fld p.hb y j = fld p.hb y' 3 := by
  obtain ⟨e, b, heq⟩ := he
  let tag (z k : ℕ) (s : Bool) : ℕ × ℕ :=
    if s then (fld p.hb z 3, fld p.hb z k) else (fld p.hb z k, fld p.hb z 3)
  have hmem : (.inr (e, tag y j b), b) ∈ p.labelledPorts ports y :=
    List.mem_of_getElem? (i := j) (by simp [Par.labelledPorts, heq, tag])
  have hmate := edge_mate paired (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hy, hmem⟩)
  obtain ⟨_, hz, hdz⟩ := mem_allPorts.1 hmate
  obtain ⟨z, hzY, rfl⟩ := Multiset.mem_map.1 hz
  simp only [Par.labelledPorts, List.mem_iff_getElem, List.length_mapIdx, List.getElem_mapIdx] at hdz
  obtain ⟨k, hk, hget⟩ := hdz
  rcases hd : (ports (p.vert z))[k] with ⟨l | e', b'⟩
  · simp [hd] at hget
  · simp only [hd, Sum.map_inr, Prod.mk.injEq, Sum.inr.injEq] at hget
    obtain ⟨⟨rfl, htag⟩, rfl⟩ := hget
    have hv : p.vert y ∈ G := Finset.mem_def.2 (cover ▸ Multiset.mem_map_of_mem p.vert hy)
    have hzv : p.vert z = p.vert y' := hv'.symm ▸ port_owner hs
      (Finset.mem_def.2 (cover ▸ Multiset.mem_map_of_mem p.vert hzY)) (hw.1.1 _ hv j hj)
      (hd ▸ List.getElem_mem hk) (hw.2.1 _ hv j e' b heq)
    have hzy' : z = y' := vert_inj_of_cover cover hzY hy' hzv
    subst hzy'
    cases b <;> simp_all [tag]

theorem pieces_only (h : Labels p G n f) (hs : OnSurface ports G ls γ) (hw : Wire ports G n)
    (ht : Solves G n p r) (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t)
    {H : Multiset (Finset ℕ)} (pass : ∀ X ∈ H, p.Passes ports X)
    (cover : (H.bind Finset.val).map p.vert = G.val)
    (paired : Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) :
    H = (pieces p G r f).val := by
  set Y := H.bind Finset.val
  have hsplit : ∀ {X}, X ∈ H → Disjoint X.val ((H.erase X).bind Finset.val) := fun {X} hX => by
    have hnd : (H.bind Finset.val).Nodup := Multiset.Nodup.of_map p.vert (cover.symm ▸ G.nodup)
    rw [← Multiset.cons_erase hX, Multiset.cons_bind, Multiset.nodup_add] at hnd
    exact hnd.2.2
  have hH_disj : ∀ {X₁ X₂}, X₁ ∈ H → X₂ ∈ H → (∃ y, y ∈ X₁ ∧ y ∈ X₂) → X₁ = X₂ := by
    rintro X₁ X₂ h₁ h₂ ⟨y, hy₁, hy₂⟩
    by_contra hne
    exact Multiset.disjoint_left.1 (hsplit h₁) hy₁
      (Multiset.mem_bind.2 ⟨X₂, (Multiset.mem_erase_of_ne (Ne.symm hne)).2 h₂, hy₂⟩)
  have hH_nd : H.Nodup := Multiset.nodup_iff_count_le_one.2 fun X => by
    by_contra hgt
    have h1 : X ∈ H := Multiset.count_pos.1 (by omega)
    obtain ⟨y, hy⟩ := (pass X h1).1
    exact Multiset.disjoint_left.1 (hsplit h1) hy (Multiset.mem_bind.2
      ⟨X, Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega), hy⟩)
  have hsame : ∀ {X₁ X₂ y₁ y₂ t}, X₁ ∈ H → X₂ ∈ H → y₁ ∈ X₁ → y₂ ∈ X₂ → t ≤ p.s →
      p.own y₁ t % 2 ^ p.a = p.own y₂ t % 2 ^ p.a → X₁ = X₂ := by
    intro X₁ X₂ y₁ y₂ t h₁ h₂ hy₁ hy₂ ht heq
    obtain ⟨z₁, hz₁, hzv₁⟩ := (pass X₁ h₁).2.2.2.2.2.1 y₁ hy₁ t ht
    obtain ⟨z₂, hz₂, hzv₂⟩ := (pass X₂ h₂).2.2.2.2.2.1 y₂ hy₂ t ht
    have hz : z₁ = z₂ := vert_inj_of_cover cover (Multiset.mem_bind.2 ⟨X₁, h₁, hz₁⟩)
      (Multiset.mem_bind.2 ⟨X₂, h₂, hz₂⟩) (by rw [hzv₁, hzv₂, heq])
    exact hH_disj h₁ h₂ ⟨z₁, hz₁, hz ▸ hz₂⟩
  have hex : ∀ v ∈ G, ∃ y ∈ Y, p.vert y = v := fun v hv => Multiset.mem_map.1 (cover.symm ▸ hv)
  let g (v : ℕ) : ℕ := if hv : v ∈ G then (hex v hv).choose else 0
  have hg_mem : ∀ {v}, v ∈ G → g v ∈ Y := fun hv => by simpa [g, hv] using (hex _ hv).choose_spec.1
  have hg_vert : ∀ {v}, v ∈ G → p.vert (g v) = v := fun hv => by
    simpa [g, hv] using (hex _ hv).choose_spec.2
  have hY_vert : ∀ {y}, y ∈ Y → p.vert y ∈ G := fun hy =>
    Finset.mem_def.2 (cover ▸ Multiset.mem_map_of_mem p.vert hy)
  have hY_eq : ∀ {y}, y ∈ Y → g (p.vert y) = y := fun hy =>
    vert_inj_of_cover cover (hg_mem (hY_vert hy)) hy (hg_vert (hY_vert hy))
  have hg : Labels p G n g := by
    refine ⟨fun v hv => ?_, fun v hv => hg_vert hv, fun v hv j hj => ?_⟩
    · obtain ⟨X, hX, hyX⟩ := Multiset.mem_bind.1 (hg_mem hv)
      exact (pass X hX).2.1 _ hyX
    · obtain ⟨X, hX, hgvX⟩ := Multiset.mem_bind.1 (hg_mem hv)
      by_cases! hex' : ∃ e b, (ports v)[j]? = some (.inr e, b)
      · exact paired_fld_eq hs hw cover paired (hg_mem hv) (hg_mem (hw.1.1 v hv j hj)) hj
          (by rwa [hg_vert hv]) (by rw [hg_vert (hw.1.1 v hv j hj), hg_vert hv])
      · rw [hw.2.2 v hv j hex']
        exact (pass X hX).2.2.1 (g v) hgvX j hj (by rwa [hg_vert hv])
  have hr'_solves : Solves G n p (fun v t => p.own (g v) t) := by
    refine ⟨fun v hv => ?_, fun t ht v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨X, hX, hgvX⟩ := Multiset.mem_bind.1 (hg_mem hv)
      simpa [hg_vert hv] using (pass X hX).2.2.2.1 (g v) hgvX
    · obtain ⟨X, hX, hgvX⟩ := Multiset.mem_bind.1 (hg_mem hv)
      refine (labels_step_iff hw.1.1 hg (fun _ _ _ _ => rfl) (fun y hy => ?_) ht hv hgvX
        fun u hu heq => ?_).1 ((pass X hX).2.2.2.2.1 (g v) hgvX t ht)
      · have hyY : y ∈ Y := Multiset.mem_bind.2 ⟨X, hX, hy⟩
        exact mem_image.2 ⟨p.vert y, hY_vert hyY, hY_eq hyY⟩
      · obtain ⟨X', hX', hguX'⟩ := Multiset.mem_bind.1 (hg_mem hu)
        exact hsame hX' hX hguX' hgvX ht.le heq ▸ hguX'
    · obtain ⟨X, hX, hgvX⟩ := Multiset.mem_bind.1 (hg_mem hv)
      exact (pass X hX).2.2.2.2.2.2.1 (g v) hgvX
  have hfld3 : ∀ v ∈ G, fld p.hb (g v) 3 = fld p.hb (f v) 3 := fun v hv =>
    eq_of_fld_eq (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) fun t ht' =>
      ((solves_unique hw.1 ht hr'_solves v hv t (Nat.lt_succ_iff.1 ht')).symm).trans
        (hr v hv t (Nat.lt_succ_iff.1 ht')).symm
  have hgf : ∀ v ∈ G, g v = f v := fun v hv =>
    eq_of_fld_eq (hg.1 v hv) (h.1 v hv) fun i hi => by
      by_cases hi3 : i < 3
      · rw [hg.2.2 v hv i hi3, h.2.2 v hv i hi3, hfld3 _ (hw.1.1 v hv i hi3)]
      · rcases (show i = 3 ∨ i = 4 by omega) with rfl | rfl
        · exact hfld3 v hv
        · exact (hg.2.1 v hv).trans (h.2.1 v hv).symm
  have hY_f : ∀ {y}, y ∈ Y → f (p.vert y) = y := fun hy =>
    (hgf _ (hY_vert hy)).symm.trans (hY_eq hy)
  have hpiece : ∀ X ∈ H, ∀ v ∈ G, f v ∈ X → X = (G.filter (r · p.s = r v p.s)).image f := by
    intro X hX v hv hfvX
    ext y
    simp only [mem_image, mem_filter]
    refine ⟨fun hyX => ?_, ?_⟩
    · have hyY : y ∈ Y := Multiset.mem_bind.2 ⟨X, hX, hyX⟩
      refine ⟨p.vert y, ⟨hY_vert hyY, ?_⟩, hY_f hyY⟩
      rw [← hr _ (hY_vert hyY) p.s le_rfl, ← hr v hv p.s le_rfl, hY_f hyY]
      exact (pass X hX).2.2.2.2.2.2.2 (f v) hfvX y hyX
    · rintro ⟨u, ⟨hu, hur⟩, rfl⟩
      obtain ⟨X', hX', hfuX'⟩ := Multiset.mem_bind.1 (hgf u hu ▸ hg_mem hu)
      exact hsame hX' hX hfuX' hfvX le_rfl (by rw [hr u hu p.s le_rfl, hr v hv p.s le_rfl, hur]) ▸ hfuX'
  refine (Multiset.Nodup.ext hH_nd (pieces p G r f).nodup).2 fun X => ?_
  simp only [Finset.mem_val, pieces, mem_image]
  refine ⟨fun hX => ?_, ?_⟩
  · obtain ⟨y, hyX⟩ := (pass X hX).1
    have hyY : y ∈ Y := Multiset.mem_bind.2 ⟨X, hX, hyX⟩
    exact ⟨r (p.vert y) p.s, ⟨_, hY_vert hyY, rfl⟩,
      (hpiece X hX _ (hY_vert hyY) ((hY_f hyY).symm ▸ hyX)).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨X', hX', hfvX'⟩ := Multiset.mem_bind.1 (hgf v hv ▸ hg_mem hv)
    exact hpiece X' hX' v hv hfvX' ▸ hX'

end Pieces

private lemma exists_labelledPorts_map {L E : Type} {p : Par} {ports : ℕ → List (Port (L ⊕ E))}
    {G : Finset ℕ} {ls : List L} {γ : ℕ} {n : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (hs : OnSurface ports G ls γ) (hw : Wire ports G n) (hlab : Labels p G n f) :
    ∃ φ : Port (L ⊕ E) → Port (L ⊕ E × ℕ × ℕ), Function.Injective φ ∧
      (∀ d, φ (mate d) = mate (φ d)) ∧
      (∀ v ∈ G, p.labelledPorts ports (f v) = (ports v).map φ) ∧
      ((outerVertex (E := E) ls : Multiset _).map φ =
        (outerVertex (E := E × ℕ × ℕ) ls : Multiset _)) ∧
      (∀ S ⊆ G, allPorts ((S.val.map f).map (p.labelledPorts ports)) =
        (allPorts (S.val.map ports)).map φ) := by
  let owner (d : Port (L ⊕ E)) : ℕ := if h : ∃ u ∈ G, d ∈ ports u then h.choose else 0
  have howner : ∀ u ∈ G, ∀ d ∈ ports u, owner d = u := fun u hu d hd => by
    have h : ∃ u ∈ G, d ∈ ports u := ⟨u, hu, hd⟩
    simp only [owner, h, ↓reduceDIte]
    exact port_owner hs h.choose_spec.1 hu h.choose_spec.2 hd
  let g_e (e : E) : E × ℕ × ℕ :=
    (e, fld p.hb (f (owner (.inr e, true))) 3, fld p.hb (f (owner (.inr e, false))) 3)
  let φ : Port (L ⊕ E) → Port (L ⊕ E × ℕ × ℕ) := fun d => (d.1.map id g_e, d.2)
  have hlab_ports : ∀ v ∈ G, p.labelledPorts ports (f v) = (ports v).map φ := fun v hv => by
    refine List.ext_getElem (by simp [Par.labelledPorts, hlab.2.1 v hv]) fun j hj _ => ?_
    simp only [Par.labelledPorts, hlab.2.1 v hv, List.getElem_mapIdx, List.getElem_map]
    have hj_len : j < (ports v).length := by simpa [Par.labelledPorts, hlab.2.1 v hv] using hj
    have hj3 : j < 3 := lt_of_lt_of_le hj_len (hs.1 v hv)
    have hget : (ports v)[j]? = some (ports v)[j] := List.getElem?_eq_getElem hj_len
    rcases hd : (ports v)[j] with ⟨l | e, b⟩
    · simp [φ]
    · rw [hd] at hget
      have hnv : n v j ∈ G := hw.1.1 v hv j hj3
      have hme : (.inr e, !b) ∈ ports (n v j) := hw.2.1 v hv j e b hget
      have hdv : (.inr e, b) ∈ ports v := List.mem_of_getElem? hget
      rw [hlab.2.2 v hv j hj3]
      cases b <;> simp at hme <;> simp [φ, g_e, howner v hv _ hdv, howner _ hnv _ hme]
  refine ⟨φ, fun ⟨a, s⟩ ⟨b, t⟩ heq => ?_, fun ⟨_, _⟩ => rfl, hlab_ports,
    by simp [outerVertex, φ, Function.comp_def], fun S hS => ?_⟩
  · cases a <;> cases b <;> simp [φ, g_e] at heq
    · exact Prod.ext (congrArg Sum.inl heq.1) heq.2
    · exact Prod.ext (congrArg Sum.inr heq.1.1) heq.2
  · have hmap : (S.val.map f).map (p.labelledPorts ports) = (S.val.map ports).map (List.map φ) := by
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun v hv => hlab_ports v (hS hv)
    simp [hmap, allPorts, Multiset.map_bind, Multiset.bind_map]

private lemma piece_linked {L E : Type} {p : Par} {ports : ℕ → List (Port (L ⊕ E))}
    {G : Finset ℕ} {n r : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {φ : Port (L ⊕ E) → Port (L ⊕ E × ℕ × ℕ)}
    (hw : Wire ports G n) (hconn : Conn G n (r · p.s)) (hlab : Labels p G n f)
    (hφ_mate : ∀ d, φ (mate d) = mate (φ d))
    (hlab_ports : ∀ v ∈ G, p.labelledPorts ports (f v) = (ports v).map φ)
    (hall : ∀ S ⊆ G, allPorts ((S.val.map f).map (p.labelledPorts ports)) =
      (allPorts (S.val.map ports)).map φ)
    (hne : ∀ v ∈ G, ports v ≠ []) (A : ℕ) :
    Linked (((G.filter (r · p.s = A)).image f).val.map (p.labelledPorts ports)) := by
  let S := G.filter (r · p.s = A)
  rw [labels_val hlab r A]
  refine ⟨fun l hl => ?_, fun c hc d hd d' hd' hcd => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hl
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hy
    rw [hlab_ports v (mem_filter.1 hv).1]
    simpa using hne v (mem_filter.1 hv).1
  · have hcv : ∀ v ∈ S, ∀ x ∈ ports v, ∀ x' ∈ ports v, c (φ x).1 → c (φ x').1 :=
      fun v hv x hx x' hx' => by
        have hmem : (ports v).map φ ∈ (S.val.map f).map (p.labelledPorts ports) := by
          rw [← hlab_ports v (mem_filter.1 hv).1]
          exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hv)
        exact hc _ hmem _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hx')
    let P (v : ℕ) : Prop := r v p.s = A ∧ ∃ x ∈ ports v, c (φ x).1
    have hP : ∀ v ∈ G, P v ↔ P (r v p.s) := hconn.2.2 P fun v hv j hj hr_eq => by
      by_cases hvA : r v p.s = A
      · have hvS : v ∈ S := mem_filter.2 ⟨hv, hvA⟩
        have hnvS : n v j ∈ S := mem_filter.2 ⟨hw.1.1 v hv j hj, hr_eq.trans hvA⟩
        rcases wire_cases hw hv j with hself | ⟨e, b, he, hme⟩
        · rw [hself]
        · have hd1 : (.inr e, b) ∈ ports v := List.mem_of_getElem? he
          have hsame : (φ (.inr e, b)).1 = (φ (.inr e, !b)).1 :=
            (congrArg Prod.fst (hφ_mate (.inr e, b))).symm
          exact ⟨fun ⟨_, x, hx, hcx⟩ =>
              ⟨hr_eq.trans hvA, _, hme, hsame ▸ hcv v hvS x hx (.inr e, b) hd1 hcx⟩,
            fun ⟨_, x, hx, hcx⟩ =>
              ⟨hvA, _, hd1, hsame.symm ▸ hcv _ hnvS x hx (.inr e, !b) hme hcx⟩⟩
      · simp [P, hvA, hr_eq]
    rw [hall S (filter_subset _ _)] at hd hd'
    obtain ⟨d₀, hd₀, rfl⟩ := Multiset.mem_map.1 hd
    obtain ⟨d₀', hd₀', rfl⟩ := Multiset.mem_map.1 hd'
    obtain ⟨_, hv, hx⟩ := mem_allPorts.1 hd₀
    obtain ⟨v, hvS, rfl⟩ := Multiset.mem_map.1 hv
    obtain ⟨_, hv', hx'⟩ := mem_allPorts.1 hd₀'
    obtain ⟨v', hv'S, rfl⟩ := Multiset.mem_map.1 hv'
    have hPA : P A := (mem_filter.1 hvS).2 ▸ (hP v (mem_filter.1 hvS).1).1
      ⟨(mem_filter.1 hvS).2, d₀, hx, hcd⟩
    obtain ⟨_, x, hx1, hcx⟩ := (hP v' (mem_filter.1 hv'S).1).2 ((mem_filter.1 hv'S).2.symm ▸ hPA)
    exact hcv v' hv'S x hx1 d₀' hx' hcx

private lemma left_ports_sum {L E : Type} {ports : ℕ → List (Port (L ⊕ E))}
    {G : Finset ℕ} {ls : List L} {γ : ℕ} (hs : OnSurface ports G ls γ) :
    ((allPorts (G.val.map ports)).map fun d => d.1.isLeft.toNat).sum = ls.length := by
  let wT (d : Port (L ⊕ E)) : ℕ := (d.1.isLeft && d.2).toNat
  let wF (d : Port (L ⊕ E)) : ℕ := (d.1.isLeft && !d.2).toNat
  have hno : ∀ d ∈ allPorts (G.val.map ports), wF d = 0 ∧ d.1.isLeft.toNat = wT d := by
    rintro ⟨l | _, _ | _⟩ hd
    · obtain ⟨_, hv, hdv⟩ := mem_allPorts.1 hd
      obtain ⟨v, hvG, rfl⟩ := Multiset.mem_map.1 hv
      exact absurd hdv (hs.2.1 v hvG l)
    all_goals exact ⟨rfl, rfl⟩
  have h2 := congrArg (fun M => (M.map wT).sum) hs.2.2.2.1
  rw [Multiset.map_map, show wT ∘ mate = wF from funext fun ⟨_, _⟩ => rfl,
    allPorts_cons, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add] at h2
  have hGF : ((allPorts (G.val.map ports)).map wF).sum = 0 :=
    Multiset.sum_eq_zero fun x hx => by
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hx; exact (hno d hd).1
  have hGL : ((allPorts (G.val.map ports)).map fun d => d.1.isLeft.toNat).sum =
      ((allPorts (G.val.map ports)).map wT).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun d hd => (hno d hd).2)
  have hOT : ((outerVertex (E := E) ls : Multiset _).map wT).sum = 0 := by
    simp [outerVertex, wT, Function.comp_def]
  have hOF : ((outerVertex (E := E) ls : Multiset _).map wF).sum = ls.length := by
    simp [outerVertex, wF, Function.comp_def]
  omega

private lemma sum_loose_le {L E : Type} {ports : ℕ → List (Port (L ⊕ E))}
    {G : Finset ℕ} {ls : List L} {γ : ℕ} {n : ℕ → ℕ → ℕ}
    (hs : OnSurface ports G ls γ) (hw : Wire ports G n) (c : ℕ → ℕ) :
    ∑ A ∈ G.image c, (loose ((G.filter (c · = A)).val.map ports)).card ≤ cut G n c + ls.length := by
  let wL (d : Port (L ⊕ E)) : ℕ := d.1.isLeft.toNat
  have hlist : ∀ (l : List (Port (L ⊕ E))) (Q : Port (L ⊕ E) → Prop) {_ : DecidablePred Q} (b : ℕ → ℕ),
      (∀ j e s, l[j]? = some (.inr e, s) → Q (.inr e, s) → 1 ≤ b j) →
      ((l : Multiset _).filter Q).card ≤ (l.map wL).sum + ∑ j ∈ range l.length, b j := by
    intro l Q _
    induction l with
    | nil => intros; simp
    | cons a t ih =>
      intro b hb
      have htail := ih (fun j => b (j + 1)) fun j e s hj => hb (j + 1) e s hj
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
        ← Multiset.cons_coe, Multiset.filter_cons]
      by_cases hQa : Q a
      · rcases a with ⟨l | e, s⟩
        · have hw : wL (.inl l, s) = 1 := rfl
          simp only [hQa, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, hw]; omega
        · have := hb 0 e s rfl hQa
          simp only [hQa, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]; omega
      · simp only [hQa, ↓reduceIte, zero_add]; omega
  calc ∑ A ∈ G.image c, (loose ((G.filter (c · = A)).val.map ports)).card
      ≤ ∑ A ∈ G.image c, ∑ v ∈ G.filter (c · = A),
          (((ports v).map wL).sum + ∑ j ∈ range 3, if c (n v j) = c v then 0 else 1) := by
        refine sum_le_sum fun A _ => ?_
        set S := G.filter (c · = A)
        rw [loose, allPorts, Multiset.filter_bind, Multiset.card_bind, Multiset.map_map]
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hvG, hvA⟩ := mem_filter.1 hv
        refine (hlist (ports v) _ (fun j => if c (n v j) = c v then 0 else 1) fun j e s hget hQ => ?_).trans
          (Nat.add_le_add_left (sum_le_sum_of_subset (range_mono (hs.1 v hvG))) _)
        have hj3 : j < 3 := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hget).1 (hs.1 v hvG)
        have hne : c (n v j) ≠ c v := fun heq => hQ <| mem_allPorts.2 ⟨_,
          Multiset.mem_map_of_mem _ (mem_filter.2 ⟨hw.1.1 v hvG j hj3, heq.trans hvA⟩),
          hw.2.1 v hvG j e s hget⟩
        simp only [hne, ↓reduceIte, le_rfl]
    _ = ∑ v ∈ G, (((ports v).map wL).sum + ∑ j ∈ range 3, if c (n v j) = c v then 0 else 1) :=
        sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem c hv) _
    _ = ((allPorts (G.val.map ports)).map wL).sum + cut G n c := by
        rw [sum_add_distrib, cut]; congr 1
        simp only [allPorts, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
          Multiset.map_coe, Multiset.sum_coe]; rfl
    _ = cut G n c + ls.length := by rw [left_ports_sum hs, add_comm]

theorem piecesClaim : PiecesClaim := by
  intro L E p ports G ls γ hs hG
  obtain ⟨n, hw⟩ := exists_wire hs
  obtain ⟨r, hsol, hr_lt, hr_rep, hconn, hcard, hcut⟩ :=
    exists_history hw.1 hG fun c hc => sparse hs hw c hc
  obtain ⟨f, hlab, hown⟩ := exists_labels hw.1.1 hG hr_lt
  obtain ⟨φ, hφ_inj, hφ_mate, hlab_ports, houter, hall⟩ := exists_labelledPorts_map hs hw hlab
  refine ⟨pieces p G r f, ?_, ?_, ?_⟩
  · intro H
    refine ⟨fun ⟨pass, cover, paired⟩ => pieces_only hlab hs hw hsol hown pass cover paired, ?_⟩
    rintro rfl
    refine ⟨fun X hX => ?_, ?_, ?_⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 hX
      obtain ⟨v₀, hv₀, hv₀A⟩ := mem_image.1 hA
      refine ⟨⟨f v₀, mem_image_of_mem f (mem_filter.2 ⟨hv₀, hv₀A⟩)⟩, ?_⟩
      simp only [mem_image, mem_filter, forall_exists_index, and_imp]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ v hv _ rfl; exact hlab.1 v hv
      · rintro _ v hv _ rfl j hj hne
        rw [hlab.2.2 v hv j hj, hw.2.2 v hv j (by simpa [hlab.2.1 v hv] using hne)]
      · rintro _ v hv _ rfl
        rw [hown v hv 0 (Nat.zero_le _), hsol.1 v hv, hlab.2.1 v hv]
      · rintro _ v hv hvA rfl t ht
        exact (labels_step_iff hw.1.1 hlab hown (image_subset_image (filter_subset _ _)) ht hv
          (mem_image_of_mem f (mem_filter.2 ⟨hv, hvA⟩)) fun u hu heq => mem_image_of_mem f
            (mem_filter.2 ⟨hu, by
              rw [← (hr_rep u hu t ht.le).2, heq, (hr_rep v hv t ht.le).2, hvA]⟩)).2
          (hsol.2.1 t ht v hv)
      · rintro _ v hv hvA rfl t ht
        obtain ⟨huG, huA⟩ := hr_rep v hv t ht
        exact ⟨f (r v t % 2 ^ p.a), ⟨_, ⟨huG, huA.trans hvA⟩, rfl⟩, by
          rw [hlab.2.1 _ huG, hown v hv t ht]⟩
      · rintro _ v hv _ rfl; rw [hown v hv p.s le_rfl]; exact hsol.2.2 v hv
      · rintro _ v hv hvA rfl _ v' hv' hv'A rfl
        rw [hown v hv p.s le_rfl, hown v' hv' p.s le_rfl, hvA, hv'A]
    · rw [bind_pieces hlab r, Multiset.map_map]
      simpa using Multiset.map_congr rfl fun v hv => hlab.2.1 v hv
    · rw [bind_pieces hlab r, Paired, allPorts_cons, hall G subset_rfl, ← houter,
        ← Multiset.map_add, ← allPorts_cons, Multiset.map_map,
        show mate ∘ φ = φ ∘ mate from funext fun d => (hφ_mate d).symm,
        ← Multiset.map_map, hs.2.2.2.1]
  · intro X hX
    obtain ⟨A, _, rfl⟩ := mem_image.1 hX
    exact ⟨card_image_le.trans (hcard A), fun hne =>
      piece_linked hw hconn hlab hφ_mate hlab_ports hall hne A⟩
  · have hloose_eq : ∀ A,
        (loose (((G.filter (r · p.s = A)).image f).val.map (p.labelledPorts ports))).card =
          (loose ((G.filter (r · p.s = A)).val.map ports)).card := fun A => by
      rw [labels_val hlab r A, loose, loose, hall _ (filter_subset _ _), Multiset.filter_map,
        Multiset.card_map]
      congr 1
      refine Multiset.ext.2 fun d => ?_
      simp only [Multiset.count_filter, Function.comp_apply, ← hφ_mate, Multiset.mem_map,
        hφ_inj.eq_iff, exists_eq_right]
      split_ifs <;> rfl
    have hsum_loose : ∑ X ∈ pieces p G r f, (loose (X.val.map (p.labelledPorts ports))).card ≤
        cut G n (r · p.s) + ls.length := by
      rw [sum_pieces hlab r]
      simp_rw [hloose_eq]
      exact sum_loose_le hs hw (r · p.s)
    calc 2 ^ p.k * ∑ X ∈ pieces p G r f, (loose (X.val.map (p.labelledPorts ports))).card
        ≤ 2 ^ p.k * (cut G n (r · p.s) + ls.length) := Nat.mul_le_mul_left _ hsum_loose
      _ = 2 ^ p.k * cut G n (r · p.s) + 2 ^ p.k * ls.length := Nat.mul_add ..
      _ ≤ 2 * G.card + γ * p.Q + 2 ^ p.k * ls.length := Nat.add_le_add_right hcut _

private lemma isDisc_nodup_handles {E : Type} {ls : List ℕ} {G : Net (ℕ ⊕ E)} (hD : IsDisc ls G) :
    G.Nodup ∧ Handles 0 G := by
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun v => ?_, 0, fun f hf _ => ?_⟩
  · by_contra hlt
    have hv : v ∈ G := Multiset.count_pos.1 (by omega)
    have hv' : v ∈ G.erase v := Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
    obtain ⟨d, _, hd⟩ := List.exists_cons_of_ne_nil (hD.linked.ne v hv)
    have hdm : d ∈ v := hd ▸ List.mem_cons_self
    have hnd := hD.nodup
    rw [← Multiset.cons_erase hv, allPorts_cons, Multiset.nodup_add] at hnd
    exact Multiset.disjoint_left.1 hnd.2.2 (Multiset.mem_coe.2 hdm) (mem_allPorts.2 ⟨v, hv', hdm⟩)
  · have hcyc : IsCycle (outerVertex ls ::ₘ G) f := by
      refine ⟨fun v hv => ?_, fun d hd => hf.supp d fun h => hd (by simp [h])⟩
      rcases Multiset.mem_cons.1 hv with rfl | hv
      · refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        obtain ⟨l, _, rfl⟩ := List.mem_map.1 hd
        exact hf.supp (.inl l, false) (hD.legs l)
      · exact hf.even v hv
    obtain ⟨φ, hφ1, hφ2⟩ := hD.plane f hcyc
    exact ⟨φ, fun d hd => hφ1 d (by simp [hd]), fun v hv => hφ2 v (by simp [hv])⟩

private lemma card_nonempty_subsets_le {M q : ℕ} (S : Finset (Finset ℕ))
    (hS : ∀ X ∈ S, X.Nonempty ∧ X.card ≤ q ∧ ∀ y ∈ X, y < M) : S.card ≤ M ^ q := by
  let mk (f : Fin q → Fin M) : Finset ℕ := univ.image fun i => (f i).1
  calc S.card ≤ (univ.image mk).card := card_le_card fun X hX => by
        obtain ⟨⟨y₀, hy₀⟩, hcard, hM⟩ := hS X hX
        let e := X.equivFin
        refine mem_image.2 ⟨fun i => if hi : i.1 < X.card then
          ⟨(e.symm ⟨i.1, hi⟩).1, hM _ (e.symm ⟨i.1, hi⟩).2⟩ else ⟨y₀, hM y₀ hy₀⟩, mem_univ _, ?_⟩
        ext y
        simp only [mk, mem_image, mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ => ?_, fun hy =>
          ⟨⟨(e ⟨y, hy⟩).1, lt_of_lt_of_le (e ⟨y, hy⟩).2 hcard⟩, by simp⟩⟩
        split_ifs at hi with h
        · exact hi ▸ (e.symm ⟨i.1, h⟩).2
        · exact hi ▸ hy₀
    _ ≤ (univ : Finset (Fin q → Fin M)).card := card_image_le
    _ = M ^ q := by simp

private lemma multiset_map_injOn {α β : Type} {S : Set α} {f : α → β} (hf : Set.InjOn f S)
    {M₁ M₂ : Multiset α} (h₁ : ∀ x ∈ M₁, x ∈ S) (h₂ : ∀ x ∈ M₂, x ∈ S)
    (heq : M₁.map f = M₂.map f) : M₁ = M₂ := by
  ext x
  by_cases hx : x ∈ S
  · have hcnt : ∀ {M : Multiset α}, (∀ y ∈ M, y ∈ S) → M.count x = (M.map f).count (f x) :=
      fun {M} hM => by
        rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
        congr 1
        exact Multiset.filter_congr fun y hy => ⟨congrArg f, hf hx (hM y hy)⟩
    rw [hcnt h₁, hcnt h₂, heq]
  · rw [Multiset.count_eq_zero.2 fun h => hx (h₁ x h),
        Multiset.count_eq_zero.2 fun h => hx (h₂ x h)]

theorem divisionClaim : DivisionClaim := by
  intro g
  let p₀ : Par := ⟨g + 1, 0⟩
  let c := 69 * (p₀.k + 2) + 1
  let R := (p₀.s + 1) * 5 * p₀.Q
  refine ⟨(c + 2) * R, fun E N hN => ?_⟩
  let a := Nat.log 2 (N.card + 1) + 1
  let p : Par := ⟨g + 1, a⟩
  have hQ : p.Q = p₀.Q := by simp only [Par.Q, p, p₀]
  have hs : p.s = p₀.s := by simp only [Par.s, p, p₀]
  have hd : p.d = a + c := by dsimp only [Par.d, p, p₀, c]; omega
  let e := N.equivFin
  let ports (i : ℕ) : List (Port (ℕ ⊕ E)) := if hi : i < N.card then (e.symm ⟨i, hi⟩).1 else []
  let Φ (X : Finset ℕ) : Net (ℕ ⊕ E × (ℕ × ℕ)) := X.val.map (p.labelledPorts ports)
  let Xs : Finset (Finset ℕ) := (range (2 ^ (p.hb * 5))).powerset.filter fun X =>
    p.Passes ports X ∧ X.card ≤ p.Q ∧ Linked (Φ X) ∧ ∀ y ∈ X, p.vert y < N.card
  let Ps := Xs.image Φ
  have hports_mem : ∀ i < N.card, ports i ∈ N := fun i hi => by
    simpa [ports, hi] using (e.symm ⟨i, hi⟩).2
  have hports_inj : Set.InjOn ports (range N.card) := fun i hi j hj heq => by
    simp only [ports, mem_range.1 hi, mem_range.1 hj, ↓reduceDIte] at heq
    exact congrArg Fin.val (e.symm.injective (Subtype.ext heq))
  have hren : ∀ y, rename Prod.fst (p.labelledPorts ports y) = ports (p.vert y) := fun y => by
    refine List.ext_getElem (by simp [rename, Par.labelledPorts]) fun j hj _ => ?_
    simp only [rename, Par.labelledPorts, List.getElem_map, List.getElem_mapIdx]
    rcases (ports (p.vert y))[j] with ⟨_ | _, _⟩ <;> rfl
  have hjoin : ∀ H : Multiset (Finset ℕ),
      (H.map Φ).join = (H.bind Finset.val).map (p.labelledPorts ports) := fun H => by
    rw [Multiset.map_bind]; rfl
  have hcard : Ps.card ≤ (N.card + 2) ^ ((c + 2) * R) := by
    have ha : 2 ^ a ≤ (N.card + 2) ^ 2 := by
      have : 2 ^ a = 2 * 2 ^ Nat.log 2 (N.card + 1) := pow_succ' 2 _
      nlinarith [Nat.pow_log_le_self 2 (Nat.succ_ne_zero N.card)]
    calc Ps.card ≤ Xs.card := card_image_le
      _ ≤ (2 ^ (p.hb * 5)) ^ p.Q := card_nonempty_subsets_le Xs fun X hX => by
          obtain ⟨hP, hQ', _⟩ := (mem_filter.1 hX).2
          exact ⟨hP.1, hQ', hP.2.1⟩
      _ = (2 ^ a * 2 ^ c) ^ R := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
          refine congrArg (2 ^ ·) ?_
          rw [Par.hb, hd, hs, hQ]
          dsimp only [R]
          rw [Nat.mul_assoc (a + c), Nat.mul_assoc (a + c)]
      _ ≤ ((N.card + 2) ^ 2 * (N.card + 2) ^ c) ^ R :=
          Nat.pow_le_pow_left (Nat.mul_le_mul ha (Nat.pow_le_pow_left (by omega) c)) R
      _ = (N.card + 2) ^ ((c + 2) * R) := by rw [← pow_add, ← pow_mul, add_comm 2 c]
  refine ⟨ℕ × ℕ, Ps, hcard, fun q hq => ?_, fun ls G hD hGN => ?_⟩
  · obtain ⟨X, hX, rfl⟩ := mem_image.1 hq
    obtain ⟨hP, hQ', hL, hV⟩ := (mem_filter.1 hX).2
    refine ⟨Multiset.map_eq_zero.not.2 (Finset.val_eq_zero.not.2 hP.1.ne_empty), ?_, hL, fun v hv => ?_⟩
    · calc (Φ X).card = X.card := by simp [Φ]
        _ ≤ p.Q := hQ'
        _ ≤ (c + 2) * R := by
            rw [hQ]
            dsimp only [R]
            rw [← Nat.mul_assoc]
            exact Nat.le_mul_of_pos_left _
              (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (by decide)))
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv
      rw [hren y]
      exact hports_mem _ (hV y hy)
  · obtain ⟨hGnd, hGhan⟩ := isDisc_nodup_handles hD
    let G' : Finset ℕ := (range N.card).filter fun i => ports i ∈ G
    have hG'eq : G'.val.map ports = G := by
      refine (Multiset.Nodup.ext
        (G'.nodup.map_on fun i hi j hj =>
          hports_inj (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1)
        hGnd).2 fun v => ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hv
        have hi' : i ∈ G' := hi
        exact (mem_filter.1 hi').2
      · let j := e ⟨v, hGN v hv⟩
        have hpj : ports j.1 = v := by simp [ports, j, j.2]
        exact Multiset.mem_map.2 ⟨j.1, mem_filter.2 ⟨mem_range.2 j.2, hpj.symm ▸ hv⟩, hpj⟩
    have hOS : OnSurface ports G' ls 0 :=
      ⟨fun v hv => hN _ (hports_mem v (mem_range.1 (mem_filter.1 hv).1)),
       fun v hv l hl => hD.legs l (mem_allPorts.2 ⟨ports v, (mem_filter.1 hv).2, hl⟩),
       hG'eq ▸ hD.nodup, hG'eq ▸ hD.paired, hG'eq ▸ hGhan⟩
    have hG'lt : ∀ v ∈ G', v < 2 ^ p.a := fun v hv =>
      lt_trans (lt_trans (mem_range.1 (mem_filter.1 hv).1) (Nat.lt_succ_self _))
        (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (N.card + 1))
    obtain ⟨H₀X, hUniq, hProps, hLoose⟩ := piecesClaim ℕ E p ports G' ls 0 hOS hG'lt
    obtain ⟨h0Pass, h0Vert, h0Pair⟩ := (hUniq H₀X.val).2 rfl
    have h0Xs : ∀ X ∈ H₀X, X ∈ Xs := fun X hX => by
      have hP := h0Pass X hX
      refine mem_filter.2 ⟨mem_powerset.2 fun y hy => mem_range.2 (hP.2.1 y hy),
        hP, (hProps X hX).1, (hProps X hX).2 fun v hv => hD.linked.ne _ (mem_filter.1 hv).2,
        fun y hy => ?_⟩
      have : p.vert y ∈ G' := by
        rw [← mem_val, ← h0Vert]
        exact Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨X, hX, hy⟩)
      exact mem_range.1 (mem_filter.1 this).1
    refine ⟨H₀X.val.map Φ, ?_, fun H => ⟨fun ⟨hHPs, hHjoin, hHpair⟩ => ?_, fun hH => ?_⟩⟩
    · have hGcard : G'.card = G.card := by simpa [← hG'eq] using (Multiset.card_map ports G'.val).symm
      rw [Multiset.map_map]
      change g * ∑ X ∈ H₀X, (loose (Φ X)).card ≤ _
      set S := ∑ X ∈ H₀X, (loose (Φ X)).card
      have h2 : 2 ^ g * S ≤ G.card + 2 ^ g * ls.length := by
        have hp : 2 ^ p.k = 2 * 2 ^ g := pow_succ' 2 g
        rw [hp, mul_assoc, mul_assoc, hGcard, zero_mul, add_zero] at hLoose
        omega
      rcases le_total S ls.length with hle | hle <;> nlinarith [Nat.lt_two_pow_self (n := g)]
    · let lift (q : Net (ℕ ⊕ E × (ℕ × ℕ))) : Finset ℕ :=
        if hq : ∃ X ∈ Xs, Φ X = q then hq.choose else ∅
      have hlift : ∀ q ∈ H, lift q ∈ Xs ∧ Φ (lift q) = q := fun q hq => by
        have hex : ∃ X ∈ Xs, Φ X = q := mem_image.1 (hHPs q hq)
        rw [show lift q = hex.choose from dif_pos hex]
        exact hex.choose_spec
      let HX := H.map lift
      have hHXs : ∀ X ∈ HX, X ∈ Xs := fun X hX => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hX
        exact (hlift q hq).1
      have hHmap : HX.map Φ = H := by
        rw [Multiset.map_map]
        refine (Multiset.map_congr rfl fun q hq => ?_).trans (Multiset.map_id' H)
        dsimp only [Function.comp_apply, id]
        exact (hlift q hq).2
      have hvert : (HX.bind Finset.val).map p.vert = G'.val := by
        refine multiset_map_injOn hports_inj (fun i hi => ?_) (fun i hi => (mem_filter.1 hi).1) ?_
        · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hi
          obtain ⟨X, hX, hyX⟩ := Multiset.mem_bind.1 hy
          exact mem_range.2 ((mem_filter.1 (hHXs X hX)).2.2.2.2 y hyX)
        · rw [hG'eq, ← hHjoin, ← hHmap, hjoin, Multiset.map_map, Multiset.map_map]
          exact Multiset.map_congr rfl fun y _ => (hren y).symm
      have hHXeq : HX = H₀X.val := (hUniq HX).1
        ⟨fun X hX => (mem_filter.1 (hHXs X hX)).2.1, hvert, by rwa [← hjoin, hHmap]⟩
      rw [← hHmap, hHXeq]
    · subst hH
      refine ⟨fun q hq => ?_, ?_, by rwa [hjoin]⟩
      · obtain ⟨X, hX, rfl⟩ := Multiset.mem_map.1 hq
        exact mem_image_of_mem Φ (h0Xs X hX)
      · rw [hjoin, Multiset.map_map, ← hG'eq, ← h0Vert, Multiset.map_map]
        exact Multiset.map_congr rfl fun y _ => hren y

end GaussianFoundations.Seed.Division
