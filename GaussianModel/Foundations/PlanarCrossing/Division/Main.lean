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

theorem piecesClaim : PiecesClaim := by
  sorry

theorem divisionClaim : DivisionClaim := by
  sorry

end GaussianFoundations.Seed.Division
