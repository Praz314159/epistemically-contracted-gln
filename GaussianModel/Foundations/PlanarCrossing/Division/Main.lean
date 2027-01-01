import GaussianModel.Foundations.PlanarCrossing.Division.Graph
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Finset Classical

namespace GaussianFoundations.Seed.Division

/-! ### Bit-field piece encoding and canonical division -/

lemma fld_succ (w y i : ℕ) : fld w y (i + 1) = fld w (y / 2 ^ w) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, ← pow_add, mul_add_one, add_comm]

private lemma fld_ext {w n x y : ℕ} (hx : x < 2 ^ (w * n)) (hy : y < 2 ^ (w * n))
    (h : ∀ i < n, fld w x i = fld w y i) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    rw [mul_add_one, add_comm, pow_add] at hx hy
    refine Nat.ext_div_mod (n := 2 ^ w) (ih (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy) fun i hi => ?_) ?_
    · simpa only [fld_succ] using h (i + 1) (by omega)
    · simpa [fld] using h 0 (by omega)

private lemma exists_fld (w n : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 2 ^ w) :
    ∃ y < 2 ^ (w * n), ∀ i < n, fld w y i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := ih (f <| · + 1) fun _ => h _
    refine ⟨f 0 + y * 2 ^ w, by rw [mul_add_one, pow_add]; nlinarith [h 0], ?_⟩
    rintro (_ | i) hi
    · simp [fld, Nat.mod_eq_of_lt (h 0)]
    · rw [fld_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt (h 0), zero_add, e i (by omega)]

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
  refine (sum_pieces h r Finset.val).trans ?_
  simp only [labels_val h, ← Multiset.bind_singleton _ f]
  exact sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem (r · p.s) hv) _

lemma exists_labels (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (hG : ∀ v ∈ G, v < 2 ^ p.a)
    (hr : ∀ v ∈ G, ∀ t, r v t < 2 ^ p.d) :
    ∃ f, Labels p G n f ∧ ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t := by
  choose! H H1 H2 using fun v hv => exists_fld p.d (p.s + 1) (r v) (hr v hv)
  have le : 2 ^ p.a ≤ 2 ^ p.hb := Nat.pow_le_pow_right two_pos (by simp only [Par.hb, Par.d]; nlinarith)
  choose! f f1 f2 using fun v (hv : v ∈ G) =>
    exists_fld p.hb 5 (fun j => if j < 3 then H (n v j) else if j = 3 then H v else v) fun j => by
      split_ifs with hj
      exacts [H1 _ (hn v hv j hj), H1 v hv, (hG v hv).trans_le le]
  refine ⟨f, ⟨f1, fun v hv => f2 v hv 4 (by omega), fun v hv j hj => ?_⟩, fun v hv t ht => ?_⟩
  · simp [f2 v hv j (by omega), f2 _ (hn v hv j hj) 3, hj]
  · simp [Par.own, Par.nb, f2 v hv 3, H2 v hv t (by omega)]

lemma labels_step_iff (hn : ∀ v ∈ G, ∀ j < 3, n v j ∈ G) (h : Labels p G n f)
    (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t) {X : Finset ℕ} (hX : X ⊆ G.image f)
    {t v : ℕ} (ht : t < p.s) (hv : v ∈ G)
    (all : ∀ u ∈ G, r u t % 2 ^ p.a = r v t % 2 ^ p.a → f u ∈ X) :
    Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (f v) ↔
      Step (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t v := by
  have hnb (u) (hu : u ∈ G) (j) (hj : j < 3) (m) (hm : m ≤ p.s) : p.nb (f u) j m = r (n u j) m :=
    (congrArg (fld p.d · m) (h.2.2 u hu j hj)).trans (hr _ (hn u hu j hj) m hm)
  have hsum (φ ψ : ℕ → ℕ) (hφ : ∀ u ∈ G, φ (f u) = ψ u) :
      (∑ y ∈ X, if p.own y t % 2 ^ p.a = r v t % 2 ^ p.a then φ y else 0) =
        ∑ u ∈ G, if r u t % 2 ^ p.a = r v t % 2 ^ p.a then ψ u else 0 := by
    rw [sum_subset hX fun y hy hyX => by
          obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
          exact if_neg fun e => hyX (all u hu (hr u hu t ht.le ▸ e)),
      sum_image fun _ hu _ hw => labels_inj h hu hw]
    exact sum_congr rfl fun u hu => by rw [hr u hu t ht.le, hφ u hu]
  simp only [Step, Choice, hr v hv t ht.le, hr v hv (t + 1) ht]
  have hm : mass (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (r v t % 2 ^ p.a) =
      mass (2 ^ p.k) (2 ^ p.a) G r (fun v j => r (n v j)) t (r v t % 2 ^ p.a) :=
    hsum _ _ fun u hu => by congr 2; exact sum_congr rfl fun j hj => by rw [hnb u hu j (mem_range.1 hj) t ht.le]
  have hp (B) : pull (2 ^ p.a) X p.own p.nb t (r v t % 2 ^ p.a) B =
      pull (2 ^ p.a) G r (fun v j => r (n v j)) t (r v t % 2 ^ p.a) B :=
    hsum _ _ fun u hu => sum_congr rfl fun j hj => by
      rw [hnb u hu j (mem_range.1 hj) t ht.le, hnb u hu j (mem_range.1 hj) (t + 1) ht]
  simp only [hm, hp]

theorem pieces_only (h : Labels p G n f) (hs : OnSurface ports G ls γ) (hw : Wire ports G n)
    (ht : Solves G n p r) (hr : ∀ v ∈ G, ∀ t ≤ p.s, p.own (f v) t = r v t)
    {H : Multiset (Finset ℕ)} (pass : ∀ X ∈ H, p.Passes ports X)
    (cover : (H.bind Finset.val).map p.vert = G.val)
    (paired : Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) :
    H = (pieces p G r f).val := by
  have nd : ((H.bind Finset.val).map p.vert).Nodup := cover ▸ G.nodup
  have inY {X y} (hX : X ∈ H) (hy : y ∈ X) : y ∈ H.bind Finset.val := Multiset.mem_bind.2 ⟨X, hX, hy⟩
  have inG {y} (hy : y ∈ H.bind Finset.val) : p.vert y ∈ G := by
    rw [mem_def, ← cover]; exact Multiset.mem_map_of_mem _ hy
  have disj {X X' y} (hX : X ∈ H) (hX' : X' ∈ H.erase X) (hy : y ∈ X) : y ∉ X' := fun hy' => by
    have := nd.of_map _
    rw [← Multiset.cons_erase hX, Multiset.cons_bind, Multiset.nodup_add] at this
    exact Multiset.disjoint_left.1 this.2.2 hy (Multiset.mem_bind.2 ⟨X', hX', hy'⟩)
  choose! f' f1 f2 using fun v (hv : v ∈ G) =>
    Multiset.mem_map.1 (cover.symm ▸ hv : v ∈ (H.bind Finset.val).map p.vert)
  have inv {y} (hy : y ∈ H.bind Finset.val) : f' (p.vert y) = y :=
    Multiset.inj_on_of_nodup_map nd _ (f1 _ (inG hy)) _ hy (f2 _ (inG hy))
  choose! P P1 P2 using show ∀ v ∈ G, ∃ X ∈ H, f' v ∈ X from fun v hv => Multiset.mem_bind.1 (f1 v hv)
  have ps (v hv) := pass _ (P1 v hv)
  have lab : Labels p G n f' := by
    refine ⟨fun v hv => (ps v hv).2.1 _ (P2 v hv), f2, fun v hv j hj => ?_⟩
    by_cases! ex : ∀ e b, (ports v)[j]? ≠ some (.inr e, b)
    · rw [hw.2.2 v hv j ex]; exact (ps v hv).2.2.1 _ (P2 v hv) j hj (by rwa [f2 v hv])
    obtain ⟨e, b, he⟩ := ex
    have hget : (p.labelledPorts ports (f' v))[j]? = _ := List.getElem?_mapIdx ..
    rw [f2 v hv, he] at hget
    obtain ⟨y, hy, hd⟩ : ∃ y ∈ H.bind Finset.val, _ ∈ p.labelledPorts ports y := by
      simpa only [mem_allPorts, Multiset.mem_map, exists_exists_and_eq_and] using edge_mate paired
        (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ (f1 v hv), List.mem_of_getElem? hget⟩)
    obtain ⟨i, hi, eq⟩ := List.mem_mapIdx.1 hd
    rcases hd' : (ports (p.vert y))[i] with ⟨_ | e', b'⟩
    · simp [hd'] at eq
    simp only [hd', Sum.map_inr, Prod.mk.injEq, Sum.inr.injEq] at eq
    obtain ⟨⟨rfl, eq⟩, rfl⟩ := eq
    rw [port_owner hs (hw.1.1 v hv j hj) (inG hy) (hw.2.1 v hv j _ _ he) (hd' ▸ List.getElem_mem hi), inv hy]
    cases b <;> simp at eq <;> omega
  have all {X v t} (hX : X ∈ H) (hv : f' v ∈ X) (le : t ≤ p.s) (u) (hu : u ∈ G)
      (e : p.own (f' u) t % 2 ^ p.a = p.own (f' v) t % 2 ^ p.a) : f' u ∈ X := by
    obtain ⟨y, hy, e1⟩ := (pass X hX).2.2.2.2.2.1 _ hv t le
    obtain ⟨y', hy', e2⟩ := (ps u hu).2.2.2.2.2.1 _ (P2 u hu) t le
    obtain rfl : y' = y := by rw [← inv (inY (P1 u hu) hy'), e2, e, ← e1, inv (inY hX hy)]
    obtain rfl : P u = X := by_contra fun ne => disj hX ((Multiset.mem_erase_of_ne ne).2 (P1 u hu)) hy hy'
    exact P2 u hu
  have sub {X} (hX : X ∈ H) : X ⊆ G.image f' := fun y hy => mem_image.2 ⟨_, inG (inY hX hy), inv (inY hX hy)⟩
  have hsol := solves_unique hw.1 ⟨fun v hv => ((ps v hv).2.2.2.1 _ (P2 v hv)).trans (f2 v hv),
    fun t lt v hv => (labels_step_iff hw.1.1 lab (fun _ _ _ _ => rfl) (sub (P1 v hv)) lt hv
      (all (P1 v hv) (P2 v hv) lt.le)).1 ((ps v hv).2.2.2.2.1 _ (P2 v hv) t lt),
    fun v hv => (ps v hv).2.2.2.2.2.2.1 _ (P2 v hv)⟩ ht
  have hfld3 (v) (hv : v ∈ G) : fld p.hb (f' v) 3 = fld p.hb (f v) 3 :=
    fld_ext (w := p.d) (n := p.s + 1) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
      fun t ht' => (hsol v hv t (by omega)).trans (hr v hv t (by omega)).symm
  have eq (v) (hv : v ∈ G) : f' v = f v := fld_ext (lab.1 v hv) (h.1 v hv) fun j hj => by
    obtain hj | rfl | rfl : j < 3 ∨ j = 3 ∨ j = 4 := by omega
    · rw [lab.2.2 v hv j hj, h.2.2 v hv j hj, hfld3 _ (hw.1.1 v hv j hj)]
    · exact hfld3 v hv
    · exact (lab.2.1 v hv).trans (h.2.1 v hv).symm
  have key {X v} (hX : X ∈ H) (hv : v ∈ G) (m : f' v ∈ X) : (G.filter (r · p.s = r v p.s)).image f = X := by
    refine subset_antisymm (image_subset_iff.2 fun u hu => ?_) fun y hy => ?_
    · obtain ⟨hu, e⟩ := mem_filter.1 hu
      exact eq u hu ▸ all hX m le_rfl u hu (by rw [hsol u hu _ le_rfl, hsol v hv _ le_rfl, e])
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 (sub hX hy)
      rw [eq u hu, labels_mem h hu, ← hsol u hu _ le_rfl, ← hsol v hv _ le_rfl,
        (pass X hX).2.2.2.2.2.2.2 _ m _ hy]
  refine (Multiset.Nodup.ext (Multiset.nodup_iff_ne_cons_cons.2 fun X H' e => ?_) (Finset.nodup _)).2
    fun X => ⟨fun hX => ?_, fun hX => ?_⟩
  · have hX : X ∈ H := by simp [e]
    obtain ⟨y, hy⟩ := (pass X hX).1
    exact disj hX (by simp [e]) hy hy
  · obtain ⟨y, hy⟩ := (pass X hX).1
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (sub hX hy)
    exact mem_image.2 ⟨_, mem_image_of_mem _ hv, key hX hv hy⟩
  · obtain ⟨_, hA, rfl⟩ := mem_image.1 hX
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
    exact key (P1 v hv) hv (P2 v hv) ▸ P1 v hv

end Pieces

private lemma allPorts_map {W W' : Type} (ι : W → W') (N : Net W) :
    allPorts (N.map (List.map (Prod.map ι id))) = (allPorts N).map (Prod.map ι id) := by
  simp [allPorts, Multiset.bind_map, Multiset.map_bind]

private lemma countP_ports {W : Type} (ports : ℕ → List (Port W)) (S : Finset ℕ)
    (P : Port W → Prop) [DecidablePred P] :
    ((allPorts (S.val.map ports)).filter P).card = ∑ v ∈ S, (ports v).countP (P ·) := by
  simp only [allPorts, Multiset.filter_bind, Multiset.card_bind, Multiset.map_map,
    Function.comp, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  rfl

private lemma countP_le_add {α : Type} (P Q : α → Bool) (l : List α) (F : ℕ → ℕ)
    (h : ∀ j d, l[j]? = some d → P d → Q d ∨ 0 < F j) :
    l.countP P ≤ l.countP Q + ∑ j ∈ range l.length, F j := by
  induction l generalizing F with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (F <| · + 1) fun j => h (j + 1)
    have h2 := h 0 a rfl
    simp only [List.countP_cons, List.length_cons, sum_range_succ']; clear h ih; grind

theorem piecesClaim : PiecesClaim := by
  intro L E p ports G ls γ hs hG
  obtain ⟨n, hw⟩ := exists_wire hs
  obtain ⟨r, hsol, hr_lt, hr_rep, hconn, hcard, hcut⟩ :=
    exists_history hw.1 hG fun c hc => sparse hs hw c hc
  obtain ⟨f, h, hr⟩ := exists_labels hw.1.1 hG hr_lt
  choose! o o1 o2 using fun d => (mem_ports (G := G) (f := ports) (d := d)).1
  have own {v d} (hv : v ∈ G) (hd : d ∈ ports v) : o d = v :=
    have m := mem_ports.2 ⟨v, hv, hd⟩; port_owner hs (o1 d m) hv (o2 d m) hd
  let ι : L ⊕ E → L ⊕ E × ℕ × ℕ :=
    Sum.map id fun e => (e, fld p.hb (f (o (.inr e, true))) 3, fld p.hb (f (o (.inr e, false))) 3)
  have net {S : Finset ℕ} (hS : S ⊆ G) :
      (S.val.map f).map (p.labelledPorts ports) = (S.val.map ports).map (List.map (Prod.map ι id)) := by
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun v hv => List.ext_getElem? fun j => ?_
    replace hv := hS hv
    simp only [Function.comp, Par.labelledPorts, h.2.1 v hv, List.getElem?_mapIdx, List.getElem?_map]
    rcases he : (ports v)[j]? with _ | ⟨l | e, b⟩
    · rfl
    · rfl
    have hj : j < 3 := (List.getElem?_eq_some_iff.1 he).1.trans_le (hs.1 v hv)
    have e1 := own hv (List.mem_of_getElem? he)
    have e2 := own (hw.1.1 v hv j hj) (hw.2.1 v hv j _ _ he)
    cases b <;> simp only [Bool.not_true, Bool.not_false] at e2 <;> simp [ι, e1, e2, h.2.2 v hv j hj]
  refine ⟨pieces p G r f, fun H => ⟨fun ⟨a, b, c⟩ => pieces_only h hs hw hsol hr a b c, ?_⟩,
    forall_mem_image.2 fun A _ => ⟨card_image_le.trans (hcard A), fun ne => ?_⟩, ?_⟩
  · rintro rfl
    refine ⟨forall_mem_image.2 (forall_mem_image.2 fun u hu => ?_), ?_, ?_⟩
    · have ind {P : ℕ → Prop} (hP : ∀ v ∈ G, r v p.s = r u p.s → P (f v)) :
          ∀ y ∈ (G.filter (r · p.s = r u p.s)).image f, P y :=
        forall_mem_image.2 fun v hv => hP v (mem_filter.1 hv).1 (mem_filter.1 hv).2
      refine ⟨⟨f u, (labels_mem h hu).2 rfl⟩, ind fun v hv _ => h.1 v hv,
        ind fun v hv _ j hj no => ?_, ind fun v hv _ => ?_, ind fun v hv e t lt => ?_,
        ind fun v hv e t le => ?_, ind fun v hv _ => hr v hv _ le_rfl ▸ hsol.2.2 v hv,
        ind fun v hv e => ind fun w hw e' => by rw [hr v hv _ le_rfl, hr w hw _ le_rfl, e, e']⟩
      · rw [h.2.1 v hv] at no; rw [h.2.2 v hv j hj, hw.2.2 v hv j no]
      · rw [hr v hv 0 (Nat.zero_le _), hsol.1 v hv, h.2.1 v hv]
      · refine (labels_step_iff hw.1.1 h hr (image_subset_image (filter_subset _ _)) lt hv
          fun w hw e' => (labels_mem h hw).2 ?_).2 (hsol.2.1 t lt v hv)
        rw [← (hr_rep w hw t lt.le).2, e', (hr_rep v hv t lt.le).2, e]
      · obtain ⟨m, e'⟩ := hr_rep v hv t le
        exact ⟨_, (labels_mem h m).2 (e'.trans e), by rw [h.2.1 _ m, hr v hv t le]⟩
    · rw [bind_pieces h r, Multiset.map_map]
      exact (Multiset.map_congr rfl h.2.1).trans (Multiset.map_id' _)
    · rw [bind_pieces h r, net subset_rfl]
      have hp : outerVertex ls ::ₘ (G.val.map ports).map (List.map (Prod.map ι id)) =
          (outerVertex ls ::ₘ G.val.map ports).map (List.map (Prod.map ι id)) := by
        rw [Multiset.map_cons]; congr 1; simp [outerVertex, ι]
      rw [hp, Paired, allPorts_map, Multiset.map_map,
        show mate ∘ Prod.map ι id = Prod.map ι id ∘ mate from rfl, ← Multiset.map_map, hs.2.2.2.1]
  · rw [labels_val h r, net (filter_subset _ _)]
    have hlink : Linked ((G.filter (r · p.s = A)).val.map ports) := by
      refine ⟨Multiset.forall_mem_map_iff.2 fun v hv => ne v (mem_filter.1 hv).1, fun c hc d hd d' hd' cd => ?_⟩
      replace hc (v) (hv : v ∈ G) (e : r v p.s = A) := hc _ (Multiset.mem_map_of_mem _ (mem_filter.2 ⟨hv, e⟩))
      have hsp := hconn.2.2 (fun v => r v p.s = A → ∀ d ∈ ports v, c d.1) fun v hv j hj e => by
        obtain e' | ⟨w, b, d1, d2⟩ := wire_cases hw hv j
        · rw [e']
        replace d1 := List.mem_of_getElem? d1
        exact ⟨fun a e' d hd => hc _ (hw.1.1 v hv j hj) e' _ d2 _ hd (a (e.symm.trans e') (_, b) d1),
          fun a e' d hd => hc _ hv e' _ d1 _ hd (a (e.trans e') (_, !b) d2)⟩
      obtain ⟨u, hu, du⟩ := mem_ports.1 hd; obtain ⟨v, hv, dv⟩ := mem_ports.1 hd'
      rw [mem_filter] at hu hv
      have a := (hsp u hu.1).1 fun e x hx => hc u hu.1 e _ du _ hx cd
      exact (hsp v hv.1).2 (by dsimp only at a ⊢; rw [hv.2]; rwa [hu.2] at a) hv.2 _ dv
    refine ⟨Multiset.forall_mem_map_iff.2 fun v hv => by simpa using hlink.ne v hv, fun c hc => ?_⟩
    simp only [allPorts_map, Multiset.forall_mem_map_iff, List.forall_mem_map] at hc ⊢
    exact hlink.spread (c ∘ ι) (Multiset.forall_mem_map_iff.2 hc)
  · have legs : ∑ v ∈ G, (ports v).countP (fun d => decide d.1.isLeft) ≤ ls.length := by
      rw [← countP_ports, ← List.length_map (fun l => ((.inl l, true) : Port (L ⊕ E))), ← Multiset.coe_card]
      refine Multiset.card_le_card ((Multiset.le_iff_subset (hs.2.2.1.filter _)).2 fun ⟨w, b⟩ hd => ?_)
      obtain ⟨m, e⟩ := Multiset.mem_filter.1 hd
      obtain ⟨l, rfl⟩ : ∃ l, w = .inl l := by cases w <;> simp_all
      have no (l) : (.inl l, false) ∉ allPorts (G.val.map ports) := fun m =>
        have ⟨v, hv, m⟩ := mem_ports.1 m; hs.2.1 v hv l m
      cases b
      · exact (no l m).elim
      · have hm : mate (.inl l, true) ∈ allPorts (outerVertex ls ::ₘ G.val.map ports) :=
          hs.2.2.2.1 ▸ Multiset.mem_map_of_mem _ (by simp [m])
        simpa [no, outerVertex] using hm
    suffices le : ∑ X ∈ pieces p G r f, (loose (X.val.map (p.labelledPorts ports))).card ≤
        ls.length + cut G n (r · p.s) by
      linarith [Nat.mul_le_mul_left (2 ^ p.k) le, hcut]
    refine le_trans ?_ (Nat.add_le_add_right legs _)
    rw [sum_pieces h r, cut, ← sum_add_distrib,
      ← sum_fiberwise_of_maps_to (s := G) fun v hv => mem_image_of_mem (r · p.s) hv]
    refine sum_le_sum fun A _ => ?_
    rw [labels_val h r, net (filter_subset _ _)]
    refine le_trans (b := (loose ((G.filter (r · p.s = A)).val.map ports)).card) (by
      rw [loose, loose, allPorts_map, Multiset.filter_map, Multiset.card_map]
      refine Multiset.card_le_card (Multiset.le_iff_count.2 fun ⟨w, b⟩ => ?_)
      simp only [Multiset.count_filter, Function.comp_apply]
      by_cases hm : mate (w, b) ∈ allPorts ((G.filter (r · p.s = A)).val.map ports)
      · rw [if_neg fun h => h (Multiset.mem_map_of_mem (Prod.map ι id) hm)]; exact Nat.zero_le _
      · split_ifs <;> omega) ?_
    rw [loose, @countP_ports]
    refine sum_le_sum fun v m => ?_
    obtain ⟨hv, rfl⟩ := mem_filter.1 m
    refine (countP_le_add _ _ _ _ ?_).trans (Nat.add_le_add_left (sum_le_sum_of_subset (range_mono (hs.1 v hv))) _)
    rintro j ⟨l | e, b⟩ he no
    · simp
    rw [@decide_eq_true_eq] at no
    have hj : j < 3 := (List.getElem?_eq_some_iff.1 he).1.trans_le (hs.1 v hv)
    refine .inr (Nat.pos_of_ne_zero fun z => no (mem_ports.2 ⟨_, mem_filter.2 ⟨hw.1.1 v hv j hj, ?_⟩,
      hw.2.1 v hv j _ _ he⟩))
    simpa using z

private lemma rename_labelledPorts {L E : Type} (p : Par) (ports : ℕ → List (Port (L ⊕ E))) (y : ℕ) :
    rename Prod.fst (p.labelledPorts ports y) = ports (p.vert y) := by
  refine List.ext_getElem? fun j => ?_
  simp only [rename, Par.labelledPorts, List.getElem?_mapIdx, List.getElem?_map]
  rcases (ports (p.vert y))[j]? with _ | ⟨l | e, b⟩ <;> rfl

theorem divisionClaim : DivisionClaim := by
  intro g
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ a, (Par.mk (g + 1) a).Q = Q := ⟨2 ^ (69 * (g + 1 + 2)), fun _ => by rw [Par.Q]⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ a, 1 ≤ a → (Par.mk (g + 1) (a + 1)).hb * 5 ≤ a * C :=
    ⟨(Par.mk (g + 1) 2).hb * 5, fun a ha => by
      simp only [Par.hb, Par.d, Par.s, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))⟩
  refine ⟨Q + C * Q, fun E N deg => ?_⟩
  obtain ⟨p, hk, rfl, ha, hb⟩ : ∃ p : Par,
      p.k = g + 1 ∧ p.Q = Q ∧ #N ≤ 2 ^ p.a ∧ 2 ^ (p.hb * 5) ≤ (#N + 2) ^ C := by
    refine ⟨⟨g + 1, Nat.log 2 (#N + 2) + 1⟩, rfl, hQ _,
      le_self_add.trans (Nat.lt_pow_succ_log_self one_lt_two _).le, ?_⟩
    refine (Nat.pow_le_pow_right two_pos (hC _ (Nat.log_pos one_lt_two (by omega)))).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  obtain ⟨ports, idx, i1, i2⟩ : ∃ (ports : ℕ → List (Port (ℕ ⊕ E))) (idx : _ → ℕ),
      (∀ i < #N, ports i ∈ N ∧ idx (ports i) = i) ∧ ∀ v ∈ N, idx v < #N ∧ ports (idx v) = v :=
    ⟨fun i => if h : i < #N then N.equivFin.symm ⟨i, h⟩ else [],
      fun v => if h : v ∈ N then N.equivFin ⟨v, h⟩ else 0,
      fun i h => by simp [h], fun v h => by simp [h]⟩
  let net (X : Finset ℕ) := X.val.map (p.labelledPorts ports)
  obtain ⟨All, hAll_card, hAll_mem⟩ : ∃ All : Finset (Finset ℕ),
      #All ≤ (p.Q + 1) * ((#N + 2) ^ C) ^ p.Q ∧ ∀ X, X ∈ All ↔ #X ≤ p.Q ∧ ∀ y ∈ X, y < 2 ^ (p.hb * 5) := by
    refine ⟨(range (p.Q + 1)).biUnion (powersetCard · (range (2 ^ (p.hb * 5)))), ?_,
      by simp [subset_iff, Nat.lt_succ_iff]⟩
    refine (card_biUnion_le_card_mul _ _ (((#N + 2) ^ C) ^ p.Q) fun i hi => ?_).trans (by rw [card_range])
    rw [card_powersetCard, card_range]
    exact (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (mem_range_succ_iff.1 hi)))
  let Ok := All.filter fun X => p.Passes ports X ∧ Linked (net X) ∧ ∀ y ∈ X, p.vert y < #N
  refine ⟨ℕ × ℕ, Ok.image net, card_image_le.trans ((card_filter_le _ _).trans ?_),
    forall_mem_image.2 fun X hX => ?_, fun ls G disc sub => ?_⟩
  · rw [pow_add, pow_mul]
    exact hAll_card.trans (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)))
  · obtain ⟨a, b, c, d⟩ := mem_filter.1 hX
    exact ⟨by simpa [net] using b.1.ne_empty, le_add_right (by simpa [net] using ((hAll_mem X).1 a).1), c,
      Multiset.forall_mem_map_iff.2 fun y hy => rename_labelledPorts p ports y ▸ (i1 _ (d y hy)).1⟩
  have back : (G.map idx).map ports = G := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun v hv => (i2 v (sub v hv)).2).trans (Multiset.map_id' _)
  have nd : G.Nodup := Multiset.nodup_iff_ne_cons_cons.2 fun v G' e => by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (disc.linked.ne v (by simp [e]))
    have := disc.nodup
    rw [e, allPorts_cons, Multiset.nodup_add] at this
    exact Multiset.disjoint_left.1 this.2.2 (Multiset.mem_coe.2 hd) (by simp [hd])
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, G.map idx = V.val := ⟨⟨G.map idx, .of_map ports (back.symm ▸ nd)⟩, rfl⟩
  rw [hV] at back
  have inG (v) (hv : v ∈ V) : ports v ∈ G := back ▸ Multiset.mem_map_of_mem _ hv
  have lt : ∀ v ∈ V.val, v < #N := hV ▸ Multiset.forall_mem_map_iff.2 fun v hv => (i2 v (sub v hv)).1
  have surf : OnSurface ports V ls 0 := by
    refine ⟨fun v hv => deg _ (sub _ (inG v hv)), fun v hv l m => disc.legs l (mem_allPorts.2 ⟨_, inG v hv, m⟩),
      back.symm ▸ disc.nodup, back.symm ▸ disc.paired, 0, ?_⟩
    rw [back]; intro f hf _
    obtain ⟨φ, a, b⟩ := disc.plane f ⟨Multiset.forall_mem_cons.2 ⟨List.sum_eq_zero (by
      simp only [outerVertex, List.forall_mem_map]; exact fun l _ => hf.supp _ (disc.legs l)), hf.even⟩,
      fun d hd => hf.supp d fun m => hd (by simp [m])⟩
    exact ⟨φ, fun d m => a d (by simp [m]), fun v m => b v (by simp [m])⟩
  obtain ⟨H₀, only, small, cut⟩ := piecesClaim _ _ p ports V ls 0 surf fun v hv => (lt v hv).trans_le ha
  have join (H : Multiset (Finset ℕ)) : (H.map net).join = (H.bind Finset.val).map (p.labelledPorts ports) :=
    (Multiset.map_bind ..).symm
  have erase (Y : Multiset ℕ) :
      (Y.map (p.labelledPorts ports)).map (rename Prod.fst) = (Y.map p.vert).map ports := by
    simp [rename_labelledPorts]
  refine ⟨H₀.val.map net, ?_, fun H => ⟨fun ⟨a, b, c⟩ => ?_, ?_⟩⟩
  · rw [Multiset.map_map, ← back, Multiset.card_map]
    change g * ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card ≤ #V + _
    generalize ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card = x at cut
    rw [hk, pow_succ] at cut
    obtain le | le := le_total x ls.length
    · nlinarith
    · obtain ⟨y, rfl⟩ := exists_add_of_le le
      linarith [Nat.mul_le_mul_right y (Nat.lt_two_pow_self (n := g)).le]
  · choose! X X1 X2 using fun q hq => mem_image.1 (a q hq)
    have e : (H.map X).map net = H := by
      rw [Multiset.map_map]; exact (Multiset.map_congr rfl X2).trans (Multiset.map_id' _)
    rw [← e, join] at b c
    rw [← (only (H.map X)).1 ⟨Multiset.forall_mem_map_iff.2 fun q hq => (mem_filter.1 (X1 q hq)).2.1, ?_, c⟩, e]
    rw [← hV, ← b, erase]; simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun y hy => (i1 _ ?_).2.symm
    obtain ⟨q, hq, hy⟩ := Multiset.mem_bind.1 (Multiset.bind_map .. ▸ hy)
    exact (mem_filter.1 (X1 q hq)).2.2.2 y hy
  · rintro rfl
    obtain ⟨a, b, c⟩ := (only _).2 rfl
    rw [join, erase, b]
    refine ⟨Multiset.forall_mem_map_iff.2 fun X hX => mem_image_of_mem _ (mem_filter.2 ?_), back, c⟩
    exact ⟨(hAll_mem X).2 ⟨(small X hX).1, (a X hX).2.1⟩, a X hX,
      (small X hX).2 fun v hv => disc.linked.ne _ (inG v hv),
      fun y hy => lt _ (b ▸ Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨X, hX, hy⟩))⟩

end GaussianFoundations.Seed.Division
