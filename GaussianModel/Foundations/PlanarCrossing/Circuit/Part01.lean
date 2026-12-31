import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical Filter

namespace GaussianFoundations.Seed.Circ

variable {Ω Ω' I α β : Type}

/-! ### Circuit contexts and semantic predicates -/

def Has (n : ℕ) (inp : Set (Ω → Bool)) (D : Set Ω) (s : ℕ) (A : Set (Ω → Prop)) : Prop :=
  ∃ l, Circuit n inp l ∧ l.length ≤ s ∧ ∀ P ∈ A, ∃ g ∈ l, ∀ ω ∈ D, (g ω = true ↔ P ω)

section Has

variable {n n' s s' : ℕ} {inp : Set (Ω → Bool)} {D : Set Ω} {A B : Set (Ω → Prop)} {P : Ω → Prop}

lemma Has.empty : Has n inp D 0 ∅ := ⟨[], .nil, le_rfl, by simp⟩

lemma Has.mono (h : Has n inp D s A) (hs : s ≤ s') (hA : ∀ P ∈ B, ∃ Q ∈ A, ∀ ω ∈ D, (Q ω ↔ P ω)) :
    Has n inp D s' B := by
  obtain ⟨l, hl, hl', h⟩ := h
  refine ⟨l, hl, hl'.trans hs, fun P hP => ?_⟩
  obtain ⟨Q, hQ, e⟩ := hA P hP
  obtain ⟨g, hg, e'⟩ := h Q hQ
  exact ⟨g, hg, fun ω hω => (e' ω hω).trans (e ω hω)⟩

lemma Has.subset (h : Has n inp D s A) (hs : s ≤ s') (hA : B ⊆ A) : Has n inp D s' B :=
  h.mono hs fun P hP => ⟨P, hA hP, by simp⟩

lemma Has.input (h : Has n inp D s A) {g} (hg : g ∈ inp) : Has n inp D (s + 1) (insert (g · = true) A) := by
  obtain ⟨l, hl, hl', h⟩ := h
  refine ⟨g :: l, .input hg hl, by simpa, ?_⟩
  rintro P (rfl | hP)
  · exact ⟨g, by simp, by simp⟩
  · exact (h P hP).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

lemma Has.gate (h : Has n inp D s A) (args : List (Ω → Prop)) (ha : ∀ Q ∈ args, Q ∈ A) (hn : args.length ≤ n)
    (hP : ∀ ω ∈ D, ∀ ω' ∈ D, (∀ Q ∈ args, (Q ω ↔ Q ω')) → P ω → P ω') : Has n inp D (s + 1) (insert P A) := by
  obtain ⟨l, hl, hl', hA⟩ := h
  let gateOf : {Q // Q ∈ args} → (Ω → Bool) := fun q => Classical.choose (hA q.1 (ha q.1 q.2))
  have hgate_mem : ∀ q, gateOf q ∈ l := fun q => (Classical.choose_spec (hA q.1 (ha q.1 q.2))).1
  have hgate_iff : ∀ R (hR : R ∈ args), ∀ ω ∈ D, (gateOf ⟨R, hR⟩ ω = true ↔ R ω) :=
    fun R hR => (Classical.choose_spec (hA R (ha R hR))).2
  let gs : List (Ω → Bool) := args.attach.map gateOf
  let f : Ω → Bool := fun ω => decide (∃ ω₀ ∈ D, (∀ g ∈ gs, g ω₀ = g ω) ∧ P ω₀)
  have hgs_sub : gs ⊆ l := by
    intro g hg
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
    exact hgate_mem q
  have hgs_len : gs.length ≤ n := by
    simpa [gs] using hn
  have hf_dep : ∀ ω ω', (∀ g ∈ gs, g ω = g ω') → f ω = f ω' := by
    intro ω ω' hω
    simp only [f, decide_eq_decide]
    constructor
    · rintro ⟨ω₀, hω₀, hagree, hP₀⟩
      exact ⟨ω₀, hω₀, fun g hg => (hagree g hg).trans (hω g hg), hP₀⟩
    · rintro ⟨ω₀, hω₀, hagree, hP₀⟩
      exact ⟨ω₀, hω₀, fun g hg => (hagree g hg).trans (hω g hg).symm, hP₀⟩
  refine ⟨f :: l, .gate gs hgs_sub hgs_len hf_dep hl, by simpa using hl', ?_⟩
  rintro Q (rfl | hQ)
  · refine ⟨f, List.mem_cons_self, fun ω hω => ?_⟩
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨ω₀, hω₀, hagree, hP₀⟩
      refine hP ω₀ hω₀ ω hω (fun R hR => ?_) hP₀
      have hg : gateOf ⟨R, hR⟩ ∈ gs := List.mem_map.mpr ⟨⟨R, hR⟩, List.mem_attach _ _, rfl⟩
      rw [← hgate_iff R hR ω₀ hω₀, ← hgate_iff R hR ω hω, hagree _ hg]
    · intro hPω
      exact ⟨ω, hω, fun _ _ => rfl, hPω⟩
  · obtain ⟨g, hg, hiff⟩ := hA Q hQ
    exact ⟨g, List.mem_cons_of_mem f hg, hiff⟩

lemma Has.subst {inp' : Set (Ω' → Bool)} {D' : Set Ω'} {B : Set (Ω' → Prop)} (h : Has n inp D s A)
    (h' : Has n' inp' D' s' B) (hn : n' ≤ n) (φ : Ω → Ω') (hφ : ∀ ω ∈ D, φ ω ∈ D')
    (hi : ∀ g ∈ inp', g ∘ φ ∈ inp ∨ (fun ω => g (φ ω) = true) ∈ A) :
    Has n inp D (s + s') (A ∪ (· ∘ φ) '' B) := by
  obtain ⟨l, hl, hllen, hlsem⟩ := h
  obtain ⟨l', hl', hl'len, hl'sem⟩ := h'
  have hbuild : ∃ L, Circuit n inp L ∧ L.length ≤ l.length + l'.length ∧ l ⊆ L ∧
      ∀ g' ∈ l', ∃ g ∈ L, ∀ ω ∈ D, g ω = g' (φ ω) := by
    clear hl'len hl'sem
    induction hl' with
    | nil =>
      exact ⟨l, hl, le_rfl, fun _ => id, by simp⟩
    | @input f' tl hf' _ ih =>
      obtain ⟨L, hL, hLlen, hlL, hLsem⟩ := ih
      rcases hi f' hf' with hfinp | hfA
      · refine ⟨f' ∘ φ :: L, .input hfinp hL, by simp only [List.length_cons]; omega,
          fun g hg => List.mem_cons_of_mem _ (hlL hg), ?_⟩
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨g' ∘ φ, List.mem_cons_self, fun _ _ => rfl⟩
        · obtain ⟨g, hgL, hg⟩ := hLsem g' hg'
          exact ⟨g, List.mem_cons_of_mem _ hgL, hg⟩
      · obtain ⟨g₀, hg₀l, hg₀⟩ := hlsem _ hfA
        refine ⟨L, hL, by simp only [List.length_cons]; omega, hlL, ?_⟩
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨g₀, hlL hg₀l, fun ω hω => Bool.eq_iff_iff.mpr (hg₀ ω hω)⟩
        · exact hLsem g' hg'
    | @gate f' tl args' hsub hlen hdep _ ih =>
      obtain ⟨L, hL, hLlen, hlL, hLsem⟩ := ih
      let pick : (Ω' → Bool) → (Ω → Bool) := fun g' =>
        if hex : ∃ g ∈ L, ∀ ω ∈ D, g ω = g' (φ ω) then Classical.choose hex else fun _ => false
      have hpick : ∀ g' ∈ args', pick g' ∈ L ∧ ∀ ω ∈ D, pick g' ω = g' (φ ω) := fun g' hg' => by
        have hex : ∃ g ∈ L, ∀ ω ∈ D, g ω = g' (φ ω) := hLsem g' (hsub hg')
        simpa only [pick, dif_pos hex] using Classical.choose_spec hex
      let args : List (Ω → Bool) := args'.map pick
      have hargs_sub : args ⊆ L := by
        intro g hg
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (hpick g' hg').1
      have hargs_len : args.length ≤ n := by
        simpa [args] using hlen.trans hn
      let F : List Bool → Bool := fun bs =>
        if hex : ∃ ω' : Ω', args'.map (· ω') = bs then f' (Classical.choose hex) else false
      let f : Ω → Bool := fun ω => F (args.map (· ω))
      have hf_dep : ∀ ω₁ ω₂, (∀ g ∈ args, g ω₁ = g ω₂) → f ω₁ = f ω₂ := by
        intro ω₁ ω₂ heq
        have hmap : args.map (· ω₁) = args.map (· ω₂) := List.map_congr_left heq
        simp only [f, hmap]
      have hf_sem : ∀ ω ∈ D, f ω = f' (φ ω) := by
        intro ω hω
        have hmap : args.map (· ω) = args'.map (· (φ ω)) := by
          simp only [args, List.map_map]
          exact List.map_congr_left fun g' hg' => (hpick g' hg').2 ω hω
        have hex : ∃ ω' : Ω', args'.map (· ω') = args'.map (· (φ ω)) := ⟨φ ω, rfl⟩
        have hchoose : args'.map (· (Classical.choose hex)) = args'.map (· (φ ω)) :=
          Classical.choose_spec hex
        have hag : ∀ g' ∈ args', g' (Classical.choose hex) = g' (φ ω) :=
          List.map_inj_left.mp hchoose
        simpa only [f, F, hmap, dif_pos hex] using hdep (Classical.choose hex) (φ ω) hag
      refine ⟨f :: L, .gate args hargs_sub hargs_len hf_dep hL,
        by simp only [List.length_cons]; omega,
        fun g hg => List.mem_cons_of_mem _ (hlL hg), ?_⟩
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact ⟨f, List.mem_cons_self, hf_sem⟩
      · obtain ⟨g, hgL, hg⟩ := hLsem g' hg'
        exact ⟨g, List.mem_cons_of_mem _ hgL, hg⟩
  obtain ⟨L, hL, hLlen, hlL, hLsem⟩ := hbuild
  refine ⟨L, hL, hLlen.trans (Nat.add_le_add hllen hl'len), ?_⟩
  rintro P (hPA | ⟨Q, hQB, rfl⟩)
  · obtain ⟨g, hgl, hg⟩ := hlsem P hPA
    exact ⟨g, hlL hgl, hg⟩
  · obtain ⟨g', hg'l', hg'⟩ := hl'sem Q hQB
    obtain ⟨g, hgL, hg⟩ := hLsem g' hg'l'
    exact ⟨g, hgL, fun ω hω => by rw [hg ω hω]; exact hg' (φ ω) (hφ ω hω)⟩

end Has

class Ctx (Ω : Type) where
  same : Ω → Ω → Prop
  fan : Ω → ℕ
  size : Ω → ℕ
  inp : Set (Ω → Bool)
  two_le_fan : ∀ ω, 2 ≤ fan ω
  two_le_size : ∀ ω, 2 ≤ size ω

open Ctx

instance [Ctx Ω] : Ctx (Ω × ℕ) where
  same x y := same x.1 y.1 ∧ y.2 = x.2
  fan x := fan x.1
  size x := max (size x.1) x.2
  inp := (· ∘ Prod.fst) '' inp
  two_le_fan x := two_le_fan x.1
  two_le_size x := le_max_of_le_left (two_le_size x.1)

variable [Ctx Ω] [Ctx Ω']

def dom (ω₀ : Ω) (L : ℕ) : Set Ω := {ω | same ω₀ ω ∧ size ω ≤ L}
def Joint (A : Set (Ω → Prop)) : Prop := ∃ K, ∀ (ω₀ : Ω) L, size ω₀ ≤ L → Has (fan ω₀) inp (dom ω₀ L) (L ^ K) A
def Test (P : Ω → Prop) : Prop := Joint {P}
def Tame (q : Ω → ℕ) : Prop := ∃ K, ∀ ω, q ω ≤ size ω ^ K
def bits (f : Ω → ℕ) : Set (Ω → Prop) := Set.range fun j ω => (f ω).testBit j = true
def Easy (f : Ω → ℕ) : Prop := Tame (fun ω => (f ω).size) ∧ Joint (bits f)
def Short (q : Ω → ℕ) : Prop := Tame q ∧ Easy q
def Fixed (f : Ω → α) : Prop := ∀ ω₀ ω, same ω₀ ω → f ω = f ω₀
def Proj (π : Ω → Ω') : Prop :=
  (∀ ω₀ ω, same ω₀ ω → same (π ω₀) (π ω)) ∧ (∀ ω, fan (π ω) ≤ fan ω) ∧
  (∀ ω, size (π ω) ≤ size ω) ∧ (∀ g ∈ inp, g ∘ π ∈ inp)
def IsPar (h n : I → ℕ) (P : Ω → I) : Prop :=
  Fixed P ∧ (∀ ω, h (P ω) ≤ size ω) ∧ (∀ ω, n (P ω) ≤ fan ω)

variable {π : Ω → Ω'} {P Q R : Ω → Prop} {a b c q r : Ω → ℕ} {u v : Ω → Bool} {f : Ω → ℕ → ℕ}

lemma pow_add_pow_le {L : ℕ} (hL : 2 ≤ L) (a b : ℕ) : L ^ a + L ^ b ≤ L ^ (a + b + 1) := by
  have h1 : L ^ a ≤ L ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : L ^ b ≤ L ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (L ^ (a + b)) hL]

lemma Proj.fst : Proj (Prod.fst : Ω × ℕ → Ω) :=
  ⟨fun _ _ e => e.1, fun _ => le_rfl, fun _ => le_max_left _ _, fun g hg => ⟨g, hg, rfl⟩⟩

lemma Proj.comp {Ω'' : Type} [Ctx Ω''] {σ : Ω' → Ω''} (hσ : Proj σ) (hπ : Proj π) : Proj (σ ∘ π) :=
  ⟨fun _ _ e => hσ.1 _ _ (hπ.1 _ _ e), fun ω => (hσ.2.1 _).trans (hπ.2.1 ω),
    fun ω => (hσ.2.2.1 _).trans (hπ.2.2.1 ω), fun g hg => hπ.2.2.2 _ (hσ.2.2.2 g hg)⟩

lemma Fixed.const (c : α) : Fixed fun _ : Ω => c := fun _ _ _ => rfl
lemma Fixed.app {f : Ω → α → β} {a : Ω → α} (hf : Fixed f) (ha : Fixed a) : Fixed fun ω => f ω (a ω) :=
  fun _ _ e => by dsimp only; rw [hf _ _ e, ha _ _ e]
lemma Fixed.comp (f : α → β) {a : Ω → α} (ha : Fixed a) : Fixed fun ω => f (a ω) := (Fixed.const f).app ha
lemma Fixed.snd : Fixed (Prod.snd : Ω × ℕ → ℕ) := fun _ _ e => e.2
lemma Fixed.weaken {f : Ω' → α} (hf : Fixed f) (h : Proj π) : Fixed fun ω => f (π ω) :=
  fun _ _ e => hf _ _ (h.1 _ _ e)

lemma Tame.of_le (h : Tame q) (hr : ∀ ω, r ω ≤ q ω) : Tame r := h.imp fun _ h ω => (hr ω).trans (h ω)
lemma Tame.const (c : ℕ) : Tame fun _ : Ω => c :=
  ⟨c, fun ω => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (two_le_size ω) _)⟩
lemma Tame.add : Tame q → Tame r → Tame fun ω => q ω + r ω :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun ω => (add_le_add (ha ω) (hb ω)).trans (pow_add_pow_le (two_le_size ω) _ _)⟩
lemma Tame.mul : Tame q → Tame r → Tame fun ω => q ω * r ω :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun ω => by rw [pow_add]; exact Nat.mul_le_mul (ha ω) (hb ω)⟩
lemma Tame.pow (h : Tame q) (k : ℕ) : Tame fun ω => q ω ^ k :=
  let ⟨K, hK⟩ := h; ⟨K * k, fun ω => (Nat.pow_le_pow_left (hK ω) k).trans (by rw [← pow_mul])⟩
lemma Tame.weaken {f : Ω' → ℕ} (hf : Tame f) (h : Proj π) : Tame fun ω => f (π ω) :=
  hf.imp fun _ hK ω => (hK _).trans (Nat.pow_le_pow_left (h.2.2.1 ω) _)

lemma Joint.subset {A B : Set (Ω → Prop)} (h : Joint A) (hB : B ⊆ A) : Joint B :=
  h.imp fun _ h ω₀ L hL => (h ω₀ L hL).subset le_rfl hB

lemma Joint.weaken {A : Set (Ω' → Prop)} (hA : Joint A) (h : Proj π) : Joint ((· ∘ π) '' A) :=
  hA.imp fun K hK ω₀ L hL => by
    simpa using (Has.empty (inp := inp) (D := dom ω₀ L)).subst (hK (π ω₀) L ((h.2.2.1 _).trans hL)) (h.2.1 ω₀) π
      (fun ω hω => ⟨h.1 _ _ hω.1, (h.2.2.1 _).trans hω.2⟩) fun g hg => .inl (h.2.2.2 g hg)

lemma Test.weaken {P : Ω' → Prop} (hP : Test P) (h : Proj π) : Test fun ω => P (π ω) := by
  have := Joint.weaken hP h; rwa [Set.image_singleton] at this

lemma Easy.weaken {f : Ω' → ℕ} (hf : Easy f) (h : Proj π) : Easy fun ω => f (π ω) :=
  ⟨hf.1.weaken h, by have := hf.2.weaken h; rwa [bits, ← Set.range_comp] at this⟩

lemma Short.weaken {f : Ω' → ℕ} (hf : Short f) (h : Proj π) : Short fun ω => f (π ω) :=
  ⟨hf.1.weaken h, hf.2.weaken h⟩

lemma Short.tame (h : Short q) : Tame q := h.1
lemma Short.easy (h : Short q) : Easy q := h.2

lemma Test.congr (h : Test P) (e : ∀ ω, P ω ↔ Q ω) : Test Q := funext (fun ω => propext (e ω)) ▸ h
lemma Easy.congr (h : Easy q) (e : ∀ ω, q ω = r ω) : Easy r := funext e ▸ h

lemma Test.fixed (h : Fixed P) : Test P :=
  ⟨0, fun ω₀ L _ => (Has.empty.gate (P := P) [] (by simp) (by simp) fun ω hω ω' hω' _ => by
    rw [h _ _ hω.1, h _ _ hω'.1]; exact id).subset (by simp) (by simp)⟩

lemma Test.const (c : Prop) : Test fun _ : Ω => c := .fixed (.const c)

lemma Test.binary (op : Prop → Prop → Prop) : Test P → Test Q → Test fun ω => op (P ω) (Q ω) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b + 2, fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  refine ((((ha ω₀ L hL).subst (hb ω₀ L hL) le_rfl id (fun _ => id) fun _ => .inl).gate
    (P := fun ω => op (P ω) (Q ω)) [P, Q] (by simp) (two_le_fan ω₀) fun ω _ ω' _ e => by
      rw [e P (by simp), e Q (by simp)]; exact id)).subset
    ((Nat.add_le_add_right (pow_add_pow_le h2 a b) 1).trans (pow_add_pow_le h2 _ 0)) (by simp)

lemma Joint.range {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Joint (insert (fun ω => ∃ j, P ω j) (Set.range fun j ω => P ω j)) := by
  obtain ⟨Kp, hKp⟩ := hP
  obtain ⟨Kq, hKq⟩ := hq
  refine ⟨Kq + (Kq + 1) * Kp + 2, fun ω₀ L hL => ?_⟩
  have h2 : 2 ≤ L := (two_le_size ω₀).trans hL
  have h1 : 1 ≤ L := by omega
  let M : ℕ := L ^ Kq
  let L' : ℕ := L ^ (Kq + 1)
  have hLL' : L ≤ L' := by
    simpa only [pow_one] using Nat.pow_le_pow_right h1 (Nat.le_add_left 1 Kq)
  have hML' : M ≤ L' := Nat.pow_le_pow_right h1 (Nat.le_succ Kq)
  let A : ℕ → Set (Ω → Prop) := fun m =>
    insert (fun _ => False) (insert (fun ω => ∃ j < m, P ω j) ((fun j ω => P ω j) '' {j | j < m}))
  have hbuild : ∀ m ≤ M, Has (fan ω₀) inp (dom ω₀ L) (1 + m * (L' ^ Kp + 1)) (A m) := by
    intro m hm
    induction m with
    | zero =>
      have hfalse := (Has.empty (n := fan ω₀) (inp := inp) (D := dom ω₀ L)).gate
        (P := fun _ => False) [] (by simp) (by simp) (by simp)
      refine hfalse.mono (by simp) ?_
      rintro R (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact ⟨fun _ => False, Set.mem_insert _ _, fun _ _ => Iff.rfl⟩
      · exact ⟨fun _ => False, Set.mem_insert _ _, fun _ _ => by simp⟩
      · exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      have hmM : m < M := hm
      have hmL' : m ≤ L' := hmM.le.trans hML'
      have hx₀ : size (ω₀, m) ≤ L' := max_le (hL.trans hLL') hmL'
      have hstep1 := (ih hmM.le).subst (hKp (ω₀, m) L' hx₀) le_rfl (fun ω => (ω, m))
        (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (hω.2.trans hLL') hmL'⟩)
        (by rintro _ ⟨g, hg, rfl⟩; exact .inl hg)
      have hstep2 := hstep1.gate (P := fun ω => ∃ j < m + 1, P ω j)
        [fun ω => ∃ j < m, P ω j, fun ω => P ω m]
        (by
          intro Q hQ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with rfl | rfl
          · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact Or.inr ⟨fun x => P x.1 x.2, rfl, rfl⟩)
        (two_le_fan ω₀)
        (by
          intro ω _ ω' _ he ⟨j, hj, hPj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · obtain ⟨k, hk, hPk⟩ := (he (fun ω => ∃ j < m, P ω j) (by simp)).mp ⟨j, hj, hPj⟩
            exact ⟨k, Nat.lt_succ_of_lt hk, hPk⟩
          · exact ⟨j, Nat.lt_succ_self j, (he (fun ω => P ω j) (by simp)).mp hPj⟩)
      refine hstep2.subset (Nat.le_of_eq (by ring)) ?_
      rintro R (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inl (Set.mem_insert _ _))
      · exact Set.mem_insert _ _
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact Set.mem_insert_of_mem _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)))
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨fun x => P x.1 x.2, rfl, rfl⟩)
  have hbound : 1 + M * (L' ^ Kp + 1) ≤ L ^ (Kq + (Kq + 1) * Kp + 2) := by
    have hL'pow : L' ^ Kp = L ^ ((Kq + 1) * Kp) := by
      simp only [L', ← pow_mul]
    have hpow1 : 1 ≤ L ^ (Kq + (Kq + 1) * Kp) := Nat.one_le_pow _ _ (by omega)
    have hpow2 : L ^ Kq ≤ L ^ (Kq + (Kq + 1) * Kp) :=
      Nat.pow_le_pow_right h1 (Nat.le_add_right _ _)
    have hsq : 4 ≤ L ^ 2 := by nlinarith
    calc
      1 + M * (L' ^ Kp + 1)
          = 1 + L ^ Kq * L ^ ((Kq + 1) * Kp) + L ^ Kq := by rw [hL'pow]; ring
      _ = 1 + L ^ (Kq + (Kq + 1) * Kp) + L ^ Kq := by rw [pow_add]
      _ ≤ 3 * L ^ (Kq + (Kq + 1) * Kp) := by omega
      _ ≤ 4 * L ^ (Kq + (Kq + 1) * Kp) := by omega
      _ ≤ L ^ 2 * L ^ (Kq + (Kq + 1) * Kp) := Nat.mul_le_mul_right _ hsq
      _ = L ^ (Kq + (Kq + 1) * Kp + 2) := by rw [← pow_add, add_comm 2]
  have hltM : ∀ ω ∈ dom ω₀ L, ∀ j, P ω j → j < M := fun ω hω j hPj =>
    (h ω j hPj).trans_le ((hKq ω).trans (Nat.pow_le_pow_left hω.2 Kq))
  refine (hbuild M le_rfl).mono hbound ?_
  rintro R (rfl | ⟨j, rfl⟩)
  · refine ⟨fun ω => ∃ j < M, P ω j, Set.mem_insert_of_mem _ (Set.mem_insert _ _), fun ω hω => ?_⟩
    exact ⟨fun ⟨j, _, hPj⟩ => ⟨j, hPj⟩, fun ⟨j, hPj⟩ => ⟨j, hltM ω hω j hPj, hPj⟩⟩
  · by_cases hj : j < M
    · exact ⟨fun ω => P ω j,
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩), fun _ _ => Iff.rfl⟩
    · refine ⟨fun _ => False, Set.mem_insert _ _, fun ω hω => ?_⟩
      exact ⟨False.elim, fun hPj => hj (hltM ω hω j hPj)⟩

/-! ### Boolean logic and bitwise arithmetic -/

lemma Test.not (h : Test P) : Test fun ω => ¬ P ω := h.binary (fun p _ => ¬ p) h

lemma Test.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (hQ : Test Q) (hR : Test R) :
    Test fun ω => @ite _ (P ω) (d ω) (Q ω) (R ω) :=
  ((h.binary And hQ).binary Or (h.not.binary And hR)).congr fun ω => by split <;> simp [*]

lemma Test.decide {d : ∀ ω, Decidable (P ω)} (h : Test P) : Test fun ω => @decide (P ω) (d ω) = true :=
  h.congr (by simp)

lemma Test.test_bool_not (h : Test fun ω => u ω = true) : Test fun ω => (!u ω) = true := h.not.congr (by simp)

lemma Test.bool_eq (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => u ω = v ω :=
  (h.binary Iff h').congr (by simp)

lemma Test.exists_of_tame {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Test fun ω => ∃ j, P ω j := (Joint.range hP hq h).subset (by simp)

lemma Easy.bit (ha : Easy a) : Test fun x : Ω × ℕ => (a x.1).testBit x.2 = true :=
  (ha.2.weaken .fst).imp fun _ h x₀ L hL => (h x₀ L hL).mono le_rfl (by
    rintro _ rfl; exact ⟨_, ⟨_, ⟨x₀.2, rfl⟩, rfl⟩, fun x hx => by simp only [Function.comp_def, hx.1.2]⟩)

lemma Easy.of_bits {T : Ω × ℕ → Prop} (hT : Test T) (hq : Tame q) (e : ∀ ω j, (a ω).testBit j = true ↔ T (ω, j))
    (h : ∀ ω j, T (ω, j) → j < q ω) : Easy a := by
  simp only [← e] at h
  refine ⟨hq.of_le fun ω => Nat.size_le.2 (Nat.lt_pow_two_of_testBit _ fun j hj =>
      Bool.eq_false_iff.2 fun e => (h ω j e).not_ge hj),
    (Joint.range (hT.congr fun x => (e x.1 x.2).symm) hq h).subset (Set.subset_insert _ _)⟩

lemma Easy.fixed (ha : Fixed a) (h : Tame fun ω => (a ω).size) : Easy a :=
  .of_bits (T := fun x => (a x.1).testBit x.2 = true)
    (.fixed ((((ha.weaken .fst).comp Nat.testBit).app Fixed.snd).comp (· = true))) h (by simp)
    fun _ _ h => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)

lemma Short.fixed (ha : Fixed a) (h : Tame a) : Short a :=
  ⟨h, .fixed ha (h.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self)⟩

lemma Short.const (c : ℕ) : Short fun _ : Ω => c := .fixed (.const c) (.const c)
lemma Easy.const (c : ℕ) : Easy fun _ : Ω => c := (Short.const c).2
lemma Short.idx : Short (Prod.snd : Ω × ℕ → ℕ) :=
  .fixed Fixed.snd ⟨1, fun x => by rw [pow_one]; exact le_max_right _ _⟩
lemma Short.of_le (ha : Easy a) (hq : Short q) (h : ∀ ω, a ω ≤ q ω) : Short a := ⟨hq.1.of_le h, ha⟩

lemma Test.eq (ha : Easy a) (hb : Easy b) : Test fun ω => a ω = b ω :=
  (Test.exists_of_tame (P := fun ω j => ¬ (a ω).testBit j = (b ω).testBit j) (ha.bit.bool_eq hb.bit).not
    (ha.1.add hb.1) fun ω j hj => by
      have h1 := fun h : (a ω).testBit j = true => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
      have h2 := fun h : (b ω).testBit j = true => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
      grind).not.congr fun ω => by simp only [not_exists, not_not]; exact ⟨Nat.eq_of_testBit_eq, by simp +contextual⟩

lemma Test.testBit (ha : Easy a) (hb : Easy b) : Test fun ω => (a ω).testBit (b ω) = true :=
  (Test.exists_of_tame (P := fun ω j => j = b ω ∧ (a ω).testBit j)
    ((Test.eq Short.idx.2 (hb.weaken .fst)).binary And ha.bit) ha.1
    fun _ _ h => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h.2)).congr (by simp)

lemma Test.lt (ha : Easy a) (hb : Easy b) : Test fun ω => a ω < b ω := by
  have lt_of_msb : ∀ {m n j : ℕ}, m.testBit j = false → n.testBit j = true →
      (∀ k, j < k → m.testBit k = n.testBit k) → m < n := by
    intro m n j hm hn hhi
    have hdiv : m / 2 ^ (j + 1) = n / 2 ^ (j + 1) :=
      Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        exact hhi _ (by omega)
    have hm_mod : m % 2 ^ (j + 1) < 2 ^ j := by
      rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, hm]
      simpa using Nat.mod_lt m (Nat.two_pow_pos j)
    have hn_mod : 2 ^ j ≤ n % 2 ^ (j + 1) := by
      rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, hn]
      simp
    have hm_eq := Nat.div_add_mod m (2 ^ (j + 1))
    have hn_eq := Nat.div_add_mod n (2 ^ (j + 1))
    rw [hdiv] at hm_eq
    omega
  have lt_iff : ∀ m n : ℕ,
      (∃ j, ¬ m.testBit j = true ∧ n.testBit j = true ∧
        ¬ ∃ k, j < k ∧ ¬ m.testBit k = n.testBit k) ↔ m < n := by
    intro m n
    constructor
    · rintro ⟨j, hm, hn, hhi⟩
      exact lt_of_msb (Bool.eq_false_iff.mpr hm) hn fun k hk =>
        Classical.byContradiction fun hne => hhi ⟨k, hk, hne⟩
    · intro hmn
      have exists_msb : ∀ N, (∀ k, N ≤ k → m.testBit k = n.testBit k) →
          ∃ j, m.testBit j ≠ n.testBit j ∧ ∀ k, j < k → m.testBit k = n.testBit k := by
        intro N
        induction N with
        | zero =>
          intro h0
          exact absurd (Nat.eq_of_testBit_eq fun k => h0 k (Nat.zero_le k)) hmn.ne
        | succ N ih =>
          intro hN
          by_cases h : m.testBit N = n.testBit N
          · exact ih fun k hk => if hk' : k = N then hk' ▸ h else hN k (by omega)
          · exact ⟨N, h, fun k hk => hN k hk⟩
      obtain ⟨j, hjne, hhi⟩ := exists_msb (m.size + n.size) fun k hk => by
        have hm0 : m.testBit k = false :=
          Bool.eq_false_iff.mpr fun h => by
            have hlt := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
            omega
        have hn0 : n.testBit k = false :=
          Bool.eq_false_iff.mpr fun h => by
            have hlt := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
            omega
        rw [hm0, hn0]
      cases hm : m.testBit j <;> cases hn : n.testBit j
      · exact absurd (hm.trans hn.symm) hjne
      · refine ⟨j, by simp [hm], hn, ?_⟩
        rintro ⟨k, hk, hne⟩
        exact hne (hhi k hk)
      · exact absurd (lt_of_msb hn hm fun k hk => (hhi k hk).symm) (Nat.lt_asymm hmn)
      · exact absurd (hm.trans hn.symm) hjne
  have hgt : Test fun y : (Ω × ℕ) × ℕ => y.1.2 < y.2 :=
    Test.fixed fun _ _ e => by rw [e.1.2, e.2]
  have hdiff : Test fun y : (Ω × ℕ) × ℕ => ¬ (a y.1.1).testBit y.2 = (b y.1.1).testBit y.2 :=
    ((ha.weaken .fst).bit.bool_eq (hb.weaken .fst).bit).not
  have hhigh : Test fun x : Ω × ℕ => ¬ ∃ k, x.2 < k ∧ ¬ (a x.1).testBit k = (b x.1).testBit k :=
    (Test.exists_of_tame (P := fun x k => x.2 < k ∧ ¬ (a x.1).testBit k = (b x.1).testBit k)
      (hgt.binary And hdiff) ((ha.1.add hb.1).weaken .fst) fun x k hk => by
        have h1 := fun h : (a x.1).testBit k = true => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
        have h2 := fun h : (b x.1).testBit k = true => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
        grind).not
  have hbody : Test fun x : Ω × ℕ =>
      ¬ (a x.1).testBit x.2 = true ∧ (b x.1).testBit x.2 = true ∧
      ¬ ∃ k, x.2 < k ∧ ¬ (a x.1).testBit k = (b x.1).testBit k :=
    ha.bit.not.binary And (hb.bit.binary And hhigh)
  exact (Test.exists_of_tame
      (P := fun ω j => ¬ (a ω).testBit j = true ∧ (b ω).testBit j = true ∧
        ¬ ∃ k, j < k ∧ ¬ (a ω).testBit k = (b ω).testBit k)
      hbody hb.1 fun _ _ h => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h.2.1)).congr
    fun ω => lt_iff (a ω) (b ω)

lemma Test.le (ha : Easy a) (hb : Easy b) : Test fun ω => a ω ≤ b ω := (Test.lt hb ha).not.congr (by simp)

lemma Test.exists_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j < q ω ∧ P ω j :=
  .exists_of_tame ((Test.lt Short.idx.2 (hq.2.weaken .fst)).binary And hP) hq.1 fun _ _ h => h.1

lemma Test.exists_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j ≤ q ω ∧ P ω j :=
  .exists_of_tame ((Test.le Short.idx.2 (hq.2.weaken .fst)).binary And hP) (hq.1.add (.const 1)) fun _ _ h => by omega

lemma Test.forall_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j < q ω → P ω j := (Test.exists_lt (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Test.forall_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j ≤ q ω → P ω j := (Test.exists_le (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Easy.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  .of_bits (((h.weaken .fst).binary And ha.bit).binary Or ((h.weaken .fst).not.binary And hb.bit))
    (ha.1.add hb.1) (fun ω j => by split <;> simp [*]) fun ω j hj => by
      have h1 := fun h : (a ω).testBit j = true => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
      have h2 := fun h : (b ω).testBit j = true => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)
      grind

lemma Short.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Short a) (hb : Short b) :
    Short fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  ⟨(ha.1.add hb.1).of_le fun ω => by split <;> simp, .ite h ha.2 hb.2⟩

lemma Short.toNat (h : Test fun ω => u ω = true) : Short fun ω => (u ω).toNat :=
  .of_le ((Easy.ite (d := inferInstance) h (.const 1) (.const 0)).congr fun ω => by split <;> simp [*])
    (.const 1) fun ω => by cases u ω <;> simp

lemma Easy.min (ha : Easy a) (hb : Easy b) : Easy fun ω => min (a ω) (b ω) := .ite (.le ha hb) ha hb
lemma Easy.max (ha : Easy a) (hb : Easy b) : Easy fun ω => max (a ω) (b ω) := .ite (.le ha hb) hb ha

lemma Easy.mod_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % 2 ^ b ω :=
  .of_bits ((Test.lt Short.idx.2 (hb.weaken .fst)).binary And ha.bit) ha.1 (by simp)
    fun _ _ h => Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h.2)

lemma Easy.compl (ha : Easy a) (hq : Short q) : Easy fun ω => 2 ^ q ω - (a ω % 2 ^ q ω + 1) :=
  .of_bits ((Test.lt Short.idx.2 (hq.2.weaken .fst)).binary And ha.bit.not) hq.1
    (fun ω j => by rw [Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]; grind)
    fun _ _ h => h.1

lemma Easy.add (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω + b ω := by
  let carry : Ω × ℕ → Prop := fun x => 2 ^ x.2 - (a x.1 % 2 ^ x.2 + 1) < b x.1 % 2 ^ x.2
  let xorP : Prop → Prop → Prop := fun p q => p ↔ ¬ q
  have hcarry : Test carry :=
    Test.lt ((ha.weaken .fst).compl .idx) ((hb.weaken .fst).mod_two_pow Short.idx.2)
  have hT : Test fun x : Ω × ℕ =>
      xorP (xorP ((a x.1).testBit x.2 = true) ((b x.1).testBit x.2 = true)) (carry x) :=
    (ha.bit.binary xorP hb.bit).binary xorP hcarry
  have hbit : ∀ ω j, (a ω + b ω).testBit j = true ↔
      xorP (xorP ((a ω).testBit j = true) ((b ω).testBit j = true)) (carry (ω, j)) := by
    intro ω j
    have hp : 0 < 2 ^ j := Nat.two_pow_pos j
    have hra : a ω % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
    have hrb : b ω % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
    have hsum : a ω + b ω = 2 ^ j * (a ω / 2 ^ j + b ω / 2 ^ j) + (a ω % 2 ^ j + b ω % 2 ^ j) := by
      rw [mul_add]
      have ha' := Nat.div_add_mod (a ω) (2 ^ j)
      have hb' := Nat.div_add_mod (b ω) (2 ^ j)
      omega
    have hdiv : (a ω + b ω) / 2 ^ j =
        a ω / 2 ^ j + b ω / 2 ^ j + (a ω % 2 ^ j + b ω % 2 ^ j) / 2 ^ j := by
      rw [hsum, Nat.mul_add_div hp]
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hdiv, carry, xorP]
    by_cases hc : 2 ^ j ≤ a ω % 2 ^ j + b ω % 2 ^ j
    · have hcdiv : (a ω % 2 ^ j + b ω % 2 ^ j) / 2 ^ j = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hcdiv]
      omega
    · have hcdiv : (a ω % 2 ^ j + b ω % 2 ^ j) / 2 ^ j = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hcdiv]
      omega
  refine Easy.of_bits hT ((ha.1.add hb.1).add (.const 1)) hbit ?_
  intro ω j hTj
  have hge : 2 ^ j ≤ a ω + b ω := Nat.ge_two_pow_of_testBit ((hbit ω j).2 hTj)
  have ha_lt : a ω < 2 ^ (a ω).size := Nat.lt_size_self (a ω)
  have hb_lt : b ω < 2 ^ (b ω).size := Nat.lt_size_self (b ω)
  have ha_le : 2 ^ (a ω).size ≤ 2 ^ ((a ω).size + (b ω).size) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hb_le : 2 ^ (b ω).size ≤ 2 ^ ((a ω).size + (b ω).size) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  have hlt : 2 ^ j < 2 ^ ((a ω).size + (b ω).size + 1) := by
    rw [pow_succ]
    omega
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt

lemma Easy.div_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / 2 ^ b ω :=
  .of_bits (.testBit (ha.weaken .fst) (Short.idx.2.add (hb.weaken .fst))) ha.1 (by simp [Nat.testBit_div_two_pow])
    fun _ _ h => (Nat.le_add_right _ _).trans_lt (Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h))

lemma Short.size (ha : Easy a) : Short fun ω => (a ω).size := by
  have hsize : ∀ n m : ℕ, n / 2 ^ m = 1 ↔ n.size = m + 1 := by
    intro n m
    have hpos : 0 < 2 ^ m := by positivity
    constructor
    · intro hdiv
      have hle : 2 ^ m ≤ n := by
        have := (Nat.le_div_iff_mul_le hpos).mp (le_of_eq hdiv.symm)
        simpa using this
      have hlt : n < 2 ^ (m + 1) := by
        have := (Nat.div_lt_iff_lt_mul hpos).mp (show n / 2 ^ m < 2 by omega)
        simpa [Nat.pow_succ, mul_comm] using this
      have h1 : m < n.size := Nat.lt_size.2 hle
      have h2 : n.size ≤ m + 1 := Nat.size_le.2 hlt
      omega
    · intro hsz
      have hle : 2 ^ m ≤ n := Nat.lt_size.1 (by omega)
      have hlt : n < 2 ^ (m + 1) := hsz ▸ Nat.lt_size_self n
      have h1 : 1 ≤ n / 2 ^ m := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)
      have h2 : n / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.pow_succ, mul_comm] using hlt)
      omega
  have hdiv_test : Test fun y : (Ω × ℕ) × ℕ => a y.1.1 / 2 ^ y.2 = 1 :=
    Test.eq ((ha.weaken (Proj.fst.comp Proj.fst)).div_two_pow Short.idx.2) (.const 1)
  have hbit_test : Test fun y : (Ω × ℕ) × ℕ => (y.2 + 1).testBit y.1.2 = true :=
    Test.fixed fun _ _ e => by rw [e.1.2, e.2]
  have hT : Test fun x : Ω × ℕ => ∃ m, a x.1 / 2 ^ m = 1 ∧ (m + 1).testBit x.2 = true :=
    Test.exists_of_tame (hdiv_test.binary And hbit_test) (ha.1.weaken .fst) fun x m hm => by
      have hsz := (hsize (a x.1) m).mp hm.1
      omega
  refine ⟨ha.1, Easy.of_bits hT ha.1 (fun ω j => ?_) (fun ω j h => ?_)⟩
  · constructor
    · intro hbit
      have hne : (a ω).size ≠ 0 := by
        intro h0
        simp [h0] at hbit
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact ⟨m, (hsize (a ω) m).mpr hm, by simpa [hm] using hbit⟩
    · rintro ⟨m, hdiv, hbit⟩
      rwa [(hsize (a ω) m).mp hdiv]
  · rcases h with ⟨m, hdiv, hbit⟩
    have hsz : (a ω).size = m + 1 := (hsize (a ω) m).mp hdiv
    have hle : 2 ^ j ≤ m + 1 := Nat.ge_two_pow_of_testBit hbit
    have hlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega

lemma Easy.sub (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω - b ω :=
  (Easy.ite (d := inferInstance) (.le hb ha) (((ha.compl (.size ha)).add hb).compl (.size ha)) (.const 0)).congr
    fun ω => by
      have := Nat.lt_size_self (a ω)
      split
      · rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt] <;> omega
      · omega

lemma Easy.mul_two_pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω * 2 ^ q ω :=
  .of_bits ((Test.le (hq.2.weaken .fst) Short.idx.2).binary And
      (.testBit (ha.weaken .fst) (Short.idx.2.sub (hq.2.weaken .fst))))
    (ha.1.add hq.1) (by simp [Nat.testBit_mul_two_pow])
    fun _ _ h => by have := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h.2); simp only at this; omega

/-! ### Bounded loops, sums, and arithmetic -/

lemma Easy.loop {B : Ω → ℕ} (s : Ω → ℕ → ℕ) {step : Ω → ℕ → ℕ → ℕ} (hq : Short q)
    (h0 : Easy fun ω => s ω 0)
    (hstep : ∀ {Ω' : Type} [Ctx Ω'] {π : Ω' → Ω × ℕ} {v : Ω' → ℕ},
      Proj π → Easy v → Easy fun x => step (π x).1 (π x).2 (v x))
    (hs : ∀ ω, ∀ j < q ω, s ω (j + 1) = step ω j (s ω j))
    (hB : Tame B) (hle : ∀ ω, ∀ j ≤ q ω, s ω j < 2 ^ B ω) :
    Easy fun ω => s ω (q ω) := by
  refine ⟨hB.of_le fun ω => Nat.size_le.2 (hle ω (q ω) le_rfl), ?_⟩
  have hlt0 : Test fun x : Ω × ℕ => x.2 < q x.1 := by
    have hlt_fix : Test fun y : (Ω × ℕ) × ℕ => y.1.2 < y.2 :=
      Test.fixed (((Fixed.const (· < ·)).app (Fixed.snd.weaken Proj.fst)).app Fixed.snd)
    have heq_q : Test fun y : (Ω × ℕ) × ℕ => y.2 = q y.1.1 :=
      Test.eq Short.idx.2 (hq.2.weaken (Proj.fst.comp Proj.fst))
    exact (Test.exists_of_tame (P := fun (x : Ω × ℕ) k => x.2 < k ∧ k = q x.1)
      (hlt_fix.binary And heq_q) ((hq.1.weaken Proj.fst).add (.const 1))
      (fun _ _ h => by omega)).congr fun x => by simp
  letI : Ctx (ℕ × (Ω × ℕ)) :=
    { same := fun x y => same x.2 y.2
      fan := fun x => fan x.2
      size := fun x => Max.max (size x.2) x.1.size
      inp := (· ∘ Prod.snd) '' (inp : Set (Ω × ℕ → Bool)) ∪
        Set.range fun k (x : ℕ × (Ω × ℕ)) => x.1.testBit k
      two_le_fan := fun x => two_le_fan x.2
      two_le_size := fun x => le_max_of_le_left (two_le_size x.2) }
  have hπ : Proj (Prod.snd : ℕ × (Ω × ℕ) → Ω × ℕ) :=
    ⟨fun _ _ h => h, fun _ => le_rfl, fun _ => le_max_left _ _, fun g hg => Or.inl ⟨g, hg, rfl⟩⟩
  have hv : Easy (Prod.fst : ℕ × (Ω × ℕ) → ℕ) := by
    refine ⟨⟨1, fun x => by rw [pow_one]; exact le_max_right _ _⟩, ⟨2, fun x₀ L hL => ?_⟩⟩
    have h2 : 2 ≤ L := (two_le_size x₀).trans hL
    have hbuild : ∀ m, Has (fan x₀) inp (dom x₀ L) (1 + m)
        (insert (fun _ => False) ((fun k (x : ℕ × (Ω × ℕ)) => x.1.testBit k = true) '' {k | k < m})) := by
      intro m
      induction m with
      | zero =>
        refine (Has.empty.gate (P := fun _ => False) [] (by simp) (by simp) (by simp)).subset
          (by simp) ?_
        rintro R (rfl | ⟨k, hk, rfl⟩)
        · exact Set.mem_insert _ _
        · exact absurd hk (Nat.not_lt_zero k)
      | succ m ih =>
        refine (ih.input (g := fun x : ℕ × (Ω × ℕ) => x.1.testBit m)
          (Or.inr ⟨m, rfl⟩)).subset (Nat.le_of_eq (by ring)) ?_
        rintro R (rfl | ⟨k, hk, rfl⟩)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩)
          · exact Set.mem_insert _ _
    refine (hbuild L).mono (by nlinarith) ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < L
    · exact ⟨fun x => x.1.testBit k = true, Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩, fun _ _ => Iff.rfl⟩
    · refine ⟨fun _ => False, Set.mem_insert _ _, fun x hx => ⟨False.elim, fun hbit => ?_⟩⟩
      have hlt : k < x.1.size := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit hbit)
      have hle' : x.1.size ≤ L := (le_max_right (size x.2) x.1.size).trans hx.2
      omega
  let step' : ℕ × (Ω × ℕ) → ℕ := fun x => if x.2.2 < q x.2.1 then step x.2.1 x.2.2 x.1 else x.1
  have hstep' : Easy step' := Easy.ite (hlt0.weaken hπ) (hstep hπ hv) hv
  obtain ⟨K0, hK0⟩ := h0.2
  obtain ⟨Kq, hKq⟩ := hq.1
  obtain ⟨KB, hKB⟩ := hB
  obtain ⟨Ks, hKs⟩ := hstep'.2
  let E : ℕ := Kq + KB + 1
  refine ⟨K0 + (Kq + E * Ks) + 1, fun ω₀ L hL => ?_⟩
  have h2 : 2 ≤ L := (two_le_size ω₀).trans hL
  have h1 : 1 ≤ L := by omega
  let M : ℕ := L ^ Kq
  let W : ℕ := L ^ KB
  let L' : ℕ := L ^ E
  have hLL' : L ≤ L' := by
    simpa only [pow_one] using Nat.pow_le_pow_right h1 (show 1 ≤ E by omega)
  have hML' : M ≤ L' := Nat.pow_le_pow_right h1 (show Kq ≤ E by omega)
  have hWL' : W ≤ L' := Nat.pow_le_pow_right h1 (show KB ≤ E by omega)
  let t : Ω → ℕ → ℕ := fun ω m => Nat.rec (s ω 0) (fun j acc => if j < q ω then step ω j acc else acc) m
  have ht_eq : ∀ ω m, t ω m = s ω (Min.min m (q ω)) := by
    intro ω m
    induction m with
    | zero => simp [t]
    | succ m ih =>
      change (if m < q ω then step ω m (t ω m) else t ω m) = s ω (Min.min (m + 1) (q ω))
      split_ifs with hm
      · rw [ih, Nat.min_eq_left hm.le, Nat.min_eq_left hm, hs ω m hm]
      · rw [ih, Nat.min_eq_right (Nat.le_of_not_lt hm),
          Nat.min_eq_right ((Nat.le_of_not_lt hm).trans (Nat.le_succ m))]
  have ht_size : ∀ ω ∈ dom ω₀ L, ∀ m, (t ω m).size ≤ W := fun ω hω m => by
    have hlt : t ω m < 2 ^ B ω := by
      rw [ht_eq ω m]
      exact hle ω (Min.min m (q ω)) (Nat.min_le_right m (q ω))
    exact (Nat.size_le.2 hlt).trans ((hKB ω).trans (Nat.pow_le_pow_left hω.2 KB))
  have hbuild : ∀ m ≤ M, Has (fan ω₀) inp (dom ω₀ L) (L ^ K0 + m * L' ^ Ks) (bits fun ω => t ω m) := by
    intro m hm
    induction m with
    | zero => simpa [t] using hK0 ω₀ L hL
    | succ m ih =>
      have hmM : m ≤ M := Nat.le_of_succ_le hm
      have hmL' : m ≤ L' := hmM.trans hML'
      have hx₀ : size ((0, (ω₀, m)) : ℕ × (Ω × ℕ)) ≤ L' :=
        max_le (max_le (hL.trans hLL') hmL') (by simp)
      have hsub := (ih hmM).subst (hKs (0, (ω₀, m)) L' hx₀) le_rfl (fun ω => (t ω m, (ω, m)))
        (fun ω hω => ⟨⟨hω.1, rfl⟩,
          max_le (max_le (hω.2.trans hLL') hmL') ((ht_size ω hω m).trans hWL')⟩)
        (by
          rintro g (⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact Or.inl hg₀
          · exact Or.inr ⟨k, rfl⟩)
      refine hsub.subset (Nat.le_of_eq (by ring)) ?_
      rintro _ ⟨k, rfl⟩
      exact Or.inr ⟨fun x => (step' x).testBit k = true, ⟨k, rfl⟩, rfl⟩
  have hbound : L ^ K0 + M * L' ^ Ks ≤ L ^ (K0 + (Kq + E * Ks) + 1) := by
    calc
      L ^ K0 + M * L' ^ Ks = L ^ K0 + L ^ Kq * L ^ (E * Ks) := by simp only [M, L', ← pow_mul]
      _ = L ^ K0 + L ^ (Kq + E * Ks) := by rw [pow_add]
      _ ≤ L ^ (K0 + (Kq + E * Ks) + 1) := pow_add_pow_le h2 K0 (Kq + E * Ks)
  refine (hbuild M le_rfl).mono hbound ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨fun ω => (t ω M).testBit k = true, ⟨k, rfl⟩, fun ω hω => ?_⟩
  have hqM : q ω ≤ M := (hKq ω).trans (Nat.pow_le_pow_left hω.2 Kq)
  dsimp only
  rw [ht_eq ω M, Nat.min_eq_right hqM]

lemma Easy.sum_range (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) :
    Easy fun ω => ∑ j ∈ Finset.range (q ω), f ω j := by
  obtain ⟨Kq, hKq⟩ := hq.1
  obtain ⟨Kf, hKf⟩ := hf.1
  refine .loop (fun ω m => ∑ j ∈ Finset.range m, f ω j) (step := fun ω j s => s + f ω j) hq
    ((Easy.const 0).congr fun _ => (Finset.sum_range_zero _).symm)
    (fun hπ hv => hv.add (hf.weaken hπ))
    (fun ω j _ => Finset.sum_range_succ (f ω) j)
    (hq.1.add ⟨(Kq + 1) * Kf, fun _ => le_rfl⟩)
    fun ω m hm => ?_
  have h1 : 1 ≤ size ω := le_trans (by decide) (two_le_size ω)
  have hterm : ∀ j ∈ Finset.range m, f ω j ≤ 2 ^ size ω ^ ((Kq + 1) * Kf) := by
    intro j hj
    have hj_le : j ≤ size ω ^ Kq := ((Finset.mem_range.mp hj).le.trans hm).trans (hKq ω)
    have hmax : size (ω, j) ≤ size ω ^ (Kq + 1) :=
      max_le
        (by simpa only [pow_one] using Nat.pow_le_pow_right h1 (Nat.le_add_left 1 Kq))
        (hj_le.trans (Nat.pow_le_pow_right h1 (Nat.le_succ Kq)))
    have hsize : (f ω j).size ≤ size ω ^ ((Kq + 1) * Kf) := by
      calc
        (f ω j).size ≤ size (ω, j) ^ Kf := hKf (ω, j)
        _ ≤ (size ω ^ (Kq + 1)) ^ Kf := Nat.pow_le_pow_left hmax Kf
        _ = size ω ^ ((Kq + 1) * Kf) := by rw [← pow_mul]
    exact (Nat.lt_size_self (f ω j)).le.trans (Nat.pow_le_pow_right (by decide) hsize)
  have hsum : ∑ j ∈ Finset.range m, f ω j ≤ m * 2 ^ size ω ^ ((Kq + 1) * Kf) := by
    calc
      ∑ j ∈ Finset.range m, f ω j ≤ (Finset.range m).card • 2 ^ size ω ^ ((Kq + 1) * Kf) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
      _ = m * 2 ^ size ω ^ ((Kq + 1) * Kf) := by simp
  calc
    ∑ j ∈ Finset.range m, f ω j ≤ m * 2 ^ size ω ^ ((Kq + 1) * Kf) := hsum
    _ < 2 ^ q ω * 2 ^ size ω ^ ((Kq + 1) * Kf) :=
      Nat.mul_lt_mul_of_pos_right (hm.trans_lt Nat.lt_two_pow_self) (Nat.two_pow_pos _)
    _ = 2 ^ (q ω + size ω ^ ((Kq + 1) * Kf)) := (pow_add 2 _ _).symm

lemma Short.card_filter_range {P : Ω → ℕ → Prop} {d : ∀ ω, DecidablePred (P ω)} (hq : Short q)
    (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Short fun ω => (@Finset.filter _ (fun j => P ω j) (d ω) (Finset.range (q ω))).card :=
  .of_le ((Easy.sum_range (f := fun ω j => @_root_.ite _ (P ω j) (d ω j) 1 0) hq
      (.ite (d := fun x : Ω × ℕ => d x.1 x.2) hP (.const 1) (.const 0))).congr fun ω => (Finset.card_filter ..).symm)
    hq fun ω => (Finset.card_filter_le _ _).trans (by simp)

lemma Easy.sup_range (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) :
    Easy fun ω => (Finset.range (q ω)).sup (f ω) :=
  .loop (fun ω m => (Finset.range m).sup (f ω)) (step := fun ω j s => Max.max (f ω j) s) hq (.const 0)
    (fun hπ hv => (hf.weaken hπ).max hv) (fun ω j _ => by simp [Finset.range_add_one, max_comm])
    (Easy.sum_range hq hf).1 fun ω m hm => (Finset.sup_le fun j hj => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.range_mono hm hj)).trans_lt (Nat.lt_size_self _)

lemma Easy.mul (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω * b ω :=
  (Easy.sum_range (f := fun ω j => if (b ω).testBit j then a ω * 2 ^ j else 0) (.size hb)
    (.ite hb.bit ((ha.weaken .fst).mul_two_pow .idx) (.const 0))).congr fun ω => by
    conv_rhs => rw [← Nat.mod_eq_of_lt (Nat.lt_size_self (b ω))]
    induction (b ω).size with
    | zero => simp [Nat.mod_one]
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]; split <;> simp [*, mul_add]

lemma Easy.div (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / b ω := by
  let s : Ω → ℕ → ℕ := fun ω j => (a ω / b ω) / 2 ^ ((a ω).size - j)
  let step : Ω → ℕ → ℕ → ℕ := fun ω j v =>
    if 0 < b ω ∧ (2 * v + 1) * b ω ≤ a ω / 2 ^ ((a ω).size - (j + 1)) then 2 * v + 1 else 2 * v
  have h0 : Easy fun ω => s ω 0 :=
    (Easy.const 0).congr fun ω => by
      have hlt : a ω / b ω < 2 ^ (a ω).size :=
        (Nat.div_le_self (a ω) (b ω)).trans_lt (Nat.lt_size_self (a ω))
      simp [s, Nat.div_eq_of_lt hlt]
  have hstep : ∀ {Ω' : Type} [Ctx Ω'] {π : Ω' → Ω × ℕ} {v : Ω' → ℕ},
      Proj π → Easy v → Easy fun x => step (π x).1 (π x).2 (v x) := by
    intro Ω' _ π v hπ hv
    have ha' : Easy fun x => a (π x).1 := ha.weaken (Proj.fst.comp hπ)
    have hb' : Easy fun x => b (π x).1 := hb.weaken (Proj.fst.comp hπ)
    have hj' : Easy fun x => (π x).2 := (Short.idx.weaken hπ).2
    have hv2 : Easy fun x => 2 * v x := (Easy.const 2).mul hv
    have hv21 : Easy fun x => 2 * v x + 1 := hv2.add (.const 1)
    have hk' : Easy fun x => (a (π x).1).size - ((π x).2 + 1) :=
      (Short.size ha').2.sub (hj'.add (.const 1))
    have hm' : Easy fun x => a (π x).1 / 2 ^ ((a (π x).1).size - ((π x).2 + 1)) :=
      ha'.div_two_pow hk'
    have hcond : Test fun x =>
        0 < b (π x).1 ∧ (2 * v x + 1) * b (π x).1 ≤ a (π x).1 / 2 ^ ((a (π x).1).size - ((π x).2 + 1)) :=
      (Test.lt (.const 0) hb').binary And (Test.le (hv21.mul hb') hm')
    exact Easy.ite hcond hv21 hv2
  have hs : ∀ ω, ∀ j < (a ω).size, s ω (j + 1) = step ω j (s ω j) := by
    intro ω j hj
    set k : ℕ := (a ω).size - (j + 1)
    have hsub : (a ω).size - j = k + 1 := by omega
    have hhalf : s ω (j + 1) / 2 = s ω j := by
      simp only [s, hsub, pow_succ, ← Nat.div_div_eq_div_mul, k]
    simp only [step]
    by_cases hB : 0 < b ω
    · have hdiv : s ω (j + 1) = (a ω / 2 ^ k) / b ω := by
        simp only [s, k, Nat.div_div_eq_div_mul, mul_comm (b ω)]
      have hiff : (2 * s ω j + 1) * b ω ≤ a ω / 2 ^ k ↔ 2 * s ω j + 1 ≤ s ω (j + 1) := by
        rw [hdiv, Nat.le_div_iff_mul_le hB]
      by_cases hle : (2 * s ω j + 1) * b ω ≤ a ω / 2 ^ k
      · rw [if_pos ⟨hB, hle⟩]
        have hge : 2 * s ω j + 1 ≤ s ω (j + 1) := hiff.mp hle
        omega
      · rw [if_neg (fun h => hle h.2)]
        have hlt : ¬ (2 * s ω j + 1 ≤ s ω (j + 1)) := fun h => hle (hiff.mpr h)
        omega
    · have hB0 : b ω = 0 := by omega
      simp [s, hB0]
  have hle : ∀ ω, ∀ j ≤ (a ω).size, s ω j < 2 ^ (a ω).size := by
    intro ω j _
    exact ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans_lt (Nat.lt_size_self (a ω))
  exact (Easy.loop s (Short.size ha) h0 hstep hs ha.1 hle).congr fun ω => by
    simp [s]

lemma Easy.mod (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % b ω :=
  (ha.sub (hb.mul (ha.div hb))).congr fun _ => (Nat.mod_def _ _).symm

lemma Easy.pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω ^ q ω :=
  .loop (fun ω j => a ω ^ j) (step := fun ω _ s => s * a ω) hq (.const 1)
    (fun hπ hv => hv.mul (ha.weaken (Proj.fst.comp hπ))) (fun _ _ _ => rfl)
    ((ha.1.mul hq.1).add (.const 1)) fun ω j h => (Nat.pow_le_pow_left (Nat.lt_size_self _).le j).trans_lt
      (by rw [← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_of_le (by gcongr)))

lemma Short.add (hq : Short q) (hr : Short r) : Short fun ω => q ω + r ω := ⟨hq.1.add hr.1, hq.2.add hr.2⟩
lemma Short.mul (hq : Short q) (hr : Short r) : Short fun ω => q ω * r ω := ⟨hq.1.mul hr.1, hq.2.mul hr.2⟩
lemma Short.pow (k : ℕ) (hq : Short q) : Short fun ω => q ω ^ k := ⟨hq.1.pow k, hq.2.pow (.const k)⟩
lemma Short.sub (hq : Short q) (ha : Easy a) : Short fun ω => q ω - a ω := .of_le (hq.2.sub ha) hq (by simp)
lemma Short.min (ha : Easy a) (hq : Short q) : Short fun ω => min (a ω) (q ω) := .of_le (ha.min hq.2) hq (by simp)

/-! ### Parameterized families and `Fast` transfer -/

variable {h n : I → ℕ} {P : Ω → I}

lemma IsPar.fixed (hP : IsPar h n P) : Fixed P := hP.1

lemma IsPar.weaken {π : Ω' → Ω} (hP : IsPar h n P) (hπ : Proj π) : IsPar h n fun ω => P (π ω) :=
  ⟨hP.1.weaken hπ, fun ω => (hP.2.1 _).trans (hπ.2.2.1 ω), fun ω => (hP.2.2 _).trans (hπ.2.1 ω)⟩

lemma IsPar.short (hP : IsPar h n P) (f : I → ℕ) (K : ℕ) (hf : ∀ p, f p ≤ h p ^ K) : Short fun ω => f (P ω) :=
  .fixed (hP.1.comp f) ⟨K, fun ω => (hf _).trans (Nat.pow_le_pow_left (hP.2.1 ω) K)⟩

lemma IsPar.short_h (hP : IsPar h n P) : Short fun ω => h (P ω) := hP.short h 1 (by simp)

lemma IsPar.easy (hP : IsPar h n P) (f : I → ℕ) (K : ℕ) (hf : ∀ p, f p ≤ 2 ^ h p ^ K) : Easy fun ω => f (P ω) :=
  .fixed (hP.1.comp f) (((hP.short_h.pow K).1.add (.const 1)).of_le fun ω =>
    Nat.size_le.2 ((hf _).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))))

private lemma has_high_bits_zero {n₀ s : ℕ} {D : Set Ω} {f : ℕ} (hf : 2 ≤ f)
    (hbits : Has f inp D s (bits a)) (m : ℕ) :
    Has f inp D (s + 1 + m) (insert (fun ω => ∀ i < m, (a ω).testBit (n₀ + i) = false) (bits a)) := by
  induction m with
  | zero =>
    exact hbits.gate (P := fun ω => ∀ i < 0, (a ω).testBit (n₀ + i) = false) [] (by simp) (by simp) (by simp)
  | succ m ih =>
    have hstep := ih.gate
      (P := fun ω => ∀ i < m + 1, (a ω).testBit (n₀ + i) = false)
      [fun ω => ∀ i < m, (a ω).testBit (n₀ + i) = false, fun ω => (a ω).testBit (n₀ + m) = true]
      (by
        intro R hR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨n₀ + m, rfl⟩)
      hf
      (by
        intro ω _ ω' _ he hQm i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact (he (fun ω => ∀ j < m, (a ω).testBit (n₀ + j) = false) (by simp)).mp
            (fun j hj => hQm j (Nat.lt_succ_of_lt hj)) i hi
        · refine Bool.eq_false_iff.mpr fun htrue => ?_
          have htrue' := (he (fun ω => (a ω).testBit (n₀ + i) = true) (by simp)).mpr htrue
          have hfalse := hQm i (Nat.lt_succ_self i)
          rw [hfalse] at htrue'
          exact Bool.false_ne_true htrue')
    exact hstep.subset le_rfl fun R hR => by
      rcases hR with rfl | hR
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hR)

private lemma test_of_fixed_bound (hP : IsPar h n P) {G : Ω → ℕ → Prop} (ha : Easy a)
    (hG : Fixed G) (h0 : ∀ ω x, G ω x → x < 2 ^ n (P ω)) :
    Test fun ω => G ω (a ω) := by
  obtain ⟨Ka, hKa⟩ := ha.1
  obtain ⟨Kb, hKb⟩ := ha.2
  refine ⟨Ka + Kb + 3, fun ω₀ L hL => ?_⟩
  have h2 : 2 ≤ L := (two_le_size ω₀).trans hL
  let N : ℕ := L ^ Ka
  let n₀ : ℕ := n (P ω₀)
  have ha_high : ∀ ω ∈ dom ω₀ L, ∀ i, N ≤ i → (a ω).testBit i = false := fun ω hω i hi =>
    Bool.eq_false_iff.mpr fun h =>
      (Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)).not_ge
        (((hKa ω).trans (Nat.pow_le_pow_left hω.2 Ka)).trans hi)
  let Q : Ω → Prop := fun ω => ∀ i < N - n₀, (a ω).testBit (n₀ + i) = false
  have hQ : Has (fan ω₀) inp (dom ω₀ L) (L ^ Kb + 1 + (N - n₀)) (insert Q (bits a)) :=
    has_high_bits_zero (two_le_fan ω₀) (hKb ω₀ L hL) (N - n₀)
  have hQ_iff : ∀ ω ∈ dom ω₀ L, Q ω ↔ a ω < 2 ^ n₀ := by
    intro ω hω
    refine ⟨fun hq => Nat.lt_pow_two_of_testBit _ fun k hk => ?_, fun hlt i _ => ?_⟩
    · by_cases hkN : k < N
      · simpa [Nat.add_sub_of_le hk] using hq (k - n₀) (by omega)
      · exact ha_high ω hω k (by omega)
    · refine Bool.eq_false_iff.mpr fun htrue => ?_
      have hge := (Nat.pow_le_pow_right (by omega) (Nat.le_add_right n₀ i)).trans
        (Nat.ge_two_pow_of_testBit htrue)
      omega
  let P_tbl : Ω → Prop := fun ω => G ω₀ (a ω % 2 ^ n₀)
  let args : List (Ω → Prop) := (List.range (min n₀ N)).map fun i ω => (a ω).testBit i = true
  have htbl := hQ.gate (P := P_tbl) args
    (by
      intro R hR
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hR
      exact Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    (by
      simp only [args, List.length_map, List.length_range]
      exact (min_le_left n₀ N).trans (hP.2.2 ω₀))
    (by
      intro ω hω ω' hω' he hPtbl
      have hmod : a ω % 2 ^ n₀ = a ω' % 2 ^ n₀ := Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < n₀
        · by_cases hiN : i < N
          · have hmem : (fun ω => (a ω).testBit i = true) ∈ args :=
              List.mem_map.mpr ⟨i, List.mem_range.mpr (lt_min hi hiN), rfl⟩
            simp [hi, Bool.eq_iff_iff.mpr (he _ hmem)]
          · simp [hi, ha_high ω hω i (by omega), ha_high ω' hω' i (by omega)]
        · simp [hi]
      simpa [P_tbl, hmod] using hPtbl)
  have hG_iff : ∀ ω ∈ dom ω₀ L, G ω (a ω) ↔ Q ω ∧ P_tbl ω := by
    intro ω hω
    have hPeq : P ω = P ω₀ := hP.1 ω₀ ω hω.1
    have hGeq : G ω = G ω₀ := hG ω₀ ω hω.1
    rw [hQ_iff ω hω]
    refine ⟨fun hGa => ?_, fun ⟨hlt, hPtbl⟩ => by simpa [P_tbl, Nat.mod_eq_of_lt hlt, hGeq] using hPtbl⟩
    have hlt : a ω < 2 ^ n₀ := by simpa [n₀, hPeq] using h0 ω (a ω) hGa
    exact ⟨hlt, by simpa [P_tbl, Nat.mod_eq_of_lt hlt, hGeq] using hGa⟩
  have hfinal := htbl.gate (P := fun ω => G ω (a ω)) [Q, P_tbl] (by simp) (two_le_fan ω₀)
    (fun ω hω ω' hω' he hGa => by
      rw [hG_iff ω' hω']
      obtain ⟨hq, ht⟩ := (hG_iff ω hω).mp hGa
      exact ⟨(he Q (by simp)).mp hq, (he P_tbl (by simp)).mp ht⟩)
  have hbound : L ^ Kb + 1 + (N - n₀) + 1 + 1 ≤ L ^ (Ka + Kb + 3) := by
    have h1 : 1 ≤ L ^ (Ka + Kb) := Nat.one_le_pow _ _ (by omega)
    have hKa_le : L ^ Ka ≤ L ^ (Ka + Kb) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have hKb_le : L ^ Kb ≤ L ^ (Ka + Kb) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have h8 : 8 ≤ L ^ 3 := by simpa using Nat.pow_le_pow_left h2 3
    calc
      L ^ Kb + 1 + (N - n₀) + 1 + 1 ≤ L ^ Kb + L ^ Ka + 3 := by omega
      _ ≤ 8 * L ^ (Ka + Kb) := by omega
      _ ≤ L ^ 3 * L ^ (Ka + Kb) := Nat.mul_le_mul_right _ h8
      _ = L ^ (Ka + Kb + 3) := by rw [← pow_add, add_comm 3]
  exact hfinal.subset hbound (by simp)

lemma IsPar.table (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) (K : ℕ) (hF : ∀ p a j, F p a j ≤ 2 ^ h p ^ K)
    (h0 : ∀ p a j, F p a j ≠ 0 → a < 2 ^ n p ∧ j ≤ h p ^ K) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => F (P ω) (a ω) (b ω) := by
  have hK : Short fun ω => h (P ω) ^ K := hP.short (fun p => h p ^ K) K fun _ => le_rfl
  let π : (Ω × ℕ) × ℕ → Ω := Prod.fst ∘ Prod.fst
  have hπ : Proj π := Proj.fst.comp Proj.fst
  have hG_fixed : Fixed fun y : (Ω × ℕ) × ℕ => fun x => (F (P (π y)) x y.2).testBit y.1.2 = true := by
    intro y₀ y e
    funext x
    dsimp only
    have hPeq : P (π y) = P (π y₀) := hP.1 _ _ e.1.1
    rw [hPeq, e.1.2, e.2]
  have hG_lt : ∀ (y : (Ω × ℕ) × ℕ) x,
      (F (P (π y)) x y.2).testBit y.1.2 = true → x < 2 ^ n (P (π y)) := by
    intro y x hbit
    have hne : F (P (π y)) x y.2 ≠ 0 := by
      intro hzero
      simp [hzero] at hbit
    exact (h0 _ _ _ hne).1
  have hbit : Test fun y : (Ω × ℕ) × ℕ => (F (P (π y)) (a (π y)) y.2).testBit y.1.2 = true :=
    test_of_fixed_bound (hP.weaken hπ) (ha.weaken hπ) hG_fixed hG_lt
  have heq : Test fun y : (Ω × ℕ) × ℕ => y.2 = b (π y) :=
    Test.eq Short.idx.2 (hb.weaken hπ)
  have hT : Test fun x : Ω × ℕ =>
      ∃ j, j ≤ h (P x.1) ^ K ∧ j = b x.1 ∧ (F (P x.1) (a x.1) j).testBit x.2 = true :=
    Test.exists_le (hK.weaken .fst) (heq.binary And hbit)
  refine Easy.of_bits hT (hK.1.add (.const 1)) (fun ω k => ?_) (fun ω k h => ?_)
  · constructor
    · intro hk
      have hne : F (P ω) (a ω) (b ω) ≠ 0 := by
        intro hzero
        simp [hzero] at hk
      exact ⟨b ω, (h0 _ _ _ hne).2, rfl, hk⟩
    · rintro ⟨j, -, rfl, hk⟩
      exact hk
  · rcases h with ⟨j, -, -, hk⟩
    have hle : 2 ^ k ≤ 2 ^ h (P ω) ^ K := (Nat.ge_two_pow_of_testBit hk).trans (hF _ _ _)
    have hk_le : k ≤ h (P ω) ^ K := (Nat.pow_le_pow_iff_right one_lt_two).mp hle
    omega

lemma IsPar.call (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K (F p))
    (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => F (P ω) (a ω) (b ω) (c ω) := by
  obtain ⟨Ksa, hKsa⟩ := ha.1
  obtain ⟨Ksb, hKsb⟩ := hb.1
  obtain ⟨Ksc, hKsc⟩ := hc.1
  obtain ⟨Kja, hKja⟩ := (ha.weaken .fst).2
  obtain ⟨Kjb, hKjb⟩ := (hb.weaken .fst).2
  obtain ⟨Kjc, hKjc⟩ := (hc.weaken .fst).2
  let Km : ℕ := max (max Ksa Ksb) Ksc + 1
  have hlt_pow : ∀ {ω : Ω} {L : ℕ}, size ω ≤ L →
      a ω < 2 ^ L ^ Km ∧ b ω < 2 ^ L ^ Km ∧ c ω < 2 ^ L ^ Km := by
    intro ω L hL
    have h1 : 1 ≤ L := le_trans (by decide) ((two_le_size ω).trans hL)
    have hbound : ∀ {f : Ω → ℕ} {Kf : ℕ}, (∀ ω, (f ω).size ≤ size ω ^ Kf) → Kf ≤ Km →
        f ω < 2 ^ L ^ Km := by
      intro f Kf hKf hKm
      have hsz : (f ω).size ≤ L ^ Km :=
        (hKf ω).trans ((Nat.pow_le_pow_left hL Kf).trans (Nat.pow_le_pow_right h1 hKm))
      exact (Nat.lt_size_self (f ω)).trans_le (Nat.pow_le_pow_right (by decide) hsz)
    exact ⟨hbound hKsa (by omega), hbound hKsb (by omega), hbound hKsc (by omega)⟩
  have hT : Test fun x : Ω × ℕ => (F (P x.1) (a x.1) (b x.1) (c x.1)).testBit x.2 = true := by
    refine ⟨Kja + Kjb + Kjc + Km * K + 2, fun x₀ L hL => ?_⟩
    have h2 : 2 ≤ L := (two_le_size x₀).trans hL
    have h1 : 1 ≤ L := by omega
    have hLω : size x₀.1 ≤ L := (le_max_left _ _).trans hL
    let L' : ℕ := L ^ Km
    have hLL' : L ≤ L' := by
      simpa only [pow_one] using Nat.pow_le_pow_right h1 (Nat.le_add_left 1 (max (max Ksa Ksb) Ksc))
    have hhL' : h (P x₀.1) ≤ L' := (hP.2.1 x₀.1).trans (hLω.trans hLL')
    have h2L' : 2 ≤ L' := h2.trans hLL'
    let inp' : Set ((Fin 3 → Fin (2 ^ L')) → Bool) :=
      {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L') => (v i : ℕ).testBit k}
    obtain ⟨l', hl', hl'len, hl'mem⟩ := (hF (P x₀.1) L' hhL' h2L').2 x₀.2
    let outPred : (Fin 3 → Fin (2 ^ L')) → Prop :=
      fun v => (F (P x₀.1) (v 0) (v 1) (v 2)).testBit x₀.2 = true
    have hFastHas : Has (n (P x₀.1)) inp' Set.univ (L' ^ K) {outPred} := by
      refine ⟨l', hl', hl'len, ?_⟩
      rintro Q rfl
      exact ⟨_, hl'mem, fun _ _ => Iff.rfl⟩
    let mkFin (m : ℕ) : Fin (2 ^ L') := ⟨m % 2 ^ L', Nat.mod_lt _ (Nat.two_pow_pos L')⟩
    let φ : Ω × ℕ → (Fin 3 → Fin (2 ^ L')) := fun x i =>
      match i.1 with
      | 0 => mkFin (a x.1)
      | 1 => mkFin (b x.1)
      | _ => mkFin (c x.1)
    have hφ_dom : ∀ x ∈ dom x₀ L,
        (φ x 0 : ℕ) = a x.1 ∧ (φ x 1 : ℕ) = b x.1 ∧ (φ x 2 : ℕ) = c x.1 := by
      intro x hx
      have hxω : size x.1 ≤ L := (le_max_left _ _).trans hx.2
      obtain ⟨ha', hb', hc'⟩ := hlt_pow hxω
      exact ⟨Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hc'⟩
    have hABC :=
      ((hKja x₀ L hL).subst (hKjb x₀ L hL) le_rfl id (fun _ => id) fun _ => .inl).subst
        (hKjc x₀ L hL) le_rfl id (fun _ => id) fun _ => .inl
    let Ain : Set ((Ω × ℕ) → Prop) := {Q | ∃ g ∈ inp', Q = fun x => g (φ x) = true}
    have hIn : Has (fan x₀) inp (dom x₀ L) (L ^ Kja + L ^ Kjb + L ^ Kjc) Ain := by
      refine hABC.mono le_rfl ?_
      rintro _ ⟨_, ⟨i, k, rfl⟩, rfl⟩
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, hi =>
        refine ⟨fun x => (a x.1).testBit k = true,
          Or.inl (Or.inl ⟨k, rfl⟩), fun x hx => ?_⟩
        have hval : (φ x ⟨0, hi⟩ : ℕ) = a x.1 := (hφ_dom x hx).1
        simp only [hval]
      | 1, hi =>
        refine ⟨fun x => (b x.1).testBit k = true,
          Or.inl (Or.inr ⟨fun x => (b x.1).testBit k = true, ⟨k, rfl⟩, rfl⟩), fun x hx => ?_⟩
        have hval : (φ x ⟨1, hi⟩ : ℕ) = b x.1 := (hφ_dom x hx).2.1
        simp only [hval]
      | 2, hi =>
        refine ⟨fun x => (c x.1).testBit k = true,
          Or.inr ⟨fun x => (c x.1).testBit k = true, ⟨k, rfl⟩, rfl⟩, fun x hx => ?_⟩
        have hval : (φ x ⟨2, hi⟩ : ℕ) = c x.1 := (hφ_dom x hx).2.2
        simp only [hval]
      | _ + 3, hi => omega
    have hComb := hIn.subst hFastHas (hP.2.2 x₀.1) φ (fun _ _ => Set.mem_univ _)
      (fun g hg => Or.inr ⟨g, hg, rfl⟩)
    have hbound : L ^ Kja + L ^ Kjb + L ^ Kjc + L' ^ K ≤ L ^ (Kja + Kjb + Kjc + Km * K + 2) := by
      set M : ℕ := Kja + Kjb + Kjc + Km * K
      have hL'pow : L' ^ K = L ^ (Km * K) := by
        simp only [L', ← pow_mul]
      have h1a : L ^ Kja ≤ L ^ M := Nat.pow_le_pow_right h1 (by omega)
      have h1b : L ^ Kjb ≤ L ^ M := Nat.pow_le_pow_right h1 (by omega)
      have h1c : L ^ Kjc ≤ L ^ M := Nat.pow_le_pow_right h1 (by omega)
      have h1f : L' ^ K ≤ L ^ M := hL'pow ▸ Nat.pow_le_pow_right h1 (by omega)
      have hsq : 4 ≤ L ^ 2 := by nlinarith
      calc
        L ^ Kja + L ^ Kjb + L ^ Kjc + L' ^ K ≤ 4 * L ^ M := by omega
        _ ≤ L ^ 2 * L ^ M := Nat.mul_le_mul_right _ hsq
        _ = L ^ (M + 2) := by rw [← pow_add, add_comm 2]
    refine hComb.mono hbound ?_
    rintro Q rfl
    refine ⟨outPred ∘ φ, Or.inr ⟨outPred, Set.mem_singleton _, rfl⟩, fun x hx => ?_⟩
    obtain ⟨h0, h1', h2'⟩ := hφ_dom x hx
    have hPx : P x.1 = P x₀.1 := hP.1 x₀.1 x.1 hx.1.1
    have hjx : x.2 = x₀.2 := hx.1.2
    simp only [Function.comp_def, outPred, h0, h1', h2', hPx, hjx]
  refine Easy.of_bits hT (q := fun ω => size ω ^ (Km * K)) ⟨Km * K, fun _ => le_rfl⟩
    (fun _ _ => Iff.rfl) ?_
  intro ω j hj
  have h2 : 2 ≤ size ω := two_le_size ω
  have h1 : 1 ≤ size ω := by omega
  let L' : ℕ := size ω ^ Km
  have hLL' : size ω ≤ L' := by
    simpa only [pow_one] using Nat.pow_le_pow_right h1 (Nat.le_add_left 1 (max (max Ksa Ksb) Ksc))
  obtain ⟨ha', hb', hc'⟩ := hlt_pow (ω := ω) (L := size ω) le_rfl
  let v : Fin 3 → Fin (2 ^ L') := fun i =>
    match i.1 with
    | 0 => ⟨a ω, ha'⟩
    | 1 => ⟨b ω, hb'⟩
    | _ => ⟨c ω, hc'⟩
  have hFlt : F (P ω) (a ω) (b ω) (c ω) < 2 ^ L' ^ K :=
    (hF (P ω) L' ((hP.2.1 ω).trans hLL') (h2.trans hLL')).1 v
  have hge : 2 ^ j ≤ F (P ω) (a ω) (b ω) (c ω) := Nat.ge_two_pow_of_testBit hj
  have hpow : 2 ^ j < 2 ^ size ω ^ (Km * K) := by
    simpa only [L', ← pow_mul] using hge.trans_lt hFlt
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow

lemma IsPar.call₂ (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K fun a b _ => F p a b)
    (ha : Easy a) (hb : Easy b) : Easy fun ω => F (P ω) (a ω) (b ω) := hP.call _ hF ha hb hb

lemma IsPar.call₁ (hP : IsPar h n P) (F : I → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K fun a _ _ => F p a)
    (ha : Easy a) : Easy fun ω => F (P ω) (a ω) := hP.call _ hF ha ha ha

lemma Test.of_toNat {u : Ω → Bool} (h : Easy fun ω => (u ω).toNat) : Test fun ω => u ω = true :=
  (Test.eq h (.const 1)).congr (by simp)

theorem eventually_fast (h n : I → ℕ) (hn : ∀ p, 2 ≤ n p) (F : I → ℕ → ℕ → ℕ → ℕ)
    (H : ∀ (Ω : Type) [Ctx Ω] (P : Ω → I) (a b c : Ω → ℕ), IsPar h n P → Easy a → Easy b → Easy c →
      Easy fun ω => F (P ω) (a ω) (b ω) (c ω)) : ∀ᶠ K in atTop, ∀ p, Fast (h p) (n p) K (F p) := by
  let Ω : Type := Σ x : {x : I × ℕ // h x.1 ≤ x.2 ∧ 2 ≤ x.2}, Fin 3 → Fin (2 ^ x.1.2)
  letI : Ctx Ω :=
    { same := fun ω₁ ω₂ => ω₁.1 = ω₂.1
      fan := fun ω => n ω.1.1.1
      size := fun ω => ω.1.1.2
      inp := {g | ∃ (i : Fin 3) (k : ℕ), g = fun ω : Ω => (ω.2 i : ℕ).testBit k}
      two_le_fan := fun ω => hn ω.1.1.1
      two_le_size := fun ω => ω.1.2.2 }
  let P : Ω → I := fun ω => ω.1.1.1
  let coord : Fin 3 → Ω → ℕ := fun i ω => (ω.2 i : ℕ)
  have hP : IsPar h n P :=
    ⟨fun _ _ e => congrArg (fun x => x.1.1) e.symm, fun ω => ω.1.2.1, fun _ => le_rfl⟩
  have hcoord : ∀ i : Fin 3, Easy (coord i) := by
    intro i
    refine ⟨⟨1, fun ω => by
      rw [pow_one]
      exact Nat.size_le.2 (ω.2 i).isLt⟩, ⟨2, fun ω₀ L hL => ?_⟩⟩
    let M : ℕ := ω₀.1.1.2
    have h2M : 2 ≤ M := ω₀.1.2.2
    have hML : M ≤ L := hL
    let A : ℕ → Set (Ω → Prop) := fun m =>
      insert (fun _ => False) ((fun k ω => (coord i ω).testBit k = true) '' {k | k < m})
    have hbuild : ∀ m, Has (Ctx.fan ω₀) Ctx.inp (dom ω₀ L) (m + 1) (A m) := by
      intro m
      induction m with
      | zero =>
        refine (Has.empty.gate (P := fun _ => False) [] (by simp) (by simp) (by simp)).subset
          le_rfl ?_
        rintro Q (rfl | ⟨k, hk, _⟩)
        · exact Set.mem_insert _ _
        · exact absurd hk (Nat.not_lt_zero k)
      | succ m ih =>
        refine (ih.input (g := fun ω : Ω => (ω.2 i : ℕ).testBit m) ⟨i, m, rfl⟩).subset
          le_rfl ?_
        rintro Q (rfl | ⟨k, hk, rfl⟩)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨k, hkm, rfl⟩)
          · exact Set.mem_insert _ _
    have hMbound : M + 1 ≤ L ^ 2 := by nlinarith
    refine (hbuild M).mono hMbound ?_
    rintro Q ⟨k, rfl⟩
    by_cases hk : k < M
    · exact ⟨_, Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩, fun _ _ => Iff.rfl⟩
    · refine ⟨fun _ => False, Set.mem_insert _ _, fun ω hω => ?_⟩
      refine ⟨False.elim, fun hbit => ?_⟩
      have hge : 2 ^ k ≤ (ω.2 i : ℕ) := Nat.ge_two_pow_of_testBit hbit
      have hlt : (ω.2 i : ℕ) < 2 ^ M := by
        have hlen : ω.1.1.2 = M := congrArg (fun x => x.1.2) hω.1.symm
        exact hlen ▸ (ω.2 i).isLt
      have hpow : 2 ^ M ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hEasy : Easy fun ω => F (P ω) (coord 0 ω) (coord 1 ω) (coord 2 ω) :=
    H Ω P (coord 0) (coord 1) (coord 2) hP (hcoord 0) (hcoord 1) (hcoord 2)
  obtain ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩ := hEasy
  refine Filter.eventually_atTop.2 ⟨max K₁ K₂, fun K hK p L hpL h2L => ?_⟩
  have hK1 : K₁ ≤ K := (le_max_left K₁ K₂).trans hK
  have hK2 : K₂ ≤ K := (le_max_right K₁ K₂).trans hK
  let x₀ : {x : I × ℕ // h x.1 ≤ x.2 ∧ 2 ≤ x.2} := ⟨(p, L), hpL, h2L⟩
  let φ : (Fin 3 → Fin (2 ^ L)) → Ω := fun v => ⟨x₀, v⟩
  let ω₀ : Ω := φ (fun _ => ⟨0, Nat.two_pow_pos L⟩)
  constructor
  · intro v
    have hsz : (F p (v 0) (v 1) (v 2)).size ≤ L ^ K₁ := hK₁ (φ v)
    exact Nat.size_le.1 (hsz.trans (Nat.pow_le_pow_right (by omega) hK1))
  · obtain ⟨l, hl, hllen, hlsem⟩ := hK₂ ω₀ L le_rfl
    have hcirc : Circuit (n p)
        {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k}
        (l.map (· ∘ φ)) := by
      clear hllen hlsem
      induction hl with
      | nil => exact .nil
      | @input f tl hf _ ih =>
        obtain ⟨i, k, rfl⟩ := hf
        exact .input ⟨i, k, rfl⟩ ih
      | @gate f tl args hsub hlen hdep _ ih =>
        refine .gate (args.map (· ∘ φ))
          (fun _ hg => by
            obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
            exact List.mem_map_of_mem (hsub hg'))
          (by rw [List.length_map]; exact hlen)
          (fun v v' hv => hdep (φ v) (φ v') fun g hg => hv (g ∘ φ) (List.mem_map_of_mem hg))
          ih
    intro j
    obtain ⟨g, hgl, hg⟩ := hlsem _ ⟨j, rfl⟩
    refine ⟨l.map (· ∘ φ), hcirc, ?_, ?_⟩
    · simpa using hllen.trans (Nat.pow_le_pow_right (by omega) hK2)
    · refine List.mem_map.mpr ⟨g, hgl, funext fun v => ?_⟩
      exact Bool.eq_iff_iff.mpr (hg (φ v) ⟨rfl, le_rfl⟩)

/-! ### Automation tactic `easy` -/

lemma drop_fst {F : (Ω × ℕ → α) → Prop} {G : (Ω → α) → Prop}
    (w : ∀ {g : Ω → α}, G g → F fun x => g x.1)
    {f : Ω × ℕ → α} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : G fun ω => f (ω, 0)) : F f :=
  (congrArg F (funext fun x => e x.1 x.2)).mp (w H)

syntax "easy_hyp" : tactic
macro_rules | `(tactic| easy_hyp) => `(tactic| first
  | assumption
  | apply Fixed.snd
  | apply Short.idx
  | ((first | apply drop_fst (fun h => Easy.weaken h Proj.fst)
            | apply drop_fst (fun h => Short.weaken h Proj.fst)
            | apply drop_fst (fun h => Test.weaken h Proj.fst)
            | apply drop_fst (fun h => Fixed.weaken h Proj.fst)
            | apply drop_fst (fun h => IsPar.weaken h Proj.fst));
     (exact fun _ _ => rfl); (try dsimp only); easy_hyp)
  | exact IsPar.fixed (by assumption)
  | exact IsPar.short_h (by assumption))

syntax "easy_fixed" : tactic
macro_rules | `(tactic| easy_fixed) => `(tactic| first
  | apply Fixed.const | easy_hyp
  | (apply Fixed.app <;> easy_fixed))

macro "easy_short" : tactic => `(tactic| first
  | apply Short.const | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub
  | apply Short.min | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card_filter_range)

macro "easy_step" : tactic => `(tactic| first
  | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow
  | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum_range | apply Easy.sup_range
  | apply Easy.min | apply Easy.max | easy_short
  | apply Test.const | apply Test.binary And | apply Test.binary Or | apply Test.not | apply Test.binary Iff
  | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le
  | apply Test.exists_lt | apply Test.exists_le | apply Test.binary (· → ·) | apply Test.testBit | apply Test.decide
  | apply Test.ite | apply Test.test_bool_not
  | ((fail_if_success (change Test fun _ => _ = true)); apply Test.bool_eq))

syntax "easy" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| easy) => `(tactic| easy [])
  | `(tactic| easy [$[$ts],*]) => `(tactic| focus repeat' with_reducible first
    | easy_hyp $[| apply $ts]* | easy_step
    | (apply Short.easy; first | easy_hyp $[| apply $ts]* | easy_short)
    | (apply Test.fixed; easy_fixed))

attribute [irreducible] Easy Short Test Fixed Proj IsPar

end GaussianFoundations.Seed.Circ
