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
  obtain ⟨l, hl, hl', h⟩ := h
  choose! G hG e using h
  refine ⟨(fun ω => decide (∃ ω' ∈ D, (∀ Q ∈ args, G Q ω' = G Q ω) ∧ P ω')) :: l,
    .gate (args.map G) (List.forall_mem_map.2 fun Q hQ => hG Q (ha Q hQ)) (by simpa) ?_ hl, by simpa, ?_⟩
  · intro ω ω' h
    rw [List.forall_mem_map] at h
    rw [decide_eq_decide]
    simp +contextual only [h]
  · rintro Q (rfl | hQ)
    · refine ⟨_, List.mem_cons_self, fun ω hω => ?_⟩
      rw [decide_eq_true_eq]
      refine ⟨fun ⟨ω', hω', h, h'⟩ => hP ω' hω' ω hω (fun R hR => ?_) h', fun h => ⟨ω, hω, by simp, h⟩⟩
      rw [← e R (ha R hR) ω hω, ← e R (ha R hR) ω' hω', h R hR]
    · exact ⟨G Q, List.mem_cons_of_mem _ (hG Q hQ), e Q hQ⟩

lemma Has.subst {inp' : Set (Ω' → Bool)} {D' : Set Ω'} {B : Set (Ω' → Prop)} (h : Has n inp D s A)
    (h' : Has n' inp' D' s' B) (hn : n' ≤ n) (φ : Ω → Ω') (hφ : ∀ ω ∈ D, φ ω ∈ D')
    (hi : ∀ g ∈ inp', g ∘ φ ∈ inp ∨ (fun ω => g (φ ω) = true) ∈ A) :
    Has n inp D (s + s') (A ∪ (· ∘ φ) '' B) := by
  obtain ⟨l, hl, hl', h'⟩ := h'
  have key : Has n inp D (s + l.length) (A ∪ {P | ∃ g ∈ l, P = fun ω => g (φ ω) = true}) := by
    clear hl' h'
    have sub (f) (l : List (Ω' → Bool)) : A ∪ {P | ∃ g ∈ f :: l, P = fun ω => g (φ ω) = true} ⊆
        insert (fun ω => f (φ ω) = true) (A ∪ {P | ∃ g ∈ l, P = fun ω => g (φ ω) = true}) := by
      rintro P (hP | ⟨g, hg, rfl⟩)
      · exact .inr (.inl hP)
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact .inl rfl
        · exact .inr (.inr ⟨g, hg, rfl⟩)
    induction hl with
    | nil => simpa using h
    | @input f l hf _ ih =>
      rcases hi f hf with hf | hf
      · exact (ih.input hf).subset le_rfl (sub f l)
      · exact ih.subset (by simp) ((sub f l).trans (Set.insert_subset (.inl hf) subset_rfl))
    | @gate f l args ha hn' hf _ ih =>
      refine (ih.gate (args.map fun g ω => g (φ ω) = true)
          (List.forall_mem_map.2 fun g hg => .inr ⟨g, ha hg, rfl⟩) (by simpa using hn'.trans hn) ?_).subset
        le_rfl (sub f l)
      intro ω _ ω' _ e
      rw [List.forall_mem_map] at e
      rw [hf (φ ω) (φ ω') fun g hg => Bool.eq_iff_iff.2 (e g hg)]
      exact id
  refine key.mono (by omega) ?_
  rintro P (hP | ⟨P, hP, rfl⟩)
  · exact ⟨P, .inl hP, by simp⟩
  · obtain ⟨g, hg, e⟩ := h' P hP
    exact ⟨_, .inr ⟨g, hg, rfl⟩, fun ω hω => e _ (hφ ω hω)⟩

private lemma Has.union (h : Has n inp D s A) (h' : Has n inp D s' B) : Has n inp D (s + s') (A ∪ B) := by
  simpa using h.subst h' le_rfl id (fun _ => id) fun _ => .inl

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
def Joint (A : Set (Ω → Prop)) : Prop :=
  ∃ K, ∀ (ω₀ : Ω) L, size ω₀ ≤ L → Has (fan ω₀) inp (dom ω₀ L) (L ^ K) A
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
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (L ^ (a + b)) hL]

private lemma pow_le_pow {a b m n : ℕ} (ha : a ≤ b) (hb : 1 ≤ b) (h : m ≤ n) : a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left ha m).trans (Nat.pow_le_pow_right hb h)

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
lemma Tame.add : Tame q → Tame r → Tame fun ω => q ω + r ω := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b + 1, fun ω => (add_le_add (ha ω) (hb ω)).trans (pow_add_pow_le (two_le_size ω) _ _)⟩
lemma Tame.mul : Tame q → Tame r → Tame fun ω => q ω * r ω := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun ω => by rw [pow_add]; exact Nat.mul_le_mul (ha ω) (hb ω)⟩
lemma Tame.pow (h : Tame q) (k : ℕ) : Tame fun ω => q ω ^ k :=
  let ⟨K, hK⟩ := h
  ⟨K * k, fun ω => (Nat.pow_le_pow_left (hK ω) k).trans (by rw [← pow_mul])⟩
lemma Tame.weaken {f : Ω' → ℕ} (hf : Tame f) (h : Proj π) : Tame fun ω => f (π ω) :=
  hf.imp fun _ hK ω => (hK _).trans (Nat.pow_le_pow_left (h.2.2.1 ω) _)

lemma Joint.subset {A B : Set (Ω → Prop)} (h : Joint A) (hB : B ⊆ A) : Joint B :=
  h.imp fun _ h ω₀ L hL => (h ω₀ L hL).subset le_rfl hB

lemma Joint.weaken {A : Set (Ω' → Prop)} (hA : Joint A) (h : Proj π) : Joint ((· ∘ π) '' A) :=
  hA.imp fun K hK ω₀ L hL => by
    simpa using (Has.empty (inp := inp) (D := dom ω₀ L)).subst
      (hK (π ω₀) L ((h.2.2.1 _).trans hL)) (h.2.1 ω₀) π
      (fun ω hω => ⟨h.1 _ _ hω.1, (h.2.2.1 _).trans hω.2⟩) fun g hg => .inl (h.2.2.2 g hg)

lemma Test.weaken {P : Ω' → Prop} (hP : Test P) (h : Proj π) : Test fun ω => P (π ω) := by
  have := Joint.weaken hP h
  rwa [Set.image_singleton] at this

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
  refine (((ha ω₀ L hL).union (hb ω₀ L hL)).gate (P := fun ω => op (P ω) (Q ω)) [P, Q] (by simp)
    (two_le_fan ω₀) fun ω _ ω' _ e => by rw [e P (by simp), e Q (by simp)]; exact id).subset
    ((Nat.add_le_add_right (pow_add_pow_le h2 a b) 1).trans (pow_add_pow_le h2 _ 0)) (by simp)

lemma Joint.range {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Joint (insert (fun ω => ∃ j, P ω j) (Set.range fun j ω => P ω j)) := by
  obtain ⟨K, hK⟩ := hP
  obtain ⟨k, hk⟩ := hq
  refine ⟨(k + 1) * (2 + (K + 1) + 1), fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  have hN : L ≤ L ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hb (ω) (hω : ω ∈ dom ω₀ L) (j) (hj : P ω j) : j < L ^ (k + 1) :=
    (h ω j hj).trans_le ((hk ω).trans (pow_le_pow hω.2 (by omega) (Nat.le_succ k)))
  rw [pow_mul]
  generalize L ^ (k + 1) = N at *
  have key (m) (hm : m ≤ N + 1) : Has (fan ω₀) inp (dom ω₀ L) (m * (N ^ K + 1) + 1)
      (insert (fun ω => ∃ j < m, P ω j) ((fun j ω => P ω j) '' Set.Iio m)) := by
    induction m with
    | zero => simpa using Has.empty.gate (P := fun _ => False) [] (by simp) (by simp) (by simp)
    | succ m ih =>
      have hm' : m ≤ N := by omega
      have hstep := (ih (by omega)).subst (hK (ω₀, m) N (max_le (hL.trans hN) hm')) le_rfl (·, m)
        (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (hω.2.trans hN) hm'⟩) (by rintro _ ⟨g, hg, rfl⟩; exact .inl hg)
      rw [Set.image_singleton] at hstep
      refine (hstep.gate (P := fun ω => ∃ j < m + 1, P ω j) [fun ω => ∃ j < m, P ω j, fun ω => P ω m]
          (by simp [Function.comp_def]) (two_le_fan ω₀) fun ω _ ω' _ e => ?_).subset
        (by ring_nf; rfl) (Set.insert_subset_insert ?_)
      · simp only [List.forall_mem_cons] at e
        simp only [Nat.exists_lt_succ_right, e.1, e.2.1, imp_self]
      · rintro _ ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl (.inr ⟨j, hj, rfl⟩)
        · exact .inr rfl
  refine (key _ le_rfl).mono ?_ ?_
  · have h2 : 2 ≤ N := by omega
    refine le_trans (Nat.add_le_add_right ?_ 1) (pow_add_pow_le h2 (2 + (K + 1)) 0)
    rw [pow_add N 2]
    exact Nat.mul_le_mul (by nlinarith) (pow_add_pow_le h2 K 0)
  · rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨_, .inl rfl, fun ω hω =>
        exists_congr fun j => and_iff_right_of_imp fun hj => (hb ω hω j hj).trans (by simp)⟩
    · refine ⟨_, .inr ⟨min j N, by simp, rfl⟩, fun ω hω => ?_⟩
      rcases le_total j N with hj | hj
      · simp [hj]
      · simp only [min_eq_right hj]
        exact iff_of_false (fun h => Nat.lt_irrefl N (hb ω hω _ h)) fun h => (hb ω hω _ h).not_ge hj

/-! ### Boolean logic and bitwise arithmetic -/

private lemma lt_size_of_testBit {a j : ℕ} (h : a.testBit j = true) : j < a.size :=
  Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)

private lemma lt_size_of_ne {a b j : ℕ} (h : ¬ a.testBit j = b.testBit j) : j < a.size + b.size := by
  have := @lt_size_of_testBit a j
  have := @lt_size_of_testBit b j
  grind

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
    rintro _ rfl
    exact ⟨_, ⟨_, ⟨x₀.2, rfl⟩, rfl⟩, fun x hx => by simp only [Function.comp_def, hx.1.2]⟩)

lemma Easy.of_bits {T : Ω × ℕ → Prop} (hT : Test T) (hq : Tame q)
    (e : ∀ ω j, (a ω).testBit j = true ↔ T (ω, j)) (h : ∀ ω j, T (ω, j) → j < q ω) : Easy a := by
  simp only [← e] at h
  refine ⟨hq.of_le fun ω => Nat.size_le.2 (Nat.lt_pow_two_of_testBit _ fun j hj =>
      Bool.eq_false_iff.2 fun e => (h ω j e).not_ge hj),
    (Joint.range (hT.congr fun x => (e x.1 x.2).symm) hq h).subset (Set.subset_insert _ _)⟩

private lemma Easy.of_input {Ω : Type} [Ctx Ω] {a : Ω → ℕ} (hs : ∀ ω, (a ω).size ≤ size ω)
    (hi : ∀ k, (fun ω => (a ω).testBit k) ∈ inp) : Easy a :=
  .of_bits (q := fun ω => (a ω).size) (T := fun x : Ω × ℕ => (a x.1).testBit x.2 = true)
    ⟨0, fun x _ _ => ((Has.empty (inp := Ctx.inp (Ω := Ω × ℕ))).input
      (g := fun y : Ω × ℕ => (a y.1).testBit x.2) ⟨_, hi x.2, rfl⟩).mono
      (by simp) (by rintro _ rfl; exact ⟨_, .inl rfl, fun y hy => by simp only [hy.1.2]⟩)⟩
    ⟨1, fun ω => by rw [pow_one]; exact hs ω⟩ (by simp) fun _ _ => lt_size_of_testBit

lemma Easy.fixed (ha : Fixed a) (h : Tame fun ω => (a ω).size) : Easy a :=
  .of_bits (T := fun x => (a x.1).testBit x.2 = true)
    (.fixed ((((ha.weaken .fst).comp Nat.testBit).app Fixed.snd).comp (· = true))) h (by simp)
    fun _ _ => lt_size_of_testBit

lemma Short.fixed (ha : Fixed a) (h : Tame a) : Short a :=
  ⟨h, .fixed ha (h.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self)⟩
lemma Short.const (c : ℕ) : Short fun _ : Ω => c := .fixed (.const c) (.const c)
lemma Easy.const (c : ℕ) : Easy fun _ : Ω => c := (Short.const c).2
lemma Short.idx : Short (Prod.snd : Ω × ℕ → ℕ) :=
  .fixed Fixed.snd ⟨1, fun x => by rw [pow_one]; exact le_max_right _ _⟩
lemma Short.of_le (ha : Easy a) (hq : Short q) (h : ∀ ω, a ω ≤ q ω) : Short a := ⟨hq.1.of_le h, ha⟩

lemma Test.eq (ha : Easy a) (hb : Easy b) : Test fun ω => a ω = b ω :=
  (Test.exists_of_tame (P := fun ω j => ¬ (a ω).testBit j = (b ω).testBit j)
    (ha.bit.bool_eq hb.bit).not (ha.1.add hb.1) fun _ _ => lt_size_of_ne).not.congr fun ω => by
      simp only [not_exists, not_not]
      exact ⟨Nat.eq_of_testBit_eq, by simp +contextual⟩

lemma Test.testBit (ha : Easy a) (hb : Easy b) : Test fun ω => (a ω).testBit (b ω) = true :=
  (Test.exists_of_tame (P := fun ω j => j = b ω ∧ (a ω).testBit j)
    ((Test.eq Short.idx.2 (hb.weaken .fst)).binary And ha.bit) ha.1
    fun _ _ h => lt_size_of_testBit h.2).congr (by simp)

lemma Test.lt (ha : Easy a) (hb : Easy b) : Test fun ω => a ω < b ω := by
  have h1 : Test fun x : Ω × ℕ => ∃ k, x.2 < k ∧ ¬ (a x.1).testBit k = (b x.1).testBit k :=
    .exists_of_tame (.binary And (.fixed (((Fixed.snd.weaken .fst).comp LT.lt).app Fixed.snd))
      ((ha.weaken .fst).bit.bool_eq (hb.weaken .fst).bit).not)
      ((ha.1.add hb.1).weaken .fst) fun _ _ h => lt_size_of_ne h.2
  refine (Test.exists_of_tame (P := fun ω j => (b ω).testBit j ∧ ¬ (a ω).testBit j ∧
    ¬ ∃ k, j < k ∧ ¬ (a ω).testBit k = (b ω).testBit k)
    (hb.bit.binary And (ha.bit.not.binary And h1.not)) hb.1
    fun _ _ h => lt_size_of_testBit h.1).congr fun ω => ⟨?_, fun h => ?_⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact Nat.lt_of_testBit j (by simpa using h2) h1 (by simpa using h3)
  · obtain ⟨j, h1, h2⟩ := Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.2 h.ne)
    simp only [Nat.testBit_xor, bne_eq_false_iff_eq, bne_iff_ne] at h1 h2
    have := fun x y => h.not_gt (Nat.lt_of_testBit j x y fun k hk => (h2 k hk).symm)
    exact ⟨j, by grind, by grind, by simpa using h2⟩

lemma Test.le (ha : Easy a) (hb : Easy b) : Test fun ω => a ω ≤ b ω := (Test.lt hb ha).not.congr (by simp)
lemma Test.exists_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j < q ω ∧ P ω j :=
  .exists_of_tame ((Test.lt Short.idx.2 (hq.2.weaken .fst)).binary And hP) hq.1 fun _ _ h => h.1
lemma Test.exists_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j ≤ q ω ∧ P ω j :=
  .exists_of_tame ((Test.le Short.idx.2 (hq.2.weaken .fst)).binary And hP)
    (hq.1.add (.const 1)) fun _ _ h => by omega
lemma Test.forall_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j < q ω → P ω j := (Test.exists_lt (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)
lemma Test.forall_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j ≤ q ω → P ω j := (Test.exists_le (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Easy.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  .of_bits (((h.weaken .fst).binary And ha.bit).binary Or ((h.weaken .fst).not.binary And hb.bit))
    (ha.1.add hb.1) (fun ω j => by split <;> simp [*]) fun ω j hj => by
      have := @lt_size_of_testBit (a ω) j
      have := @lt_size_of_testBit (b ω) j
      grind

lemma Short.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Short a) (hb : Short b) :
    Short fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  ⟨(ha.1.add hb.1).of_le fun ω => by split <;> simp, .ite h ha.2 hb.2⟩

lemma Short.toNat (h : Test fun ω => u ω = true) : Short fun ω => (u ω).toNat :=
  .of_le ((Easy.ite (d := inferInstance) h (.const 1) (.const 0)).congr
    fun ω => by split <;> simp [*]) (.const 1) fun ω => by cases u ω <;> simp

lemma Easy.min (ha : Easy a) (hb : Easy b) : Easy fun ω => min (a ω) (b ω) := .ite (.le ha hb) ha hb
lemma Easy.max (ha : Easy a) (hb : Easy b) : Easy fun ω => max (a ω) (b ω) := .ite (.le ha hb) hb ha

lemma Easy.mod_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % 2 ^ b ω :=
  .of_bits ((Test.lt Short.idx.2 (hb.weaken .fst)).binary And ha.bit) ha.1 (by simp)
    fun _ _ h => lt_size_of_testBit h.2

lemma Easy.compl (ha : Easy a) (hq : Short q) : Easy fun ω => 2 ^ q ω - (a ω % 2 ^ q ω + 1) :=
  .of_bits ((Test.lt Short.idx.2 (hq.2.weaken .fst)).binary And ha.bit.not) hq.1
    (fun ω j => by
      rw [Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
      grind)
    fun _ _ h => h.1

lemma Easy.add (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω + b ω := by
  have e (ω j) : (a ω + b ω).testBit j = true ↔ ((a ω).testBit j = (b ω).testBit j ↔
      2 ^ j - (a ω % 2 ^ j + 1) < b ω % 2 ^ j) := by
    have := Nat.mod_lt (a ω) (Nat.two_pow_pos j)
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div (Nat.two_pow_pos j),
      decide_eq_decide, decide_eq_true_eq]
    split <;> omega
  refine .of_bits ((ha.bit.bool_eq hb.bit).binary Iff
      (.lt ((ha.weaken .fst).compl .idx) ((hb.weaken .fst).mod_two_pow Short.idx.2)))
    ((ha.1.add hb.1).add (.const 1)) e fun ω j h => (lt_size_of_testBit ((e ω j).2 h)).trans_le ?_
  exact Nat.size_le.2 ((add_lt_add (Nat.lt_size_self _) (Nat.lt_size_self _)).trans_le
    (pow_add_pow_le le_rfl _ _))

lemma Easy.div_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / 2 ^ b ω :=
  .of_bits (.testBit (ha.weaken .fst) (Short.idx.2.add (hb.weaken .fst))) ha.1
    (by simp [Nat.testBit_div_two_pow]) fun _ _ h => (Nat.le_add_right _ _).trans_lt (lt_size_of_testBit h)

lemma Short.size (ha : Easy a) : Short fun ω => (a ω).size := by
  have hsize (n m : ℕ) : n / 2 ^ m = 1 ↔ n.size = m + 1 := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    rw [show n / 2 ^ m = 1 ↔ 1 ≤ n / 2 ^ m ∧ n / 2 ^ m < 2 by omega, Nat.le_div_iff_mul_le hpos,
      Nat.div_lt_iff_lt_mul hpos, one_mul, mul_comm 2, ← pow_succ, ← Nat.lt_size, ← Nat.size_le]
    omega
  have hT : Test fun x : Ω × ℕ => ∃ m, a x.1 / 2 ^ m = 1 ∧ (m + 1).testBit x.2 = true :=
    .exists_of_tame (.binary And
        (.eq ((ha.weaken (Proj.fst.comp Proj.fst)).div_two_pow Short.idx.2) (.const 1))
        (.fixed fun _ _ e => by rw [e.1.2, e.2]))
      (ha.1.weaken .fst) fun x m hm => by have := (hsize (a x.1) m).1 hm.1; omega
  refine ⟨ha.1, .of_bits hT ha.1 (fun ω j => ?_) fun ω j ⟨m, hm, hbit⟩ => ?_⟩
  · refine ⟨fun hbit => ?_, fun ⟨m, hm, hbit⟩ => (hsize _ _).1 hm ▸ hbit⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := (a ω).size) fun h0 => by simp [h0] at hbit
    exact ⟨m, (hsize _ _).2 hm, by simpa [hm] using hbit⟩
  · exact (hsize _ _).1 hm ▸ Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hbit)

lemma Easy.sub (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω - b ω :=
  (Easy.ite (d := inferInstance) (.le hb ha) (((ha.compl (.size ha)).add hb).compl (.size ha))
    (.const 0)).congr fun ω => by
      have := Nat.lt_size_self (a ω)
      split
      · rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt] <;> omega
      · omega

lemma Easy.mul_two_pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω * 2 ^ q ω :=
  .of_bits ((Test.le (hq.2.weaken .fst) Short.idx.2).binary And
      (.testBit (ha.weaken .fst) (Short.idx.2.sub (hq.2.weaken .fst))))
    (ha.1.add hq.1) (by simp [Nat.testBit_mul_two_pow])
    fun _ _ h => by have := lt_size_of_testBit h.2; simp only at this; omega

/-! ### Bounded loops, sums, and arithmetic -/

lemma Easy.loop {B : Ω → ℕ} (s : Ω → ℕ → ℕ) {step : Ω → ℕ → ℕ → ℕ} (hq : Short q)
    (h0 : Easy fun ω => s ω 0)
    (hstep : ∀ {Ω' : Type} [Ctx Ω'] {π : Ω' → Ω × ℕ} {v : Ω' → ℕ},
      Proj π → Easy v → Easy fun x => step (π x).1 (π x).2 (v x))
    (hs : ∀ ω, ∀ j < q ω, s ω (j + 1) = step ω j (s ω j))
    (hB : Tame B) (hle : ∀ ω, ∀ j ≤ q ω, s ω j < 2 ^ B ω) : Easy fun ω => s ω (q ω) := by
  letI : Ctx (ℕ × (Ω × ℕ)) :=
    ⟨fun x y => same x.2 y.2, fun x => fan x.2, fun x => Max.max (size x.2) x.1.size,
      (· ∘ Prod.snd) '' (inp : Set (Ω × ℕ → Bool)) ∪ Set.range fun k x => x.1.testBit k,
      fun x => two_le_fan x.2, fun x => le_max_of_le_left (two_le_size x.2)⟩
  have hπ : Proj (Prod.snd : ℕ × (Ω × ℕ) → Ω × ℕ) :=
    ⟨fun _ _ h => h, fun _ => le_rfl, fun _ => le_max_left _ _, fun g hg => .inl ⟨g, hg, rfl⟩⟩
  have hv : Easy (Prod.fst : ℕ × (Ω × ℕ) → ℕ) :=
    .of_input (fun _ => le_max_right _ _) fun k => .inr ⟨k, rfl⟩
  let step' (x : ℕ × (Ω × ℕ)) := if x.2.2 < q x.2.1 then step x.2.1 x.2.2 x.1 else x.1
  have hstep' : Easy step' := .ite ((Test.lt Short.idx.2 (hq.2.weaken .fst)).weaken hπ) (hstep hπ hv) hv
  refine ⟨hB.of_le fun ω => Nat.size_le.2 (hle ω (q ω) le_rfl), ?_⟩
  obtain ⟨K₀, hK₀⟩ := h0.2
  obtain ⟨Ks, hKs⟩ := hstep'.2
  obtain ⟨k, hk⟩ := hq.1.add hB
  refine ⟨K₀ + (k + 1) * (Ks + 1) + 1, fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  have hN : L ≤ L ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hb (ω) (hω : ω ∈ dom ω₀ L) : q ω + B ω ≤ L ^ (k + 1) :=
    (hk ω).trans (pow_le_pow hω.2 (by omega) (Nat.le_succ k))
  refine Has.subset ?_ (pow_add_pow_le h2 _ _) subset_rfl
  rw [pow_mul]
  generalize L ^ (k + 1) = N at *
  let t (ω m) : ℕ := s ω (Min.min m (q ω))
  have ht (ω m) : t ω (m + 1) = step' (t ω m, (ω, m)) := by
    dsimp only [t, step']
    split_ifs with hm
    · rw [min_eq_left hm.le, min_eq_left hm, hs ω m hm]
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
  have key (m) (hm : m ≤ N) :
      Has (fan ω₀) inp (dom ω₀ L) (L ^ K₀ + m * N ^ Ks) (bits fun ω => t ω m) := by
    induction m with
    | zero => simpa [t] using hK₀ ω₀ L hL
    | succ m ih =>
      have hm' : m ≤ N := by omega
      refine ((ih hm').subst (hKs (0, (ω₀, m)) N (max_le (max_le (hL.trans hN) hm') (by simp))) le_rfl
        (fun ω => (t ω m, (ω, m)))
        (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (max_le (hω.2.trans hN) hm')
          ((Nat.size_le.2 (hle ω _ (min_le_right _ _))).trans (by have := hb ω hω; omega))⟩)
        (by rintro _ (⟨_, ⟨g, hg, rfl⟩, rfl⟩ | ⟨j, rfl⟩); exacts [.inl hg, .inr ⟨j, rfl⟩])).subset
        (le_of_eq (by ring)) ?_
      rintro _ ⟨j, rfl⟩
      exact .inr ⟨_, ⟨j, rfl⟩, by simp only [ht]; rfl⟩
  refine (key N le_rfl).mono (le_of_eq (by ring)) ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, fun ω hω => by simp only [t, min_eq_right (show q ω ≤ N by have := hb ω hω; omega)]⟩

lemma Easy.sum_range (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) :
    Easy fun ω => ∑ j ∈ Finset.range (q ω), f ω j := by
  obtain ⟨K, hK⟩ := hf.1
  have hs : Tame (size (Ω := Ω)) := ⟨1, by simp⟩
  refine .loop (fun ω m => ∑ j ∈ Finset.range m, f ω j) (step := fun ω j s => s + f ω j) hq
    ((Easy.const 0).congr fun _ => (Finset.sum_range_zero _).symm)
    (fun hπ hv => hv.add (hf.weaken hπ)) (fun _ _ _ => Finset.sum_range_succ _ _)
    (hq.1.add ((hs.add hq.1).pow K)) fun ω m hm => ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ (size ω + q ω) ^ K) fun j hj => ?_).trans_lt ?_
  · rw [Finset.mem_range] at hj
    exact (Nat.size_le.1 ((hK (ω, j)).trans (Nat.pow_le_pow_left (max_le (by simp) (by dsimp; omega)) _))).le
  · rw [pow_add, Finset.card_range, smul_eq_mul]
    gcongr
    exact hm.trans_lt Nat.lt_two_pow_self

lemma Short.card_filter_range {P : Ω → ℕ → Prop} {d : ∀ ω, DecidablePred (P ω)} (hq : Short q)
    (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Short fun ω => (@Finset.filter _ (fun j => P ω j) (d ω) (Finset.range (q ω))).card :=
  .of_le ((Easy.sum_range (f := fun ω j => @_root_.ite _ (P ω j) (d ω j) 1 0) hq
      (.ite (d := fun x : Ω × ℕ => d x.1 x.2) hP (.const 1) (.const 0))).congr
      fun ω => (Finset.card_filter ..).symm)
    hq fun ω => (Finset.card_filter_le _ _).trans (by simp)

lemma Easy.sup_range (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) :
    Easy fun ω => (Finset.range (q ω)).sup (f ω) :=
  .loop (fun ω m => (Finset.range m).sup (f ω)) (step := fun ω j s => Max.max (f ω j) s) hq (.const 0)
    (fun hπ hv => (hf.weaken hπ).max hv) (fun ω j _ => by simp [Finset.range_add_one, max_comm])
    (Easy.sum_range hq hf).1 fun ω m hm => (Finset.sup_le fun j hj =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.range_mono hm hj)).trans_lt (Nat.lt_size_self _)

lemma Easy.mul (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω * b ω :=
  (Easy.sum_range (f := fun ω j => if (b ω).testBit j then a ω * 2 ^ j else 0) (.size hb)
    (.ite hb.bit ((ha.weaken .fst).mul_two_pow .idx) (.const 0))).congr fun ω => by
    conv_rhs => rw [← Nat.mod_eq_of_lt (Nat.lt_size_self (b ω))]
    induction (b ω).size with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]
      split <;> simp [*, mul_add]

lemma Easy.div (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / b ω := by
  have hlt (ω) : a ω / b ω < 2 ^ (a ω).size := (Nat.div_le_self _ _).trans_lt (Nat.lt_size_self _)
  refine (Easy.loop (fun ω j => a ω / b ω / 2 ^ ((a ω).size - j))
    (step := fun ω j v =>
      if 0 < b ω ∧ (2 * v + 1) * 2 ^ ((a ω).size - (j + 1)) * b ω ≤ a ω then 2 * v + 1 else 2 * v)
    (.size ha) ((Easy.const 0).congr fun ω => (Nat.div_eq_of_lt (hlt ω)).symm)
    (fun {Ω'} _ {π v} hπ hv => by
      have ha' := ha.weaken (Proj.fst.comp hπ)
      have hb' := hb.weaken (Proj.fst.comp hπ)
      have h2 := (Easy.const 2).mul hv
      have he : Short fun x => (a (π x).1).size - ((π x).2 + 1) :=
        .of_le ((Short.size ha').2.sub ((Short.idx.weaken hπ).2.add (.const 1))) (.size ha') (by simp)
      exact .ite (.binary And (.lt (.const 0) hb')
        (.le (((h2.add (.const 1)).mul_two_pow he).mul hb') ha')) (h2.add (.const 1)) h2)
    (fun ω j hj => ?_) ha.1 fun ω j _ => (Nat.div_le_self _ _).trans_lt (hlt ω)).congr (by simp)
  rcases (b ω).eq_zero_or_pos with h | h
  · simp [h]
  simp only [h, true_and, ← Nat.le_div_iff_mul_le h, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  rw [show (a ω).size - j = (a ω).size - (j + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize a ω / b ω / 2 ^ ((a ω).size - (j + 1)) = z
  split <;> omega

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

lemma IsPar.table (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) (K : ℕ) (hF : ∀ p a j, F p a j ≤ 2 ^ h p ^ K)
    (h0 : ∀ p a j, F p a j ≠ 0 → a < 2 ^ n p ∧ j ≤ h p ^ K) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => F (P ω) (a ω) (b ω) := by
  let π : (Ω × ℕ) × ℕ → Ω := Prod.fst ∘ Prod.fst
  have hπ : Proj π := Proj.fst.comp Proj.fst
  have hlookup : Test fun y : (Ω × ℕ) × ℕ =>
      (F (P (π y)) (a (π y) % 2 ^ n (P (π y))) y.2).testBit y.1.2 = true := by
    obtain ⟨Ka, hKa⟩ := (ha.weaken hπ).2
    refine ⟨Ka + 1, fun y₀ L hL => ?_⟩
    refine ((hKa y₀ L hL).gate
        (P := fun y => (F (P (π y)) (a (π y) % 2 ^ n (P (π y))) y.2).testBit y.1.2 = true)
        ((List.range (n (P (π y₀)))).map fun j y => (a (π y)).testBit j = true)
        (List.forall_mem_map.2 fun j _ => ⟨j, rfl⟩)
        (by simpa using (hP.weaken hπ).2.2 y₀) fun y hy y' hy' e => ?_).subset
      (pow_add_pow_le ((two_le_size y₀).trans hL) Ka 0) (by simp)
    simp only [List.forall_mem_map, List.mem_range] at e
    have hmod : a (π y) % 2 ^ n (P (π y₀)) = a (π y') % 2 ^ n (P (π y₀)) :=
      Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_mod_two_pow]; have := e j; grind
    dsimp only [π, Function.comp_def] at hmod ⊢
    rw [hP.1 _ _ hy.1.1.1, hP.1 _ _ hy'.1.1.1, hy.1.1.2, hy'.1.1.2, hy.1.2, hy'.1.2, hmod]
    exact id
  have hK := hP.short (fun p => h p ^ K) K fun _ => le_rfl
  have hlt : Test fun ω => a ω < 2 ^ n (P ω) :=
    (Test.exists_of_tame (P := fun ω j => j = (a ω).size ∧ j ≤ n (P ω))
      (.binary And (.eq Short.idx.2 ((Short.size ha).2.weaken .fst))
        (.fixed fun _ _ e => by rw [hP.1 _ _ e.1, e.2]))
      (ha.1.add (.const 1)) fun _ _ h => by omega).congr fun ω => by simp [Nat.size_le]
  refine .of_bits ((hlt.weaken .fst).binary And
      (Test.exists_le (P := fun x j => j = b x.1 ∧ (F (P x.1) (a x.1 % 2 ^ n (P x.1)) j).testBit x.2 = true)
        (hK.weaken .fst) (.binary And (.eq Short.idx.2 (hb.weaken hπ)) hlookup)))
    (hK.1.add (.const 1)) (fun ω k => ?_) fun ω k ⟨_, j, _, _, hk⟩ =>
      Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right one_lt_two).1
        ((Nat.ge_two_pow_of_testBit hk).trans (hF _ _ _)))
  refine ⟨fun hk => ?_, fun ⟨hlt, j, _, hj, hk⟩ => by rwa [hj, Nat.mod_eq_of_lt hlt] at hk⟩
  have ⟨ha', hb'⟩ := h0 (P ω) (a ω) (b ω) fun hz => by simp [hz] at hk
  exact ⟨ha', b ω, hb', rfl, by rwa [Nat.mod_eq_of_lt ha']⟩

lemma IsPar.call (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K (F p))
    (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => F (P ω) (a ω) (b ω) (c ω) := by
  have hq : Tame fun ω => size ω + (a ω).size + (b ω).size + (c ω).size :=
    ((Tame.add ⟨1, by simp⟩ ha.1).add hb.1).add hc.1
  have key (ω N) (hN : size ω + (a ω).size + (b ω).size + (c ω).size ≤ N) :
      h (P ω) ≤ N ∧ 2 ≤ N ∧ ∃ v : Fin 3 → Fin (2 ^ N), (v 0 : ℕ) = a ω ∧ (v 1 : ℕ) = b ω ∧ (v 2 : ℕ) = c ω :=
    ⟨(hP.2.1 ω).trans (by omega), (two_le_size ω).trans (by omega),
      ![⟨a ω, Nat.size_le.1 (by omega)⟩, ⟨b ω, Nat.size_le.1 (by omega)⟩, ⟨c ω, Nat.size_le.1 (by omega)⟩],
      rfl, rfl, rfl⟩
  refine .of_bits (T := fun x => (F (P x.1) (a x.1) (b x.1) (c x.1)).testBit x.2 = true) ?_
    (hq.pow K) (by simp) fun ω j e => (lt_size_of_testBit e).trans_le (Nat.size_le.2 ?_)
  · obtain ⟨k, hk⟩ := hq.weaken Proj.fst
    obtain ⟨A, hA⟩ := (ha.weaken .fst).2
    obtain ⟨B, hB⟩ := (hb.weaken .fst).2
    obtain ⟨C, hC⟩ := (hc.weaken .fst).2
    refine ⟨A + B + 1 + C + 1 + k * K + 1, fun x₀ L hL => ?_⟩
    have hL2 := (two_le_size x₀).trans hL
    choose! h1 h2 v e0 e1 e2 using fun (x : Ω × ℕ) (hx : size x ≤ L) =>
      key x.1 (L ^ k) ((hk x).trans (Nat.pow_le_pow_left hx k))
    obtain ⟨l, hl, hl', hm⟩ := (hF _ _ (h1 x₀ hL) (h2 x₀ hL)).2 x₀.2
    have H := (((hA x₀ L hL).union (hB x₀ L hL)).union (hC x₀ L hL)).mono le_rfl
      (B := {Q | ∃ i j, Q = fun x => (v x i : ℕ).testBit j = true}) (by
        rintro _ ⟨i, j, rfl⟩
        fin_cases i
        · exact ⟨_, .inl (.inl ⟨j, rfl⟩), fun x hx => by simp [e0 x hx.2]⟩
        · exact ⟨_, .inl (.inr ⟨j, rfl⟩), fun x hx => by simp [e1 x hx.2]⟩
        · exact ⟨_, .inr ⟨j, rfl⟩, fun x hx => by simp [e2 x hx.2]⟩)
    refine (H.subst (D' := Set.univ) (B := {fun v : Fin 3 → Fin (2 ^ L ^ k) =>
        (F (P x₀.1) (v 0) (v 1) (v 2)).testBit x₀.2 = true})
        ⟨l, hl, hl', by rintro _ rfl; exact ⟨_, hm, by simp⟩⟩
        (hP.2.2 x₀.1) v (by simp) (by rintro _ ⟨i, j, rfl⟩; exact .inr ⟨i, j, rfl⟩)).mono ?_ ?_
    · rw [← pow_mul]
      linarith [pow_add_pow_le hL2 A B, pow_add_pow_le hL2 (A + B + 1) C,
        pow_add_pow_le hL2 (A + B + 1 + C + 1) (k * K)]
    · rintro _ rfl
      exact ⟨_, .inr ⟨_, rfl, rfl⟩, fun x hx => by
        simp [e0 x hx.2, e1 x hx.2, e2 x hx.2, hP.1 _ _ hx.1.1, hx.1.2]⟩
  · obtain ⟨h1, h2, v, e0, e1, e2⟩ := key ω _ le_rfl
    simpa only [e0, e1, e2] using (hF _ _ h1 h2).1 v

lemma IsPar.call₂ (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) {K : ℕ}
    (hF : ∀ p, Fast (h p) (n p) K fun a b _ => F p a b) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => F (P ω) (a ω) (b ω) := hP.call _ hF ha hb hb
lemma IsPar.call₁ (hP : IsPar h n P) (F : I → ℕ → ℕ) {K : ℕ}
    (hF : ∀ p, Fast (h p) (n p) K fun a _ _ => F p a) (ha : Easy a) : Easy fun ω => F (P ω) (a ω) :=
  hP.call _ hF ha ha ha
lemma Test.of_toNat {u : Ω → Bool} (h : Easy fun ω => (u ω).toNat) : Test fun ω => u ω = true :=
  (Test.eq h (.const 1)).congr (by simp)

theorem eventually_fast (h n : I → ℕ) (hn : ∀ p, 2 ≤ n p) (F : I → ℕ → ℕ → ℕ → ℕ)
    (H : ∀ (Ω : Type) [Ctx Ω] (P : Ω → I) (a b c : Ω → ℕ), IsPar h n P → Easy a → Easy b → Easy c →
      Easy fun ω => F (P ω) (a ω) (b ω) (c ω)) : ∀ᶠ K in atTop, ∀ p, Fast (h p) (n p) K (F p) := by
  let Ω := I × (Fin 3 → ℕ)
  letI : Ctx Ω := ⟨fun x y => y.1 = x.1, fun x => n x.1,
    fun x => max (max (h x.1) 2) (Finset.univ.sup fun i => (x.2 i).size),
    {g | ∃ (i : Fin 3) (k : ℕ), g = fun x : Ω => (x.2 i).testBit k},
    fun x => hn x.1, fun _ => le_max_of_le_left (le_max_right _ _)⟩
  have hcoord (i : Fin 3) : Easy fun x : Ω => x.2 i :=
    .of_input (fun x => le_max_of_le_right (Finset.le_sup (f := fun j => (x.2 j).size) (Finset.mem_univ i)))
      fun k => ⟨i, k, rfl⟩
  obtain ⟨⟨k, hk⟩, K, hK⟩ := H Ω Prod.fst (·.2 0) (·.2 1) (·.2 2)
    ⟨fun _ _ e => e, fun _ => le_max_of_le_left (le_max_left _ _), fun _ => le_rfl⟩
    (hcoord 0) (hcoord 1) (hcoord 2)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop K] with K' h1 h2 p L hL hL2
  let φ (v : Fin 3 → Fin (2 ^ L)) : Ω := (p, fun i => (v i : ℕ))
  have hφ (v) : size (φ v) ≤ L := max_le (max_le hL hL2) (Finset.sup_le fun i _ => Nat.size_le.2 (v i).2)
  refine ⟨fun v => Nat.size_le.1 ((hk (φ v)).trans (pow_le_pow (hφ v) (by omega) h1)), fun j => ?_⟩
  let v₀ : Fin 3 → Fin (2 ^ L) := fun _ => ⟨0, Nat.two_pow_pos L⟩
  obtain ⟨l, hl, hl', e⟩ := (Has.empty (n := n p) (D := Set.univ)
    (inp := {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k})).subst
    (hK (φ v₀) L (hφ v₀)) le_rfl φ (fun v _ => ⟨rfl, hφ v⟩) (by rintro _ ⟨i, k, rfl⟩; exact .inl ⟨i, k, rfl⟩)
  obtain ⟨g, hg, e⟩ := e _ (.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨l, hl, hl'.trans (by simpa using Nat.pow_le_pow_right (by omega) h2), ?_⟩
  convert hg using 2 with v
  exact Bool.eq_iff_iff.2 (e v trivial).symm

/-! ### Automation tactic `easy` -/

lemma drop_fst {F : (Ω × ℕ → α) → Prop} {G : (Ω → α) → Prop} (w : ∀ {g : Ω → α}, G g → F fun x => g x.1)
    {f : Ω × ℕ → α} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : G fun ω => f (ω, 0)) : F f :=
  (congrArg F (funext fun x => e x.1 x.2)).mp (w H)

syntax "easy_hyp" : tactic
macro_rules | `(tactic| easy_hyp) => `(tactic| first
  | assumption | apply Fixed.snd | apply Short.idx
  | ((first | apply drop_fst (fun h => Easy.weaken h Proj.fst)
            | apply drop_fst (fun h => Short.weaken h Proj.fst)
            | apply drop_fst (fun h => Test.weaken h Proj.fst)
            | apply drop_fst (fun h => Fixed.weaken h Proj.fst)
            | apply drop_fst (fun h => IsPar.weaken h Proj.fst));
     (exact fun _ _ => rfl); (try dsimp only); easy_hyp)
  | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))

syntax "easy_fixed" : tactic
macro_rules | `(tactic| easy_fixed) => `(tactic| first
  | apply Fixed.const | easy_hyp | (apply Fixed.app <;> easy_fixed))

macro "easy_short" : tactic => `(tactic| first
  | apply Short.const | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub
  | apply Short.min | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card_filter_range)

macro "easy_step" : tactic => `(tactic| first
  | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow
  | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite
  | apply Easy.sum_range | apply Easy.sup_range | apply Easy.min | apply Easy.max | easy_short
  | apply Test.const | apply Test.binary And | apply Test.binary Or | apply Test.not | apply Test.binary Iff
  | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le
  | apply Test.exists_lt | apply Test.exists_le | apply Test.binary (· → ·) | apply Test.testBit
  | apply Test.decide | apply Test.ite | apply Test.test_bool_not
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
