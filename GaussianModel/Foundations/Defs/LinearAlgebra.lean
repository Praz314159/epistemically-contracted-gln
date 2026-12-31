import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed

noncomputable section
namespace GaussianFoundations
variable {ι κ μ α : Type} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Integer matrix from `ι` to `κ`, represented by its finitely supported rows. -/
def Mat (ι κ : Type) : Type := κ → ι →₀ ℤ

namespace Mat

instance : AddCommGroup (Mat ι κ) := inferInstanceAs (AddCommGroup (κ → ι →₀ ℤ))

def app (f : Mat ι κ) : (ι → M) →+ (κ → M) where
  toFun x k := Finsupp.linearCombination ℤ x (f k)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finsupp.linearCombination_apply, Finsupp.sum_add]

theorem app_natural (f : Mat ι κ) (g : M →+ N) (x : ι → M) (k : κ) :
    f.app (fun i => g (x i)) k = g (f.app x k) := by
  simp [app, Finsupp.linearCombination_apply, map_finsuppSum]

def of (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M)
    (_ : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (x : ι → M) (k : κ),
      F (fun i => g (x i)) k = g (F x k) := by intros; first | rfl | (simp [apply_ite]; done) | aesop) : Mat ι κ :=
  F fun i => Finsupp.single i 1

@[simp] theorem of_app (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M) (h) (x : ι → M) :
    (of @F @h).app x = F x := by
  ext k
  simpa [app, of] using (h (Finsupp.linearCombination ℤ x).toAddMonoidHom (fun i => Finsupp.single i 1) k).symm

def comp (g : Mat κ μ) (f : Mat ι κ) : Mat ι μ :=
  of (fun x => g.app (f.app x)) fun h x k => by simp only [← app_natural]

@[simp] theorem comp_app (g : Mat κ μ) (f : Mat ι κ) (x : ι → M) : (g.comp f).app x = g.app (f.app x) := of_app ..

def pull (e : κ → ι) : Mat ι κ := of fun x k => x (e k)

@[simp] theorem pull_app (e : κ → ι) (x : ι → M) : (pull e).app x = fun k => x (e k) := of_app ..

abbrev fst : Mat (ι ⊕ κ) ι := pull .inl
abbrev snd : Mat (ι ⊕ κ) κ := pull .inr

def pair (f : Mat ι κ) (g : Mat ι μ) : Mat ι (κ ⊕ μ) := Sum.elim f g

@[simp] theorem pair_app (f : Mat ι κ) (g : Mat ι μ) (x : ι → M) :
    (pair f g).app x = Sum.elim (f.app x) (g.app x) := by
  ext (k | k) <;> rfl

instance instOne : One (Mat ι ι) := ⟨pull id⟩

@[simp] theorem one_app (x : ι → M) : (1 : Mat ι ι).app x = x := pull_app id x
@[simp] theorem zero_app (x : ι → M) : (0 : Mat ι κ).app x = 0 := by
  ext; exact map_zero (Finsupp.linearCombination ℤ x)
@[simp] theorem add_app (f g : Mat ι κ) (x : ι → M) : (f + g).app x = f.app x + g.app x := by
  ext; exact map_add (Finsupp.linearCombination ℤ x) ..
@[simp] theorem neg_app (f : Mat ι κ) (x : ι → M) : (-f).app x = -f.app x := by
  ext; exact map_neg (Finsupp.linearCombination ℤ x) ..
@[simp] theorem sub_app (f g : Mat ι κ) (x : ι → M) : (f - g).app x = f.app x - g.app x := by
  ext; exact map_sub (Finsupp.linearCombination ℤ x) ..

abbrev inl : Mat ι (ι ⊕ κ) := pair 1 0
abbrev inr : Mat κ (ι ⊕ κ) := pair 0 1

def extend (e : ι → κ) : Mat ι κ :=
  of (fun x => Function.extend e x 0) fun g x k => by classical simp only [Function.extend_def]; split <;> simp

@[simp] theorem extend_app (e : ι → κ) (x : ι → M) : (extend e).app x = Function.extend e x 0 := of_app ..

end Mat

structure Lin where
  M : Type
  [group : AddCommGroup M]
  IsSub : ∀ {ι : Type}, AddSubgroup (ι → M) → Prop
  top {ι : Type} [Finite ι] : IsSub (⊤ : AddSubgroup (ι → M))
  inf {ι : Type} [Finite ι] {X Y : AddSubgroup (ι → M)} : IsSub X → IsSub Y → IsSub (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (ι → M)} : IsSub X → IsSub (X.map f.app)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (κ → M)} : IsSub X → IsSub (X.comap f.app)

attribute [instance] Lin.group

/-- Definable subspace of `ι → L.M` in a linear theory `L`. -/
def Lin.Sub (L : Lin) (ι : Type) : Type := { group : AddSubgroup (ι → L.M) // L.IsSub group }

namespace Lin.Sub
variable {L : Lin}

abbrev group (X : L.Sub ι) : AddSubgroup (ι → L.M) := X.1
abbrev isSub (X : L.Sub ι) : L.IsSub X.1 := X.2

instance : SetLike (L.Sub ι) (ι → L.M) where
  coe X := X.1
  coe_injective := fun _ _ h => Subtype.ext (SetLike.coe_injective h)

instance : PartialOrder (L.Sub ι) := .ofSetLike (L.Sub ι) (ι → L.M)

instance : AddSubgroupClass (L.Sub ι) (ι → L.M) where
  add_mem {X} := X.1.add_mem
  zero_mem X := X.1.zero_mem
  neg_mem {X} := X.1.neg_mem

@[ext] theorem ext {X Y : L.Sub ι} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := SetLike.ext h
@[simp] theorem mem_group {X : L.Sub ι} {x} : x ∈ X.group ↔ x ∈ X := .rfl
@[simp] theorem fun_zero_mem (X : L.Sub ι) : (fun _ => 0) ∈ X := zero_mem X

variable [Finite ι] [Finite κ] [Finite μ] [Finite α]

def map (f : Mat ι κ) (X : L.Sub ι) : L.Sub κ := ⟨X.1.map f.app, L.map f X.2⟩

def comap (f : Mat ι κ) (X : L.Sub κ) : L.Sub ι := ⟨X.1.comap f.app, L.comap f X.2⟩

@[simp] theorem mem_map {f : Mat ι κ} {X : L.Sub ι} {y} : y ∈ X.map f ↔ ∃ x ∈ X, f.app x = y := .rfl
@[simp] theorem mem_comap {f : Mat ι κ} {X : L.Sub κ} {x} : x ∈ X.comap f ↔ f.app x ∈ X := .rfl

private theorem sup_addSubgroup_eq_map (X Y : AddSubgroup (ι → M)) :
    X ⊔ Y = (X.comap Mat.fst.app ⊓ Y.comap Mat.snd.app).map (Mat.fst + Mat.snd).app := by
  ext x
  rw [AddSubgroup.mem_sup, AddSubgroup.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Sum.elim a b, ⟨?_, ?_⟩, ?_⟩
    · simpa [Mat.fst] using ha
    · simpa [Mat.snd] using hb
    · simp [Mat.fst, Mat.snd]
  · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
    exact ⟨Mat.fst.app z, hz₁, Mat.snd.app z, hz₂, (Mat.add_app _ _ z).symm⟩

instance : Lattice (L.Sub ι) where
  inf X Y := ⟨X.1 ⊓ Y.1, L.inf X.2 Y.2⟩
  sup X Y := ⟨X.1 ⊔ Y.1, by rw [sup_addSubgroup_eq_map]; exact L.map _ (L.inf (L.comap _ X.2) (L.comap _ Y.2))⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h h' _ hx := ⟨h hx, h' hx⟩
  le_sup_left X Y := le_sup_left (a := X.1)
  le_sup_right X Y := le_sup_right (a := X.1)
  sup_le X Y Z := sup_le (a := X.1) (b := Y.1) (c := Z.1)

instance : BoundedOrder (L.Sub ι) where
  top := ⟨⊤, L.top⟩
  bot := ⟨⊥, by convert L.map (0 : Mat ι ι) L.top; ext; simp [eq_comm]⟩
  le_top _ _ _ := trivial
  bot_le X := bot_le (a := X.1)

variable {X Y : L.Sub ι} {x : ι → L.M}

@[simp] theorem mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := .rfl
theorem mem_sup : x ∈ X ⊔ Y ↔ ∃ a ∈ X, ∃ b ∈ Y, a + b = x := AddSubgroup.mem_sup
@[simp] theorem mem_top : x ∈ (⊤ : L.Sub ι) := trivial
@[simp] theorem mem_bot : x ∈ (⊥ : L.Sub ι) ↔ x = 0 := .rfl

instance instIsModularLattice : IsModularLattice (L.Sub ι) :=
  ⟨fun {X} Y {Z} h => IsModularLattice.sup_inf_le_assoc_of_le (x := X.1) Y.1 (z := Z.1) h⟩

@[simp] theorem mem_finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} :
    x ∈ s.inf X ↔ ∀ a ∈ s, x ∈ X a := by
  induction s using Finset.cons_induction <;> simp [*]

def inter (X : α → L.Sub ι) : L.Sub ι := (@Finset.univ α (.ofFinite α)).inf X

@[simp] theorem mem_inter {X : α → L.Sub ι} : x ∈ inter X ↔ ∀ a, x ∈ X a := by simp [inter]

abbrev ker (f : Mat ι κ) : L.Sub ι := comap f ⊥

def reindex (e : ι ≃ κ) (X : L.Sub ι) : L.Sub κ := X.comap (.pull e)

def prod (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι ⊕ κ) := X.comap .fst ⊓ Y.comap .snd

def pi (X : α → L.Sub ι) : L.Sub (α × ι) := inter fun a => (X a).comap (.pull (a, ·))

def sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : L.Sub (Σ a, ι a) :=
  inter fun a => (X a).comap (.pull (⟨a, ·⟩))

def left (κ : Type) [Finite κ] (X : L.Sub ι) : L.Sub (ι × κ) := inter fun k => X.comap (.pull (·, k))

def right (ι : Type) [Finite ι] (Y : L.Sub κ) : L.Sub (ι × κ) := pi fun _ => Y

def pow (ι : Type) [Finite ι] (Q : L.Sub Unit) : L.Sub ι := inter fun i => Q.comap (.pull fun _ => i)

def tens (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι × κ) := X.left κ ⊓ Y.right ι

@[simp] theorem mem_reindex {e : ι ≃ κ} {x} : x ∈ X.reindex e ↔ (fun i => x (e i)) ∈ X := by simp [reindex]
@[simp] theorem mem_prod {Y : L.Sub κ} {x} : x ∈ X.prod Y ↔ (fun i => x (.inl i)) ∈ X ∧ (fun k => x (.inr k)) ∈ Y := by simp [prod]
@[simp] theorem mem_pi {X : α → L.Sub ι} {x} : x ∈ pi X ↔ ∀ a, (fun i => x (a, i)) ∈ X a := by simp [pi]
@[simp] theorem mem_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} {x} :
    x ∈ sigma X ↔ ∀ a, (fun i => x ⟨a, i⟩) ∈ X a := by simp [sigma]
@[simp] theorem mem_left {x} : x ∈ X.left κ ↔ ∀ k, (fun i => x (i, k)) ∈ X := by simp [left]
@[simp] theorem mem_right {x} : x ∈ X.right κ ↔ ∀ k, (fun i => x (k, i)) ∈ X := by simp [right]
@[simp] theorem mem_pow {Q : L.Sub Unit} : x ∈ Q.pow ι ↔ ∀ i, (fun _ => x i) ∈ Q := by simp [pow]
@[simp] theorem mem_tens {Y : L.Sub κ} {x} :
    x ∈ X.tens Y ↔ (∀ k, (fun i => x (i, k)) ∈ X) ∧ ∀ i, (fun k => x (i, k)) ∈ Y := by simp [tens]

theorem gc (f : Mat ι κ) : GaloisConnection (map (L := L) f) (comap f) := fun X Y =>
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h hx⟩
theorem map_le_iff {f : Mat ι κ} {Y : L.Sub κ} : X.map f ≤ Y ↔ X ≤ Y.comap f := gc f X Y
@[gcongr] theorem map_mono (f : Mat ι κ) (h : X ≤ Y) : X.map f ≤ Y.map f := (gc f).monotone_l h
@[gcongr] theorem comap_mono (f : Mat κ ι) (h : X ≤ Y) : X.comap f ≤ Y.comap f := (gc f).monotone_u h
theorem map_sup (f : Mat ι κ) (X Y : L.Sub ι) : (X ⊔ Y).map f = X.map f ⊔ Y.map f := (gc f).l_sup
theorem comap_inf (f : Mat κ ι) (X Y : L.Sub ι) : (X ⊓ Y).comap f = X.comap f ⊓ Y.comap f := rfl
@[simp] theorem map_bot (f : Mat ι κ) : (⊥ : L.Sub ι).map f = ⊥ := (gc f).l_bot
@[simp] theorem comap_top (f : Mat ι κ) : (⊤ : L.Sub κ).comap f = ⊤ := rfl
@[simp] theorem map_one (X : L.Sub ι) : X.map 1 = X := by ext; simp
@[simp] theorem comap_one (X : L.Sub ι) : X.comap 1 = X := by ext; simp
theorem map_map (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub ι) : (X.map f).map g = X.map (g.comp f) := by ext; simp
theorem comap_comap (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub μ) : (X.comap g).comap f = X.comap (g.comp f) := by ext; simp

theorem map_inf_comap (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : (X ⊓ Y.comap f).map f = X.map f ⊓ Y := by
  ext y; constructor
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩

theorem comap_map (f : Mat ι κ) (X : L.Sub ι) : (X.map f).comap f = X ⊔ ker f := by
  ext x
  rw [mem_comap, mem_map, mem_sup]
  constructor
  · rintro ⟨a, ha, hfa⟩
    refine ⟨a, ha, x - a, ?_, add_sub_cancel a x⟩
    simp [ker, map_sub, hfa]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hfb : f.app b = 0 := hb
    simp [map_add, hfb]

theorem sup_eq_map (X Y : L.Sub ι) : X ⊔ Y = (X.prod Y).map (.fst + .snd) :=
  ext fun x => SetLike.ext_iff.1 (sup_addSubgroup_eq_map X.1 Y.1) x

theorem reindex_eq_map (e : ι ≃ κ) (X : L.Sub ι) : X.reindex e = X.map (.pull e.symm) := by
  ext x; exact ⟨fun h => ⟨_, mem_reindex.1 h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩

end Lin.Sub

section RankLattice

class RankLattice (α : Type*) [Lattice α] [OrderBot α] where
  rk : α → ℝ
  rk_bot : rk ⊥ = 0
  rk_sup_add_inf (a b : α) : rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  rk_strictMono : StrictMono rk

export RankLattice (rk rk_bot rk_sup_add_inf rk_strictMono)
attribute [simp] rk_bot

variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c d : α}

@[gcongr] theorem rk_mono (h : a ≤ b) : rk a ≤ rk b := rk_strictMono.monotone h
@[simp] theorem rk_nonneg (a : α) : 0 ≤ rk a := by simpa using rk_mono (bot_le (a := a))
theorem eq_of_le_of_rk_le (h : a ≤ b) (h' : rk b ≤ rk a) : a = b := h.eq_of_not_lt fun l => (rk_strictMono l).not_ge h'
@[simp] theorem rk_eq_zero : rk a = 0 ↔ a = ⊥ := ⟨fun h => (eq_of_le_of_rk_le bot_le (by simp [h])).symm, fun h => by simp [h]⟩
theorem rk_sup_le (a b : α) : rk (a ⊔ b) ≤ rk a + rk b := by linarith [rk_sup_add_inf a b, rk_nonneg (a ⊓ b)]

def exc (a b : α) : ℝ := rk (a ⊔ b) - rk b

theorem excess_eq_rank_sub_rank_inf₂ (a b : α) : exc a b = rk a - rk (a ⊓ b) := by unfold exc; linarith [rk_sup_add_inf a b]
@[simp] theorem exc_nonneg (a b : α) : 0 ≤ exc a b := sub_nonneg.2 (rk_mono le_sup_right)
theorem excess_le_rk₂ (a b : α) : exc a b ≤ rk a := by simp [excess_eq_rank_sub_rank_inf₂]
theorem excess_of_ge₂ (h : b ≤ a) : exc a b = rk a - rk b := by simp [exc, h]
theorem excess_swap₂ (a b : α) : exc b a = exc a b + rk b - rk a := by simp [exc, sup_comm]
theorem rk_le_rk_add_excess (a b : α) : rk a ≤ rk b + exc a b := by linarith [excess_swap₂ a b, exc_nonneg b a]
@[simp] theorem excess_bot₂ (a : α) : exc a ⊥ = rk a := by simp [exc]
@[simp] theorem excess_self₃ (a : α) : exc a a = 0 := by simp [exc]

@[simp] theorem excess_eq_zero₂ : exc a b = 0 ↔ a ≤ b :=
  ⟨fun h => sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (sub_eq_zero.1 h).le).symm, fun h => by simp [exc, h]⟩

@[gcongr] theorem excess_mono₃ (h : a ≤ c) (h' : d ≤ b) : exc a b ≤ exc c d :=
  calc exc a b ≤ exc c b := by unfold exc; gcongr
    _ ≤ exc c d := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr

theorem excess_triangle₄ (a b c : α) : exc a c ≤ exc a b + exc b c := by
  have h₁ : rk (a ⊔ c) ≤ rk ((a ⊔ b) ⊔ (b ⊔ c)) :=
    rk_mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h₂ : rk b ≤ rk ((a ⊔ b) ⊓ (b ⊔ c)) :=
    rk_mono (le_inf le_sup_right le_sup_left)
  have h₃ : rk ((a ⊔ b) ⊔ (b ⊔ c)) + rk ((a ⊔ b) ⊓ (b ⊔ c)) = rk (a ⊔ b) + rk (b ⊔ c) :=
    rk_sup_add_inf (a ⊔ b) (b ⊔ c)
  unfold exc
  linarith

theorem excess_sup_right_le (a b c : α) : exc (a ⊔ c) (b ⊔ c) ≤ exc a b := by
  have hsup : (a ⊔ c) ⊔ (b ⊔ c) = a ⊔ (b ⊔ c) := by
    rw [sup_assoc, sup_left_comm c b c, sup_idem]
  calc exc (a ⊔ c) (b ⊔ c)
      = exc a (b ⊔ c) := by simp [exc, hsup]
    _ ≤ exc a b := excess_mono₃ le_rfl le_sup_left

theorem excess_inf_right_le (a b c : α) : exc (a ⊓ c) (b ⊓ c) ≤ exc a b := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  have hsup : rk ((a ⊓ c) ⊔ (a ⊓ b)) ≤ rk a :=
    rk_mono (sup_le inf_le_left inf_le_left)
  have hinf : rk ((a ⊓ c) ⊓ (a ⊓ b)) ≤ rk ((a ⊓ c) ⊓ (b ⊓ c)) :=
    rk_mono (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)))
  linarith [rk_sup_add_inf (a ⊓ c) (a ⊓ b)]

theorem excess_sup_sup (a b c d : α) : exc (a ⊔ b) (c ⊔ d) ≤ exc a c + exc b d :=
  (excess_triangle₄ _ (c ⊔ b) _).trans (add_le_add (excess_sup_right_le ..) (by simpa only [sup_comm c] using excess_sup_right_le b d c))

theorem excess_inf_inf (a b c d : α) : exc (a ⊓ b) (c ⊓ d) ≤ exc a c + exc b d :=
  (excess_triangle₄ _ (c ⊓ b) _).trans (add_le_add (excess_inf_right_le ..) (by simpa only [inf_comm c] using excess_inf_right_le b d c))

theorem excess_sup_le₂ (a b c : α) : exc (a ⊔ b) c ≤ exc a c + exc b c := by simpa using excess_sup_sup a b c c
theorem excess_inf_le₂ (a b c : α) : exc a (b ⊓ c) ≤ exc a b + exc a c := by simpa using excess_inf_inf a a b c

instance (priority := 50) RankLattice.metric : MetricSpace α where
  dist a b := exc a b + exc b a
  dist_self := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle a b c := by linarith [excess_triangle₄ a b c, excess_triangle₄ c b a]
  eq_of_dist_eq_zero {a b} h := by
    rw [add_eq_zero_iff_of_nonneg (by simp) (by simp), excess_eq_zero₂, excess_eq_zero₂] at h; exact h.1.antisymm h.2

theorem dist_eq_excess_add_excess (a b : α) : dist a b = exc a b + exc b a := rfl
theorem dist_eq_rk (a b : α) : dist a b = rk (a ⊔ b) - rk (a ⊓ b) := by
  rw [dist_eq_excess_add_excess, exc, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring
theorem dist_eq_two_mul_excess (a b : α) : dist a b = 2 * exc a b + rk b - rk a := by
  rw [dist_eq_excess_add_excess, excess_swap₂ a b]; ring
theorem dist_of_le (h : a ≤ b) : dist a b = rk b - rk a := by simp [dist_eq_rk, h]
theorem excess_le_dist₂ (a b : α) : exc a b ≤ dist a b := by simp [dist_eq_excess_add_excess]

theorem abs_rk_sub_le (a b : α) : |rk a - rk b| ≤ dist a b := by
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [excess_swap₂ a b, exc_nonneg a b, exc_nonneg b a]

theorem dist_sup_sup (a b c d : α) : dist (a ⊔ b) (c ⊔ d) ≤ dist a c + dist b d := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_sup_sup a b c d, excess_sup_sup c d a b]

theorem dist_inf_inf (a b c d : α) : dist (a ⊓ b) (c ⊓ d) ≤ dist a c + dist b d := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_inf_inf a b c d, excess_inf_inf c d a b]

theorem lipschitz_rk : LipschitzWith 1 (rk : α → ℝ) := .mk_one abs_rk_sub_le
@[fun_prop] theorem continuous_rk : Continuous (rk : α → ℝ) := lipschitz_rk.continuous

private theorem continuous_two {f : α → α → α} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) :
    Continuous fun p : α × α => f p.1 p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  calc dist (f p.1 p.2) (f q.1 q.2)
      ≤ dist p.1 q.1 + dist p.2 q.2 := h p.1 p.2 q.1 q.2
    _ ≤ dist p q + dist p q := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * dist p q := by ring

instance (priority := 50) instTopologicalLattice_gaussianModel : TopologicalLattice α where
  continuous_inf := continuous_two dist_inf_inf
  continuous_sup := continuous_two dist_sup_sup

@[fun_prop] theorem continuous_excess₃ {T : Type*} [TopologicalSpace T] {f g : T → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => exc (f t) (g t) := (continuous_rk.comp (hf.sup hg)).sub (continuous_rk.comp hg)

instance (priority := 50) instOrderClosedTopology_gaussianModel : OrderClosedTopology α :=
  ⟨by simpa using isClosed_eq (continuous_excess₃ (α := α) continuous_fst continuous_snd) (continuous_const (y := 0))⟩

end RankLattice

section Ranked
open Lin.Sub

class Ranked (L : Lin) where
  rank {ι : Type} [Finite ι] : L.Sub ι → ℝ
  rank_top : rank (⊤ : L.Sub Unit) = 1
  rank_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  rank_strictMono {ι : Type} [Finite ι] : StrictMono (rank (ι := ι))

variable {L : Lin} [Ranked L] [Finite ι] [Finite κ]

private theorem Ranked.rank_sup_add_inf (X Y : L.Sub ι) :
    Ranked.rank (X ⊔ Y) + Ranked.rank (X ⊓ Y) = Ranked.rank X + Ranked.rank Y := by
  have hbot : Ranked.rank (⊥ : L.Sub (ι ⊕ ι)) = 0 := by
    simpa using Ranked.rank_exact (L := L) (1 : Mat (ι ⊕ ι) (ι ⊕ ι)) ⊥
  let P : L.Sub (ι ⊕ ι) := X.prod Y
  let K : L.Sub (ι ⊕ ι) := P ⊓ ker (Mat.fst + Mat.snd)
  let Z : L.Sub (ι ⊕ ι) := P ⊓ ker Mat.fst
  have hK_ker : K ⊓ ker Mat.fst = ⊥ := by
    refine le_bot_iff.1 fun z ⟨⟨_, hsum⟩, hfst⟩ => ?_
    have hfst' : (fun i => z (.inl i)) = 0 := by simpa [ker, Mat.fst] using hfst
    have hsnd' : (fun i => z (.inr i)) = 0 := by
      have h : (fun i => z (.inl i)) + (fun i => z (.inr i)) = 0 := by
        simpa [ker, Mat.fst, Mat.snd] using hsum
      simpa [hfst'] using h
    funext s
    cases s with
    | inl i => exact congrFun hfst' i
    | inr i => exact congrFun hsnd' i
  have hK_map : K.map Mat.fst = X ⊓ Y := by
    ext a
    simp only [K, P, ker, mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.add_app, Mat.fst,
      Mat.snd, Mat.pull_app]
    constructor
    · rintro ⟨z, ⟨⟨hx, hy⟩, hsum⟩, rfl⟩
      refine ⟨hx, ?_⟩
      have hneg : (fun i => z (.inl i)) = -(fun i => z (.inr i)) :=
        eq_neg_of_add_eq_zero_left hsum
      rw [hneg]
      exact neg_mem hy
    · rintro ⟨hx, hy⟩
      refine ⟨Sum.elim a (-a), ⟨⟨hx, neg_mem hy⟩, ?_⟩, rfl⟩
      ext i
      simp
  have hP_map : P.map Mat.fst = X := by
    ext a
    simp only [P, mem_map, mem_prod, Mat.fst, Mat.pull_app]
    constructor
    · rintro ⟨z, ⟨hx, _⟩, rfl⟩
      exact hx
    · intro ha
      exact ⟨Sum.elim a 0, ⟨ha, zero_mem Y⟩, rfl⟩
  have hZ_ker : Z ⊓ ker Mat.snd = ⊥ := by
    refine le_bot_iff.1 fun z ⟨⟨_, hfst⟩, hsnd⟩ => ?_
    have hfst' : (fun i => z (.inl i)) = 0 := by simpa [ker, Mat.fst] using hfst
    have hsnd' : (fun i => z (.inr i)) = 0 := by simpa [ker, Mat.snd] using hsnd
    funext s
    cases s with
    | inl i => exact congrFun hfst' i
    | inr i => exact congrFun hsnd' i
  have hZ_map : Z.map Mat.snd = Y := by
    ext b
    simp only [Z, P, ker, mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.fst, Mat.snd,
      Mat.pull_app]
    constructor
    · rintro ⟨z, ⟨⟨_, hy⟩, _⟩, rfl⟩
      exact hy
    · intro hb
      exact ⟨Sum.elim 0 b, ⟨⟨zero_mem X, hb⟩, rfl⟩, rfl⟩
  have h1 := Ranked.rank_exact (L := L) (Mat.fst + Mat.snd) P
  have h2 := Ranked.rank_exact (L := L) Mat.fst K
  have h3 := Ranked.rank_exact (L := L) Mat.fst P
  have h4 := Ranked.rank_exact (L := L) Mat.snd Z
  rw [show P.map (Mat.fst + Mat.snd) = X ⊔ Y from (X.sup_eq_map Y).symm] at h1
  rw [hK_ker, hK_map, hbot] at h2
  rw [hP_map] at h3
  rw [hZ_ker, hZ_map, hbot] at h4
  linarith

instance Ranked.instRankLatticeSub : RankLattice (L.Sub ι) where
  rk := Ranked.rank
  rk_bot := by simpa using Ranked.rank_exact (1 : Mat ι ι) (⊥ : L.Sub ι)
  rk_strictMono := Ranked.rank_strictMono
  rk_sup_add_inf := Ranked.rank_sup_add_inf

theorem rk_exact (f : Mat ι κ) (X : L.Sub ι) : rk (X ⊓ ker f) + rk (X.map f) = rk X := Ranked.rank_exact f X
theorem rk_map_le (f : Mat ι κ) (X : L.Sub ι) : rk (X.map f) ≤ rk X := by linarith [rk_exact f X, rk_nonneg (X ⊓ ker f)]

theorem rk_map_eq {f : Mat ι κ} {X : L.Sub ι} (h : ∀ x ∈ X, f.app x = 0 → x = 0) : rk (X.map f) = rk X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this] using rk_exact f X

@[simp] theorem rk_prod (X : L.Sub ι) (Y : L.Sub κ) : rk (X.prod Y) = rk X + rk Y := by
  have hker : (X.prod Y) ⊓ ker Mat.snd = X.map Mat.inl := by
    ext z
    simp only [mem_inf, mem_prod, mem_comap, mem_bot, mem_map]
    constructor
    · rintro ⟨⟨hx, _⟩, hsnd⟩
      refine ⟨fun i => z (.inl i), hx, ?_⟩
      ext (i | k)
      · simp
      · simpa using (congrFun hsnd k).symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa using hx
      · simpa using zero_mem Y
      · ext k
        simp
  have hmap : (X.prod Y).map Mat.snd = Y := by
    ext y
    simp only [mem_map, mem_prod]
    constructor
    · rintro ⟨z, ⟨_, hy⟩, rfl⟩
      simpa using hy
    · intro hy
      refine ⟨Sum.elim 0 y, ⟨?_, ?_⟩, ?_⟩
      · simpa using zero_mem X
      · simpa using hy
      · ext k
        simp
  have hrx : rk (X.map (Mat.inl : Mat ι (ι ⊕ κ))) = rk X :=
    rk_map_eq fun x _ h => funext fun i => by simpa using congrFun h (.inl i)
  have hex := rk_exact (Mat.snd : Mat (ι ⊕ κ) κ) (X.prod Y)
  rw [hker, hmap, hrx] at hex
  exact hex.symm

@[simp] theorem rk_reindex (e : ι ≃ κ) (X : L.Sub ι) : rk (X.reindex e) = rk X := by
  rw [reindex_eq_map]; exact rk_map_eq fun x _ h => funext fun i => by simpa using congrFun h (e i)

@[simp] theorem rk_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) :
    rk (sigma X) = ∑ a, rk (X a) := by
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)),
      rk (sigma X) = ∑ a, rk (X a))
    ?_ ?_ ?_ α X
  · intro α β _ e ih ι _ X
    letI := Fintype.ofEquiv _ e.symm
    have hsigma : sigma X = (sigma fun a => X (e a)).reindex (Equiv.sigmaCongrLeft e) := by
      ext x
      simpa using e.surjective.forall (p := fun b => (fun i => x ⟨b, i⟩) ∈ X b)
    rw [hsigma, rk_reindex, ih, e.sum_comp fun b => rk (X b)]
  · intro ι _ X
    have hbot : sigma X = ⊥ := by
      ext x
      simp only [mem_sigma, mem_bot, IsEmpty.forall_iff, true_iff]
      funext ⟨a, _⟩
      exact a.elim
    simp [hbot]
  · intro α _ ih ι _ X
    let e : (ι none ⊕ Σ a, ι (some a)) ≃ Σ o, ι o :=
      { toFun := Sum.elim (fun i => ⟨none, i⟩) fun ⟨a, i⟩ => ⟨some a, i⟩
        invFun := fun ⟨o, i⟩ => match o, i with
          | none, i => .inl i
          | some a, i => .inr ⟨a, i⟩
        left_inv := by rintro (i | ⟨a, i⟩) <;> rfl
        right_inv := by rintro ⟨none | a, i⟩ <;> rfl }
    have hsigma : sigma X = ((X none).prod (sigma fun a => X (some a))).reindex e := by
      ext x
      simp [e, Option.forall]
    rw [hsigma, rk_reindex, rk_prod, ih, Fintype.sum_option]

@[simp] theorem rk_pi [Fintype α] (X : α → L.Sub ι) : rk (pi X) = ∑ a, rk (X a) := by
  rw [← rk_sigma, ← rk_reindex (Equiv.sigmaEquivProd α ι)]; congr 1; ext; simp

@[simp] theorem rk_right (X : L.Sub ι) : rk (X.right κ) = Nat.card κ * rk X := by
  have := Fintype.ofFinite κ; simp [right]

@[simp] theorem rk_left (X : L.Sub ι) : rk (X.left κ) = Nat.card κ * rk X := by
  rw [← rk_right, ← rk_reindex (Equiv.prodComm κ ι)]; congr 1; ext; simp

@[simp] theorem rk_pow (Q : L.Sub Unit) : rk (Q.pow ι) = Nat.card ι * rk Q := by
  rw [← rk_right, ← rk_reindex (Equiv.prodPUnit ι)]; congr 1; ext; simp

@[simp] theorem rk_top : rk (⊤ : L.Sub ι) = Nat.card ι := by
  rw [show (⊤ : L.Sub ι) = pow ι ⊤ by ext; simp, rk_pow, show rk (⊤ : L.Sub Unit) = 1 from Ranked.rank_top, mul_one]

theorem rk_le_card (X : L.Sub ι) : rk X ≤ Nat.card ι := by simpa using rk_mono (le_top (a := X))
theorem rk_le_one (X : L.Sub Unit) : rk X ≤ 1 := by simpa using rk_le_card X

theorem rk_comap (f : Mat ι κ) (Y : L.Sub κ) : rk (Y.comap f) = Nat.card ι - exc (map f ⊤) Y := by
  have htop : rk (ker (L := L) f) + rk (map f (⊤ : L.Sub ι)) = Nat.card ι := by
    simpa using rk_exact f (⊤ : L.Sub ι)
  have hcomap : rk (ker (L := L) f) + rk (map f (⊤ : L.Sub ι) ⊓ Y) = rk (Y.comap f) := by
    have hker : Y.comap f ⊓ ker f = ker f := inf_eq_right.2 (comap_mono f bot_le)
    have hmap : (Y.comap f).map f = map f (⊤ : L.Sub ι) ⊓ Y := by
      simpa using map_inf_comap f (⊤ : L.Sub ι) Y
    simpa [hker, hmap] using rk_exact f (Y.comap f)
  have hexc : exc (map f (⊤ : L.Sub ι)) Y = rk (map f (⊤ : L.Sub ι)) - rk (map f (⊤ : L.Sub ι) ⊓ Y) :=
    excess_eq_rank_sub_rank_inf₂ (map f (⊤ : L.Sub ι)) Y
  linarith

theorem excess_map_le₃ (f : Mat ι κ) (X Y : L.Sub ι) : exc (X.map f) (Y.map f) ≤ exc X Y := by
  have hsup : rk ((X ⊔ Y) ⊓ ker f) + rk ((X ⊔ Y).map f) = rk (X ⊔ Y) := rk_exact f (X ⊔ Y)
  have hY : rk (Y ⊓ ker f) + rk (Y.map f) = rk Y := rk_exact f Y
  have hker : rk (Y ⊓ ker f) ≤ rk ((X ⊔ Y) ⊓ ker f) :=
    rk_mono (inf_le_inf_right (ker f) le_sup_right)
  rw [exc, exc, ← Lin.Sub.map_sup]
  linarith

theorem excess_comap_le₄ (f : Mat ι κ) (X Y : L.Sub κ) : exc (X.comap f) (Y.comap f) ≤ exc X Y := by
  let R : L.Sub κ := (⊤ : L.Sub ι).map f
  have hrk : ∀ Z : L.Sub κ, rk (Z.comap f) = rk (ker f) + rk (Z ⊓ R) := fun Z => by
    have hker : Z.comap f ⊓ ker f = ker f := inf_eq_right.2 (comap_mono f bot_le)
    have hmap : (Z.comap f).map f = Z ⊓ R := by
      simpa [R, inf_comm] using map_inf_comap f (⊤ : L.Sub ι) Z
    have hex := rk_exact f (Z.comap f)
    rw [hker, hmap] at hex
    exact hex.symm
  have hinf : (X ⊓ R) ⊓ (Y ⊓ R) = (X ⊓ Y) ⊓ R := by
    rw [inf_assoc, inf_left_comm R Y R, inf_idem, ← inf_assoc]
  calc exc (X.comap f) (Y.comap f)
      = exc (X ⊓ R) (Y ⊓ R) := by
        rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← comap_inf,
          hrk X, hrk (X ⊓ Y), hinf]
        ring
    _ ≤ exc X Y := excess_inf_right_le X Y R

theorem dist_map_le (f : Mat ι κ) (X Y : L.Sub ι) : dist (X.map f) (Y.map f) ≤ dist X Y :=
  add_le_add (excess_map_le₃ ..) (excess_map_le₃ ..)
theorem dist_comap_le (f : Mat ι κ) (X Y : L.Sub κ) : dist (X.comap f) (Y.comap f) ≤ dist X Y :=
  add_le_add (excess_comap_le₄ ..) (excess_comap_le₄ ..)

@[fun_prop] theorem Lin.Sub.continuous_map (f : Mat ι κ) : Continuous (map (L := L) f) :=
  (LipschitzWith.mk_one (dist_map_le f)).continuous
@[fun_prop] theorem Lin.Sub.continuous_comap (f : Mat ι κ) : Continuous (comap (L := L) f) :=
  (LipschitzWith.mk_one (dist_comap_le f)).continuous

abbrev Complete (L : Lin) [Ranked L] : Prop := ∀ {ι : Type} [Finite ι], CompleteSpace (L.Sub ι)

end Ranked

section ClassAndMor
open Lin.Sub
variable {L L' L'' : Lin} [Finite ι] [Finite κ] [Finite α]

structure Class (L : Lin) where
  Mem : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop
  top {ι : Type} [Finite ι] : Mem (⊤ : L.Sub ι)
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : Mem X → Mem Y → Mem (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} : Mem X → Mem (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub κ} : Mem X → Mem (X.comap f)

instance : CoeFun (Class L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨@Class.Mem _⟩

namespace Class
variable (P : Class L) {X Y : L.Sub ι}

theorem bot : P (⊥ : L.Sub ι) := by convert P.map (f := (0 : Mat ι ι)) P.top; ext; simp [eq_comm]
attribute [simp] top bot
theorem prod {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.prod Y) := P.inf (P.comap h) (P.comap h')
theorem sup (h : P X) (h' : P Y) : P (X ⊔ Y) := X.sup_eq_map Y ▸ P.map (P.prod h h')
theorem finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : P (s.inf X) :=
  Finset.inf_induction P.top (fun _ h _ h' => P.inf h h') h
theorem finsetSup {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : P (s.sup X) :=
  Finset.sup_induction P.bot (fun _ h _ h' => P.sup h h') h
theorem inter {X : α → L.Sub ι} (h : ∀ a, P (X a)) : P (inter X) := P.finsetInf fun a _ => h a
theorem reindex {e : ι ≃ κ} (h : P X) : P (X.reindex e) := P.comap h
theorem pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : P (pi X) := P.inter fun a => P.comap (h a)
theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) : P (sigma X) := P.inter fun a => P.comap (h a)
theorem left (h : P X) : P (X.left κ) := P.inter fun _ => P.comap h
theorem right (h : P X) : P (X.right κ) := P.inter fun _ => P.comap h
theorem pow {Q : L.Sub Unit} (h : P Q) : P (Q.pow κ) := P.inter fun _ => P.comap h
theorem tens {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.tens Y) := P.inf (P.left h) (P.right h')

instance : Preorder (Class L) where
  le P Q := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)

def Closed [Ranked L] : Prop := ∀ (ι : Type) [Finite ι], IsClosed {X : L.Sub ι | P X}

end Class

macro "in_class" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap
  | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens
  | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro)
  | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))

/-- Exactness predicate on maps between subspace lattices: preservation of `map` and `comap`. -/
def Lin.IsHom {L L' : Lin} (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) : Prop :=
  (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f) ∧
  (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f)

/-- Rank-preservation predicate on maps between ranked subspace lattices. -/
def Lin.IsRk {L L' : Lin} [Ranked L] [Ranked L'] (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) : Prop :=
  ∀ {ι : Type} [Finite ι] (X : L.Sub ι), rk (F X) = rk X

/-- Unified morphism of linear theories parameterized by exactness `P` and rank-preservation `Q`. -/
structure Lin.Mor (L L' : Lin) (P Q : (∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) → Prop) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = ⊤
  map_bot {ι : Type} [Finite ι] : toFun (⊥ : L.Sub ι) = ⊥
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} :
    X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
  homProp : P toFun
  rkProp : Q toFun

abbrev Lax (L L' : Lin) := Lin.Mor L L' (fun _ => True) (fun _ => True)
abbrev Hom (L L' : Lin) := Lin.Mor L L' Lin.IsHom (fun _ => True)
abbrev Spec (L L' : Lin) [Ranked L] [Ranked L'] := Lin.Mor L L' (fun _ => True) Lin.IsRk
abbrev Emb (L L' : Lin) [Ranked L] [Ranked L'] := Lin.Mor L L' Lin.IsHom Lin.IsRk

instance {P Q} : CoeFun (Lin.Mor L L' P Q) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι :=
  ⟨@Lin.Mor.toFun _ _ _ _⟩

namespace Lin.Mor
variable {P Q P' Q' : (∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) → Prop} (φ : Lin.Mor L L' P Q) (X Y : L.Sub ι)
attribute [simp] map_top map_bot

abbrev toLax : Lax L L' := ⟨φ.toFun, φ.map_top, φ.map_bot, φ.le_comap, trivial, trivial⟩
abbrev toHom (φ : Lin.Mor L L' Lin.IsHom Q) : Hom L L' := ⟨φ.toFun, φ.map_top, φ.map_bot, φ.le_comap, φ.homProp, trivial⟩
abbrev toSpec [Ranked L] [Ranked L'] (φ : Lin.Mor L L' P Lin.IsRk) : Spec L L' :=
  ⟨φ.toFun, φ.map_top, φ.map_bot, φ.le_comap, trivial, φ.rkProp⟩
abbrev withRk [Ranked L] [Ranked L'] (φ : Lin.Mor L L' P Q) (hrk : Lin.IsRk φ.toFun) : Lin.Mor L L' P Lin.IsRk :=
  ⟨φ.toFun, φ.map_top, φ.map_bot, φ.le_comap, φ.homProp, hrk⟩

@[gcongr] theorem mono {X Y : L.Sub ι} (h : X ≤ Y) : φ X ≤ φ Y := by
  simpa using φ.le_comap (f := 1) (X := X) (Y := Y) (by simpa using h)
theorem map_le (f : Mat ι κ) : (φ X).map f ≤ φ (X.map f) := map_le_iff.2 (φ.le_comap (map_le_iff.1 le_rfl))
theorem comap_le (f : Mat κ ι) : φ (X.comap f) ≤ (φ X).comap f := φ.le_comap le_rfl
theorem inf_le : φ (X ⊓ Y) ≤ φ X ⊓ φ Y := le_inf (φ.mono inf_le_left) (φ.mono inf_le_right)
theorem sup_le : φ X ⊔ φ Y ≤ φ (X ⊔ Y) := _root_.sup_le (φ.mono le_sup_left) (φ.mono le_sup_right)

@[simp] theorem map_reindex (e : ι ≃ κ) : φ (X.reindex e) = (φ X).reindex e :=
  le_antisymm (φ.comap_le ..) (by simp only [reindex_eq_map]; exact φ.map_le ..)

@[simp] theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) :
    φ (sigma X) = sigma fun a => φ (X a) := by
  apply le_antisymm
  · intro z hz
    rw [mem_sigma]
    intro a
    have hle : sigma X ≤ (X a).comap (.pull (Sigma.mk a)) := fun x hx => by
      simpa using mem_sigma.1 hx a
    simpa using φ.le_comap hle hz
  · letI : Fintype α := Fintype.ofFinite α
    intro z hz
    rw [mem_sigma] at hz
    have hmem : ∀ a : α, (Mat.extend (Sigma.mk a)).app (fun i => z ⟨a, i⟩) ∈ φ (sigma X) := by
      intro a
      have hmap_le : (X a).map (.extend (Sigma.mk a)) ≤ sigma X := by
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_sigma]
        intro b
        by_cases hba : b = a
        · subst hba
          have hfun : (fun i => (Mat.extend (Sigma.mk b)).app x ⟨b, i⟩) = x := by
            funext i
            simp [Mat.extend_app, sigma_mk_injective.extend_apply]
          rw [hfun]
          exact hx
        · have hfun : (fun i => (Mat.extend (Sigma.mk a)).app x ⟨b, i⟩) = 0 := by
            funext i
            have hnot : ¬ ∃ j : ι a, (⟨a, j⟩ : Σ c, ι c) = ⟨b, i⟩ := by
              rintro ⟨j, hj⟩
              exact hba (congrArg Sigma.fst hj).symm
            simp [Mat.extend_app, Function.extend_apply' _ _ _ hnot]
          rw [hfun]
          exact zero_mem (X b)
      have hstep : (φ (X a)).map (.extend (Sigma.mk a)) ≤ φ (sigma X) :=
        (φ.map_le (X a) (.extend (Sigma.mk a))).trans (φ.mono hmap_le)
      exact hstep ⟨fun i => z ⟨a, i⟩, hz a, rfl⟩
    have hsum : (∑ a : α, (Mat.extend (Sigma.mk a)).app (fun i => z ⟨a, i⟩)) = z := by
      funext ⟨b, i⟩
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp [Mat.extend_app, sigma_mk_injective.extend_apply]
      · intro a _ hab
        have hnot : ¬ ∃ j : ι a, (⟨a, j⟩ : Σ c, ι c) = ⟨b, i⟩ := by
          rintro ⟨j, hj⟩
          exact hab (congrArg Sigma.fst hj)
        simp [Mat.extend_app, Function.extend_apply' _ _ _ hnot]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    rw [← hsum]
    exact sum_mem fun a _ => hmem a

@[simp] theorem map_pi (X : α → L.Sub ι) : φ (pi X) = pi fun a => φ (X a) := by
  have e (L : Lin) (X : α → L.Sub ι) : pi X = (sigma fun a => X a).reindex (Equiv.sigmaEquivProd α ι) := by ext; simp
  rw [e, e, map_reindex, map_sigma]

@[simp] theorem map_right : φ (X.right κ) = (φ X).right κ := φ.map_pi _

@[simp] theorem map_left : φ (X.left κ) = (φ X).left κ := by
  have e (L : Lin) (X : L.Sub ι) : X.left κ = (X.right κ).reindex (Equiv.prodComm κ ι) := by ext; simp
  rw [e, e, map_reindex, map_right]

@[simp] theorem map_pow (Q : L.Sub Unit) : φ (Q.pow κ) = (φ Q).pow κ := by
  have e (L : Lin) (Q : L.Sub Unit) : Q.pow κ = (Q.right κ).reindex (Equiv.prodPUnit κ) := by ext; simp
  rw [e, e, map_reindex, map_right]

@[simp] theorem map_prod (Y : L.Sub κ) : φ (X.prod Y) = (φ X).prod (φ Y) := by
  have prod_eq_sup : ∀ {M : Lin} (A : M.Sub ι) (B : M.Sub κ),
      A.prod B = A.map Mat.inl ⊔ B.map Mat.inr := by
    intro M A B
    ext z
    rw [mem_prod, mem_sup]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨Mat.inl.app (fun i => z (.inl i)), ⟨_, hA, rfl⟩,
        Mat.inr.app (fun k => z (.inr k)), ⟨_, hB, rfl⟩, ?_⟩
      ext (i | k) <;> simp
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨by simpa using ha, by simpa using hb⟩
  refine le_antisymm ?_ ?_
  · exact le_inf (φ.le_comap inf_le_left) (φ.le_comap inf_le_right)
  · rw [prod_eq_sup (φ X) (φ Y), prod_eq_sup X Y]
    exact _root_.sup_le
      ((φ.map_le X Mat.inl).trans (φ.mono le_sup_left))
      ((φ.map_le Y Mat.inr).trans (φ.mono le_sup_right))

@[simp] theorem map_map (φ : Lin.Mor L L' Lin.IsHom Q) (f : Mat ι κ) (X : L.Sub ι) : φ (X.map f) = (φ X).map f := φ.homProp.1 f X
@[simp] theorem map_comap (φ : Lin.Mor L L' Lin.IsHom Q) (f : Mat ι κ) (X : L.Sub κ) : φ (X.comap f) = (φ X).comap f := φ.homProp.2 f X

def mk' (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι)
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), F (X ⊓ Y) = F X ⊓ F Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f) : Hom L L' where
  toFun := F
  map_top {ι} _ := (comap (0 : Mat ι ι) ⊤).trans (by ext; simp)
  map_bot {ι} _ := by rw [← Lin.Sub.map_bot (0 : Mat ι ι), map]; exact le_bot_iff.1 (map_le_iff.2 fun x _ => by simp)
  le_comap h := by rw [← comap, ← inf_eq_left, ← inf, inf_eq_left.2 h]
  homProp := ⟨map, comap⟩
  rkProp := trivial

@[simp] theorem map_sup (φ : Lin.Mor L L' Lin.IsHom Q) : φ (X ⊔ Y) = φ X ⊔ φ Y := by simp [Lin.Sub.sup_eq_map]
@[simp] theorem map_inf (φ : Lin.Mor L L' Lin.IsHom Q) : φ (X ⊓ Y) = φ X ⊓ φ Y := by
  let inl : Mat ι (ι ⊕ ι) := Mat.inl
  let inr : Mat ι (ι ⊕ ι) := Mat.inr
  let diag : Mat ι (ι ⊕ ι) := Mat.pair 1 1
  have hinf : ∀ {K : Lin} (A B : K.Sub ι), A ⊓ B = (A.map inl ⊔ B.map inr).comap diag := by
    intro K A B
    ext x
    simp only [mem_inf, mem_comap, mem_sup, mem_map]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨inl.app x, ⟨x, hx, rfl⟩, inr.app x, ⟨x, hy, rfl⟩, ?_⟩
      ext (i | i) <;> simp [inl, inr, diag]
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
      have ha' : a = x := funext fun i => by simpa [inl, inr, diag] using congrFun h (.inl i)
      have hb' : b = x := funext fun i => by simpa [inl, inr, diag] using congrFun h (.inr i)
      exact ⟨ha' ▸ ha, hb' ▸ hb⟩
  refine le_antisymm (φ.inf_le X Y) ?_
  calc φ X ⊓ φ Y
      = ((φ X).map inl ⊔ (φ Y).map inr).comap diag := hinf (φ X) (φ Y)
    _ = (φ (X.map inl) ⊔ φ (Y.map inr)).comap diag := by rw [φ.map_map, φ.map_map]
    _ ≤ (φ (X.map inl ⊔ Y.map inr)).comap diag := comap_mono diag (φ.sup_le _ _)
    _ = φ ((X.map inl ⊔ Y.map inr).comap diag) := (φ.map_comap diag _).symm
    _ = φ (X ⊓ Y) := by rw [← hinf X Y]
@[simp] theorem map_finsetInf (φ : Lin.Mor L L' Lin.IsHom Q) {β : Type*} (s : Finset β) (X : β → L.Sub ι) :
    φ (s.inf X) = s.inf fun a => φ (X a) := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem map_finsetSup (φ : Lin.Mor L L' Lin.IsHom Q) {β : Type*} (s : Finset β) (X : β → L.Sub ι) :
    φ (s.sup X) = s.sup fun a => φ (X a) := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem map_inter (φ : Lin.Mor L L' Lin.IsHom Q) (X : α → L.Sub ι) :
    φ (inter X) = inter fun a => φ (X a) := φ.map_finsetInf ..

@[simp] theorem rk_eq [Ranked L] [Ranked L'] (φ : Lin.Mor L L' P Lin.IsRk) (X : L.Sub ι) : rk (φ X) = rk X := φ.rkProp X

theorem excess_spec_le [Ranked L] [Ranked L'] (φ : Lin.Mor L L' P Lin.IsRk) (X Y : L.Sub ι) :
    exc (φ X) (φ Y) ≤ exc X Y := by
  simpa [exc] using rk_mono (φ.sup_le X Y)

theorem dist_le [Ranked L] [Ranked L'] (φ : Lin.Mor L L' P Lin.IsRk) (X Y : L.Sub ι) :
    dist (φ X) (φ Y) ≤ dist X Y := add_le_add (φ.excess_spec_le ..) (φ.excess_spec_le ..)

@[fun_prop] theorem continuous [Ranked L] [Ranked L'] (φ : Lin.Mor L L' P Lin.IsRk) :
    Continuous fun X : L.Sub ι => φ X := (LipschitzWith.mk_one φ.dist_le).continuous

@[simp] theorem excess_hom_eq [Ranked L] [Ranked L'] (φ : Emb L L') (X Y : L.Sub ι) :
    exc (φ X) (φ Y) = exc X Y := by simp only [exc, ← φ.map_sup, rk_eq]

@[simp] theorem dist_eq [Ranked L] [Ranked L'] (φ : Emb L L') (X Y : L.Sub ι) :
    dist (φ X) (φ Y) = dist X Y := by simp [dist_eq_excess_add_excess]

@[simp] theorem le_iff [Ranked L] [Ranked L'] (φ : Emb L L') {X Y : L.Sub ι} :
    φ X ≤ φ Y ↔ X ≤ Y := by simp only [← excess_eq_zero₂, φ.excess_hom_eq]

@[simp] theorem eq_iff [Ranked L] [Ranked L'] (φ : Emb L L') {X Y : L.Sub ι} :
    φ X = φ Y ↔ X = Y := (Isometry.of_dist_eq φ.dist_eq).injective.eq_iff

abbrev id (L : Lin) {P Q : (∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι) → Prop}
    (hp : P fun {_} _ X => X := by first | exact trivial | exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (hq : Q fun {_} _ X => X := by first | exact trivial | exact fun _ => rfl) : Lin.Mor L L P Q :=
  ⟨fun X => X, rfl, rfl, fun h => h, hp, hq⟩

abbrev comp {P₁ Q₁} {P₂ Q₂} {P Q} (ψ : Lin.Mor L' L'' P₂ Q₂) (φ : Lin.Mor L L' P₁ Q₁)
    (hp : P fun {_} _ X => ψ (φ X) := by
      first | exact trivial
            | exact ⟨fun f X => by simp, fun f X => by simp⟩)
    (hq : Q fun {_} _ X => ψ (φ X) := by
      first | exact trivial
            | exact fun X => by simp) : Lin.Mor L L'' P Q :=
  ⟨fun X => ψ (φ X), by simp, by simp, fun h => ψ.le_comap (φ.le_comap h), hp, hq⟩

end Lin.Mor

instance {P Q} : CoeOut (Lin.Mor L L' P Q) (Lax L L') := ⟨Lin.Mor.toLax⟩
instance {Q} : CoeOut (Lin.Mor L L' Lin.IsHom Q) (Hom L L') := ⟨Lin.Mor.toHom⟩
instance [Ranked L] [Ranked L'] {P} : CoeOut (Lin.Mor L L' P Lin.IsRk) (Spec L L') := ⟨Lin.Mor.toSpec⟩

end ClassAndMor
end GaussianFoundations
