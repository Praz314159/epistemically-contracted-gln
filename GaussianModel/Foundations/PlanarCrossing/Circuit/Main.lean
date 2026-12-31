import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements
import GaussianModel.Foundations.PlanarCrossing.Compression.FrameSums

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Circ

/-! ### Circuits to plane networks and counted tile sets -/

lemma fast_plane {h n K L b : ℕ} {ok : ℕ → ℕ → ℕ → Prop} (H : Fast h n K fun X a f => if ok X a f then 1 else 0)
    (hh : h ≤ L) (h2 : 2 ≤ L) (hb : 1 ≤ b) (hL : b ≤ L) (hX : ∀ X a f, ok X a f → X < 2 ^ b) :
    ∃ F, Plane (2 ^ (n + 3)) (4 * (4 * L + L ^ K + 2) ^ 2) b F ∧ ∀ x : ℕ → Bool,
      F ((List.range b).map fun k => (x k).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if ok (Nat.ofBits fun k : Fin b => x k) a f then 1 else 0 := by
  sorry

def single (b : ℕ) : Box ℕ where
  Edge := Empty
  Tile := Unit
  ports _ := (List.range b).map fun l => (.inl l, true)
  legs := by simp

lemma single_props {b : ℕ} (hb : 1 ≤ b) :
    (single b).Good (List.range b) 1 ∧ (single b).Tight id b ∧
    ∀ {A : Type} [CommSemiring A] (F : (single b).Tile → List ℕ → A) (x : ℕ → Bool),
      (single b).contraction 2 F b x = F () ((List.range b).map fun k => (x k).toNat) := by
  sorry

lemma kit_of_planes (hD : DrawClaim) {Tag : Type} [Fintype Tag] (cnt : Tag → Counter) {N : Tag → List ℕ → ℕ}
    {h w r n m k : ℕ} (hb : 1 ≤ numLegs h w) (hm : 2 ≤ m) (hN : ∀ τ, Plane m k (numLegs h w) (N τ)) (hk : k ≤ 2 ^ r)
    (hn : Fintype.card Tag * k * m ^ 3 ≤ 2 ^ n) (h0 : ∀ τ, 0 ≤ cnt τ) (h1 : ∀ τ j, cnt τ j ≤ 2 ^ r)
    (h2 : ∀ τ j, r ≤ j → cnt τ j = 0) : ∃ P : CountedTileSet, P.Fits (numLegs h w) r n ∧ ∀ x, P.value h w x =
      ∑ y : Setting h w, ∏ i, ∑ τ,
        N τ ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) * weight (cnt τ) := by
  sorry

/-! ### Frame encoding of a `Machine` -/

def NodeOk (M : Machine) (h w w' : ℕ) (half : Bool) (X a f : ℕ) : Prop :=
  (∀ r < h, ∀ p < w', (X.testBit (h ^ 3 + 2 * w' * r + p) = true ↔ if p < w then a.testBit p = true else f = 1)) ∧
  (X.testBit (h ^ 3 + 2 * w' * 0 + (2 * w' - 1 - w)) = true ↔ f = 1) ∧
  if f = 1 then half = true ∧ a = 0 else
    M.ok (X % 2 ^ h ^ 3) a (∑ r ∈ range h,
      (∑ p ∈ range w, 2 ^ p * (X.testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r)) = true

def expo (M : Machine) (h X a f : ℕ) : ℕ :=
  if f = 1 then if X % 2 ^ h ^ 3 % 2 ^ h = 0 then 1 else 0 else M.share a

def parity (M : Machine) (a f : ℕ) : ℕ := if f = 1 then 0 else M.sign a % 2

def nodeWeight (M : Machine) (h w w' : ℕ) (half : Bool) (X a f : ℕ) : ℝ :=
  if NodeOk M h w w' half X a f then (-1) ^ parity M a f * 2⁻¹ ^ expo M h X a f else 0

lemma sum_nodeWeight {M : Machine} {h w w' : ℕ} {half : Bool} {x : ℕ → ℕ} (hh : 1 ≤ h) (hw : w < w') :
    ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len),
      nodeWeight M h w w' half (Nat.ofBits fun k : Fin (numLegs h w') => nodeBits x y i k) a f =
      M.value h w x + half.toNat / 2 := by
  sorry

/-! ### Main machine-to-tile-set theorem -/

def Accepts (M : Machine) (h w w' : ℕ) (half : Bool) (e s X a f : ℕ) : Prop :=
  X < 2 ^ numLegs h w' ∧ expo M h X a f = e ∧ parity M a f = s ∧ f ∈ range 2 ∧ a ∈ range (2 ^ M.len) ∧
    NodeOk M h w w' half X a f

private abbrev Node (K : ℕ) :=
  { p : (Fin 6 → ℕ) × Machine × Bool //
    2 ≤ p.1 1 ∧ p.2.1.Fits (p.1 0) (p.1 1) K ∧ ∀ i : Fin 4, p.1 ⟨i + 2, by omega⟩ ≤ p.1 0 ^ K }

private lemma fast_accepts (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Node K,
    Fast (p.1.1 0) (p.1.1 1) K' fun X a f =>
      if Accepts p.1.2.1 (p.1.1 0) (p.1.1 2) (p.1.1 3) p.1.2.2 (p.1.1 4) (p.1.1 5) X a f then 1 else 0 :=
  eventually_fast (I := Node K) (·.1.1 0) (·.1.1 1) (·.2.1) _ fun Ω _ P X a f hP hX ha hf => by
    have := hP.short (·.1.1 2) K (fun p => p.2.2.2 0)
    have := hP.short (·.1.1 3) K (fun p => p.2.2.2 1)
    have := hP.short (·.1.1 4) K (fun p => p.2.2.2 2)
    have := hP.short (·.1.1 5) K (fun p => p.2.2.2 3)
    have := hP.short (·.1.2.1.len) K (·.2.2.1.guess.len_le)
    have := hP.call₁ (·.1.2.1.sign) (·.2.2.1.guess.sign) ha
    have := hP.call₁ (·.1.2.1.share) (·.2.2.1.guess.share) ha
    have ok {u z : Ω → ℕ} (hu : Easy u) (hz : Easy z) : Test fun ω => (P ω).1.2.1.ok (u ω) (a ω) (z ω) = true :=
      .of_toNat (hP.call _ (·.2.2.1.ok) hu ha hz)
    refine .ite ?_ (.const 1) (.const 0)
    simp only [Accepts, numLegs, expo, parity, NodeOk, mem_range]
    easy [ok]

def tagCounter (e s : ℕ) : Counter := fun j => if j = 0 then e else if j = 1 then s else 0

lemma sum_accepts {M : Machine} {h w w' T L X : ℕ} {half} (hT : 1 ≤ T) (hs : ∀ a, M.share a ≤ T) (h1 : 1 ≤ L)
    (hL : M.len ≤ L) (hX : X < 2 ^ numLegs h w') : ∑ τ : Fin (T + 1) × Fin 2,
      (∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 : ℕ) *
        weight (tagCounter τ.1 τ.2) = ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f := by
  sorry

theorem machineClaim (hD : DrawClaim) : MachineClaim := by
  sorry

end GaussianFoundations.Seed.Circ
