import GaussianModel.Foundations.Defs.LinearAlgebra

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def Lin.Mor.Surjective {P Q} (φ : Lin.Mor L L' P Q) : Prop := ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), ∃ X, φ X = Y

theorem Lin.Mor.Surjective.comp {P₁ Q₁ P₂ Q₂ P Q} {ψ : Lin.Mor L' L'' P₂ Q₂} {φ : Lin.Mor L L' P₁ Q₁}
    (hp) (hq) (hψ : ψ.Surjective) (hφ : φ.Surjective) : (ψ.comp (P := P) (Q := Q) φ hp hq).Surjective := by
  intro ι _ Z; obtain ⟨Y, rfl⟩ := hψ Z; obtain ⟨X, rfl⟩ := hφ Y; exact ⟨X, rfl⟩

theorem Lin.Mor.exists_lax (φ : Hom L L') (hφ : φ.Surjective) (ψ : Lax L L'')
    (h : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y → ψ X ≤ ψ Y) :
    ∃ χ : Lax L' L'', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X := by
  obtain ⟨F, e⟩ : ∃ F : ∀ {ι : Type} [Finite ι], L'.Sub ι → L''.Sub ι, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), F (φ X) = ψ X :=
    ⟨fun Y => ψ (hφ Y).choose, fun X => (h _ _ (hφ _).choose_spec.le).antisymm (h _ _ (hφ _).choose_spec.ge)⟩
  refine ⟨⟨F, by simpa using fun {ι} [Finite ι] => e (ι := ι) ⊤, by simpa using fun {ι} [Finite ι] => e (ι := ι) ⊥, ?_, trivial, trivial⟩, e⟩
  intro ι κ _ _ f X Y l
  obtain ⟨X, rfl⟩ := hφ X; obtain ⟨Y, rfl⟩ := hφ Y
  rw [e, e]; exact (h _ _ (by simpa using l)).trans (ψ.comap_le Y f)

theorem Lin.Mor.exists_hom (φ : Hom L L') (hφ : φ.Surjective) (ψ : Hom L L'')
    (h : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y → ψ X ≤ ψ Y) :
    ∃ χ : Hom L' L'', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X := by
  obtain ⟨χ, e⟩ := φ.exists_lax hφ ψ.toLax h
  refine ⟨⟨χ.toFun, χ.map_top, χ.map_bot, χ.le_comap, ⟨fun f X => ?_, fun f X => ?_⟩, trivial⟩, e⟩ <;> obtain ⟨X, rfl⟩ := hφ X
  · dsimp only; rw [← φ.map_map, e, e]; exact ψ.map_map f X
  · dsimp only; rw [← φ.map_comap, e, e]; exact ψ.map_comap f X

theorem Lin.exists_image {M : Type} [AddCommGroup M] (F : ∀ {ι : Type} [Finite ι], L.Sub ι → AddSubgroup (ι → M))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), F (X ⊓ Y) = F X ⊓ F Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f.app)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f.app) :
    ∃ (L' : Lin) (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y ↔ F X ≤ F Y := by
  let L' : Lin :=
    { M, IsSub := fun {ι} A => ∃ (_ : Finite ι) (X : L.Sub ι), F X = A
      top := fun {ι} _ => ⟨‹_›, _, (comap (0 : Mat ι ι) ⊤).trans (by ext; simp)⟩
      inf := by rintro ι _ _ _ ⟨_, X, rfl⟩ ⟨_, Y, rfl⟩; exact ⟨_, _, inf X Y⟩
      map := by rintro ι κ _ _ f _ ⟨_, X, rfl⟩; exact ⟨_, _, map f X⟩
      comap := by rintro ι κ _ _ f _ ⟨_, X, rfl⟩; exact ⟨_, _, comap f X⟩ }
  refine ⟨L', .mk' (fun X => ⟨F X, _, X, rfl⟩) (fun X Y => ext (AddSubgroup.ext_iff.1 (inf X Y)))
    (fun f X => ext (AddSubgroup.ext_iff.1 (map f X))) (fun f X => ext (AddSubgroup.ext_iff.1 (comap f X))), ?_, fun _ _ => .rfl⟩
  rintro ι _ ⟨_, _, X, rfl⟩; exact ⟨X, rfl⟩

section Module
variable (R : Type*) [Ring R] {M : Type} [AddCommGroup M] [Module R M]

@[simp] theorem Mat.app_smul {ι κ : Type} (f : Mat ι κ) (r : R) (x : ι → M) : f.app (r • x) = r • f.app x :=
  funext (f.app_natural (DistribSMul.toAddMonoidHom M r) x)

def Mat.linearMap {ι κ : Type} (f : Mat ι κ) : (ι → M) →ₗ[R] (κ → M) := { f.app with map_smul' := f.app_smul R }

@[simp] theorem Mat.linearMap_apply {ι κ : Type} (f : Mat ι κ) (x : ι → M) : f.linearMap R x = f.app x := rfl

variable (M) in
abbrev Lin.ofModule : Lin where
  M := M
  IsSub X := ∀ (r : R), ∀ x ∈ X, r • x ∈ X
  top _ _ _ := trivial
  inf h h' r x m := ⟨h r x m.1, h' r x m.2⟩
  map f _ h r := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, h r x m, by simp⟩
  comap f _ h r x m := by simpa using h r _ m

variable {R}

def Lin.Sub.ofModule {ι : Type} : Submodule R (ι → M) ≃o (Lin.ofModule R M).Sub ι where
  toFun X := ⟨X.toAddSubgroup, fun r _ => X.smul_mem r⟩
  invFun X := ⟨X.group.toAddSubmonoid, X.isSub⟩
  map_rel_iff' := .rfl

@[simp] theorem Lin.Sub.mem_ofModule {ι : Type} {X : Submodule R (ι → M)} {x : ι → M} : x ∈ ofModule X ↔ x ∈ X := .rfl
@[simp] theorem Lin.Sub.mem_ofModule_symm {ι : Type} {X : (Lin.ofModule R M).Sub ι} {x : ι → M} : x ∈ ofModule.symm X ↔ x ∈ X := .rfl
theorem Lin.Sub.map_ofModule (f : Mat ι κ) (X : Submodule R (ι → M)) : (ofModule X).map f = ofModule (X.map (f.linearMap R)) := rfl
theorem Lin.Sub.comap_ofModule (f : Mat ι κ) (X : Submodule R (κ → M)) : (ofModule X).comap f = ofModule (X.comap (f.linearMap R)) := rfl

end Module

namespace Class
variable (P : Class L)

def lin : Lin where
  M := L.M
  IsSub {ι} A := ∃ (_ : Finite ι) (h : L.IsSub A), P ⟨A, h⟩
  top := ⟨_, _, P.top⟩
  inf := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, P.inf h h'⟩
  map f _ := fun ⟨_, _, h⟩ => ⟨_, _, P.map (f := f) h⟩
  comap f _ := fun ⟨_, _, h⟩ => ⟨_, _, P.comap (f := f) h⟩

def incl : Hom P.lin L := .mk' (fun X => ⟨X.group, X.isSub.2.1⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

def toLin (X : L.Sub ι) (h : P X) : P.lin.Sub ι := ⟨X.group, _, X.isSub, h⟩

@[simp] theorem incl_mem (X : P.lin.Sub ι) : P (P.incl X) := X.isSub.2.2
@[simp] theorem incl_toLin (X : L.Sub ι) (h : P X) : P.incl (P.toLin X h) = X := rfl
@[simp] theorem toLin_incl (X : P.lin.Sub ι) (h) : P.toLin (P.incl X) h = X := rfl
@[simp] theorem incl_le_iff {X Y : P.lin.Sub ι} : P.incl X ≤ P.incl Y ↔ X ≤ Y := .rfl
@[simp] theorem incl_eq_iff {X Y : P.lin.Sub ι} : P.incl X = P.incl Y ↔ X = Y := by simp only [le_antisymm_iff, incl_le_iff]

theorem range_incl : Set.range (fun X : P.lin.Sub ι => P.incl X) = {X | P X} :=
  Set.ext fun X => ⟨by rintro ⟨X, rfl⟩; exact P.incl_mem X, fun h => ⟨P.toLin X h, rfl⟩⟩

variable [Ranked L]

instance : Ranked P.lin where
  rank X := rk (P.incl X)
  rank_top := Ranked.rank_top (L := L)
  rank_exact f X := rk_exact f (P.incl X)
  rank_strictMono := by intro ι _ X Y h; exact rk_strictMono (a := P.incl X) (b := P.incl Y) h

def emb : Emb P.lin L := P.incl.withRk fun _ => rfl

@[simp] theorem emb_apply (X : P.lin.Sub ι) : P.emb X = P.incl X := rfl
@[simp] theorem rk_incl (X : P.lin.Sub ι) : rk (P.incl X) = rk X := rfl
@[simp] theorem rk_toLin (X : L.Sub ι) (h : P X) : rk (P.toLin X h) = rk X := rfl
@[simp] theorem excess_incl (X Y : P.lin.Sub ι) : exc (P.incl X) (P.incl Y) = exc X Y := rfl
@[simp] theorem dist_incl (X Y : P.lin.Sub ι) : dist (P.incl X) (P.incl Y) = dist X Y := rfl

theorem complete_lin [Complete L] (h : P.Closed) : Complete P.lin :=
  fun {ι} _ => (Isometry.of_dist_eq (P.emb.dist_eq (ι := ι))).isUniformInducing.completeSpace (P.range_incl (ι := ι) ▸ h ι).isComplete

end Class
end GaussianFoundations
