import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Adjunction.Basic
import Locality.Defs

namespace Loc

open CategoryTheory Functor LaxMonoidal OplaxMonoidal Category Limits
open scoped MonoidalCategory Loc

variable {C D} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
variable [SymmetricCategory C] [SymmetricCategory D]

def Functorₗ (F : C ⥤ D) [F.Braided] [F.PreservesMonomorphisms] : Loc C ⥤ Loc D where
  obj X := {
    obj := F.obj X.obj
    rel := .mk (F.map X.rel.arrow ≫ (δ F X.obj X.obj))
    restricts := by
      obtain ⟨g, hg⟩:= X.restricts
      use (F.map g)
      simp [← assoc, ← map_comp, ← hg]
      simp [map_comp, assoc, assoc, map_braiding]
  }
  map f := {
    hom := F.map f
    restricts := by
      obtain ⟨hom, ⟨g, hg⟩⟩ := f
      use F.map g
      simp [← assoc, ← map_comp, ← hg]
      simp
  }
  map_id := by simp [CategoryStruct.id]
  map_comp := by simp [CategoryStruct.comp]

noncomputable def Functorᵣ (G : D ⥤ C) [G.LaxMonoidal] [G.PreservesMonomorphisms]
    [HasPullbacks C] : Loc D ⥤ Loc C where
  obj X := 
    {
      obj := G.obj X.obj
      rel := .mk (pullback.snd (G.map X.rel.arrow) (μ G X.obj X.obj))
      restricts := sorry
    }
  map f := {
    hom := G.map f
    restricts := sorry
  }
  map_id := by simp [CategoryStruct.id]
  map_comp := by simp [CategoryStruct.comp]

namespace Functor

variable {F : C ⥤ D} [F.Braided] [F.PreservesMonomorphisms]
variable {G : D ⥤ C} [G.LaxMonoidal] [G.PreservesMonomorphisms]

@[simp]
lemma functorₗ_obj {X : Loc C} : ((Functorₗ F).obj X).obj = F.obj X.obj := rfl

@[simp]
lemma functorₗ_map {X Y : Loc C} {f : Hom X Y} : ((Functorₗ F).map f).hom = F.map f.hom := rfl

variable [HasPullbacks C]

@[simp]
lemma functorᵣ_obj {X : Loc D} : ((Functorᵣ G).obj X).obj = G.obj X.obj := rfl

@[simp]
lemma functorᵣ_map {X Y : Loc D} {f : Hom X Y} : ((Functorᵣ G).map f).hom = G.map f.hom := rfl

def adjoint (h : F ⊣ G) : Functorₗ F ⊣ Functorᵣ G :=
  .mkOfHomEquiv {
    homEquiv X Y := {
      toFun f := {
        hom := (h.homEquiv X.obj Y.obj) f.hom
        restricts := sorry
      }
      invFun f := {
        hom := (h.homEquiv X.obj Y.obj).symm f.hom
        restricts := sorry
      }
      left_inv f := by
        simp [Equiv.symm_apply_apply (h.homEquiv _ _) f.hom]
        rfl
      right_inv f := by
        simp [Equiv.apply_symm_apply (h.homEquiv _ _) f.hom]
        rfl
    }
    homEquiv_naturality_left_symm {X X' Y} f g := by
      simp [CategoryStruct.comp]
      apply Hom.ext
      simp [h.homEquiv_naturality_left_symm (X' := X.obj) (X := X'.obj) (Y := Y.obj) f.hom g.hom]
    homEquiv_naturality_right {X Y Y'} f g := by
      simp [CategoryStruct.comp]
      apply Hom.ext
      simp [h.homEquiv_naturality_right (X := X.obj) (Y := Y.obj) (Y' := Y'.obj) f.hom g.hom]
  }

end Functor

end Loc
