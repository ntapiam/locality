import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Coherence

import Locality.Restricts

open CategoryTheory MonoidalCategory Category MonoOver
open scoped MonoidalCategory

variable (C) [Category C] [MonoidalCategory C] [SymmetricCategory C]

@[ext]
structure Loc where
  obj : C
  rel : MonoOver (obj ⊗ obj)
  restricts : Restricts (β_ obj obj).hom rel rel

namespace Loc

variable {C}

@[simp]
lemma rel_eq {obj : C} {rel : MonoOver (obj ⊗ obj)} {hr : Restricts (β_ obj obj).hom rel rel} :
    ({obj := obj, rel := rel, restricts := hr} : Loc C).rel = rel := rfl

@[ext]
structure Hom (A B : Loc C) where
  hom : A.obj ⟶  B.obj
  restricts : Restricts (hom ⊗ₘ hom) A.rel B.rel

instance {X Y : Loc C} : Coe (Hom X Y) (X.obj ⟶  Y.obj) where
  coe f := f.hom

@[simp]
lemma locHom_def {A B : Loc C} {f : A.obj ⟶  B.obj} {h : Restricts (f ⊗ₘ f) A.rel B.rel} :
    ({ hom := f, restricts := h } : Hom A B).hom = f := rfl

instance : Category (Loc C) where
  Hom := Hom
  id A := {
    hom := 𝟙 A.obj,
    restricts := by
      use 𝟙 (A.rel : C)
      simp
  }
  comp f g := {
    hom := f.hom ≫ g.hom,
    restricts := by
      obtain ⟨a, ⟨ga, ha⟩⟩ := f
      obtain ⟨b, ⟨gb, hb⟩⟩ := g
      use ga ≫ gb
      rw [← tensorHom_comp_tensorHom, ← assoc, ha, assoc, hb]
      simp
  }

variable [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
variable [∀ X : C, (tensorRight X).PreservesMonomorphisms] 

open SymmetricCategory in
noncomputable def tensorObj (A B : Loc C) : Loc C where
  obj := A.obj ⊗ B.obj
  rel := .mk ((A.rel.arrow ⊗ₘ B.rel.arrow) ≫ tensorμ A.obj A.obj B.obj B.obj)
  restricts := by
    simpa [← tensorμ_braid_swap] using
      Restricts.tensor_equiv A.restricts B.restricts
      (asIso (tensorμ A.obj A.obj B.obj B.obj))
      (asIso (tensorμ A.obj A.obj B.obj B.obj))

scoped infixr:70 " ⊗ₗ " => tensorObj
scoped infixr:75 " ⟶ₗ " => Loc.Hom

lemma tensorObj_rel (A B : Loc C) : (A ⊗ₗ B).rel = .mk (X := (A.obj ⊗ B.obj) ⊗ A.obj ⊗ B.obj)
    ((A.rel.arrow ⊗ₘ B.rel.arrow) ≫ tensorμ A.obj A.obj B.obj B.obj) := rfl

lemma tensorObj_rel_arrow (A B : Loc C) :
    (A ⊗ₗ B).rel.arrow = (A.rel.arrow ⊗ₘ B.rel.arrow) ≫ tensorμ A.obj A.obj B.obj B.obj := rfl

lemma tensorObj_rel_obj (A B : Loc C) : (A ⊗ₗ B).rel.obj.1 = A.rel.obj.1 ⊗ B.rel.obj.1 := rfl

lemma tensorObj_obj (A B : Loc C) : (A ⊗ₗ B).obj = A.obj ⊗ B.obj := rfl

noncomputable def tensorHom {A₁ A₂ B₁ B₂ : Loc C} (f : Hom A₁ B₁) (g : Hom A₂ B₂) :
    Hom (A₁ ⊗ₗ A₂) (B₁ ⊗ₗ B₂) where
  hom := f.hom ⊗ₘ g.hom
  restricts := by
    simpa only [← tensorObj_rel, tensorμ_natural, asIso_hom, asIso_inv, IsIso.inv_hom_id_assoc,
    tensorObj_obj] using
      f.restricts.tensor_equiv g.restricts (asIso (tensorμ _ _ _ _)) (asIso (tensorμ _ _ _ _))

scoped infixr:75 " ⊗ₘₗ " => tensorHom

noncomputable def associator (X Y Z : Loc C) : (X ⊗ₗ Y) ⊗ₗ Z ≅ X ⊗ₗ Y ⊗ₗ Z where
  hom := {
    hom := (α_ X.obj Y.obj Z.obj).hom
    restricts := by
      use (α_ X.rel.obj.1 Y.rel.obj.1 Z.rel.obj.1).hom
      have a₁ : ((X ⊗ₗ Y) ⊗ₗ Z).rel.arrow = ((X.rel.arrow ⊗ₘ Y.rel.arrow) ⊗ₘ Z.rel.arrow) ≫
        tensorμ _ _ _ _ ▷ _ ≫ tensorμ _ _ _ _ := by
          simp only [tensorObj_rel_arrow]
          monoidal
      have a₂ : (X ⊗ₗ Y ⊗ₗ Z).rel.arrow = (X.rel.arrow ⊗ₘ Y.rel.arrow ⊗ₘ Z.rel.arrow) ≫
        _ ◁ tensorμ _ _ _ _ ≫ tensorμ _ _ _ _ := by
          simp only [tensorObj_rel_arrow]
          monoidal
      simp only [a₁, a₂, tensorObj_obj, tensorObj_rel_obj, ← assoc]
      slice_lhs 2 4 => rw [tensor_associativity]
      slice_lhs 1 2 => rw [associator_naturality]
  }
  inv := {
    hom := (α_ X.obj Y.obj Z.obj).inv
    restricts := by
      let e := α_ X.rel.obj.1 Y.rel.obj.1 Z.rel.obj.1
      use e.inv
      have a₁ : ((X ⊗ₗ Y) ⊗ₗ Z).rel.arrow = ((X.rel.arrow ⊗ₘ Y.rel.arrow) ⊗ₘ Z.rel.arrow) ≫
        tensorμ _ _ _ _ ▷ _ ≫ tensorμ _ _ _ _ := by
          simp only [tensorObj_rel_arrow]
          monoidal
      have a₂ : (X ⊗ₗ Y ⊗ₗ Z).rel.arrow = (X.rel.arrow ⊗ₘ Y.rel.arrow ⊗ₘ Z.rel.arrow) ≫
        _ ◁ tensorμ _ _ _ _ ≫ tensorμ _ _ _ _ := by
          simp only [tensorObj_rel_arrow]
          monoidal
      simp only [a₁, a₂, tensorObj_obj, tensorObj_rel_obj, ← assoc]
      rw [← cancel_epi e.hom]
      slice_lhs 1 2 => rw [← associator_naturality]
      slice_lhs 2 4 => rw [← tensor_associativity]
      monoidal
    }
  hom_inv_id := by
    simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]

noncomputable def tensorUnit : Loc C where
  obj := 𝟙_ C
  rel := ⊤
  restricts := by use (β_ (𝟙_ C) (𝟙_ C)).hom; simp

@[simp]
lemma tensorUnit_obj : tensorUnit.obj = 𝟙_ C := rfl

@[simp]
lemma tensorUnit_rel : tensorUnit.rel.obj.left = 𝟙_ C ⊗ 𝟙_ C := rfl

@[simp]
lemma tensorUnit_arrow : tensorUnit.rel.arrow = 𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C) := by
  simp [tensorUnit]

noncomputable instance : MonoidalCategoryStruct (Loc C) where
  tensorObj A B := tensorObj A B
  whiskerLeft A {B₁ B₂} f := tensorHom (𝟙 A) f
  whiskerRight A {B₁ f} B₂ := tensorHom f (𝟙 B₂)
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor X := {
    hom := {
      hom := (λ_ X.obj).hom
      restricts := by
        unfold Restricts
        simp only [tensorObj_rel_arrow, tensorObj_rel_obj, tensorUnit_arrow, tensorUnit_obj,
        tensorObj_obj, tensorUnit_rel]
        use (α_ (𝟙_C) (𝟙_C) X.rel.obj.left).hom ≫ (λ_ (𝟙_C ⊗ X.rel.obj.left)).hom 
          ≫ (λ_ X.rel.obj.left).hom
        simp [assoc, tensorμ]; monoidal
    }
    inv := {
      hom := (λ_ X.obj).inv
      restricts := by
        unfold Restricts
        simp only [tensorObj_rel_arrow, tensorObj_rel_obj, tensorUnit_arrow, tensorUnit_obj,
        tensorObj_obj, tensorUnit_rel]
        use (λ_ X.rel.obj.left).inv ≫ (λ_ (𝟙_C ⊗ X.rel.obj.left)).inv ≫ (α_ (𝟙_C) (𝟙_C) X.rel.obj.left).inv
        simp [assoc, tensorμ]; monoidal
    }
    hom_inv_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
    inv_hom_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
  }
  rightUnitor X := {
    hom := {
      hom := (ρ_ X.obj).hom
      restricts := by
        unfold Restricts
        simp only [tensorObj_rel_arrow, tensorObj_rel_obj, tensorUnit_arrow, tensorUnit_obj,
          tensorObj_obj, tensorUnit_rel]
        use (α_ X.rel.obj.left (𝟙_ C) (𝟙_ C)).inv ≫
          (ρ_ (X.rel.obj.left ⊗ 𝟙_ C)).hom ≫ (ρ_ X.rel.obj.left).hom
        simp [assoc, tensorμ]
        monoidal
    }
    inv := {
      hom := (ρ_ X.obj).inv
      restricts := by
        unfold Restricts
        simp only [tensorObj_rel_arrow, tensorObj_rel_obj, tensorUnit_arrow, tensorUnit_obj,
          tensorObj_obj, tensorUnit_rel]
        use (ρ_ X.rel.obj.left).inv ≫ (ρ_ (X.rel.obj.left ⊗ 𝟙_ C)).inv ≫
          (α_ X.rel.obj.left (𝟙_ C) (𝟙_ C)).hom
        simp [assoc, tensorμ]
        monoidal
    }
    hom_inv_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
    inv_hom_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
  }

noncomputable instance : MonoidalCategory (Loc C) where
  id_tensorHom_id X Y := by
    simp [CategoryStruct.id, MonoidalCategoryStruct.tensorHom, ← tensorObj_obj, tensorHom,
    CategoryStruct.comp]
    rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp [CategoryStruct.comp, MonoidalCategoryStruct.tensorHom, tensorHom,
    CategoryStruct.id]
    sorry
  whiskerLeft_id X Y := by
    simp [CategoryStruct.id, MonoidalCategoryStruct.whiskerLeft, tensorHom, ← tensorObj_obj]
    rfl
  id_whiskerRight X Y := by
    simp [CategoryStruct.id, MonoidalCategoryStruct.whiskerRight, tensorHom, ← tensorObj_obj]
    rfl
  associator_naturality f₁ f₂ f₃ := by
    simp [CategoryStruct.comp, MonoidalCategory.associator, MonoidalCategory.tensorHom, tensorHom,
    locHom_def, tensorHom_def]
  leftUnitor_naturality := sorry
  rightUnitor_naturality := sorry
  pentagon := sorry
  triangle := sorry

