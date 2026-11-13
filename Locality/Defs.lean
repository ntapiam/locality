module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Tactic.CategoryTheory.Coherence

public import Locality.Restricts

@[expose] public section

open CategoryTheory MonoidalCategory Category MonoOver Over Classical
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

def IsHom {A B : Loc C} (f : A.obj ⟶  B.obj) : Prop := Restricts (f ⊗ₘ f) A.rel B.rel

instance {X Y : Loc C} : Coe (Hom X Y) (X.obj ⟶  Y.obj) where
  coe f := f.hom

@[simp]
lemma locHom_def {A B : Loc C} {f : A.obj ⟶  B.obj} {h : Restricts (f ⊗ₘ f) A.rel B.rel} :
    ({ hom := f, restricts := h } : Hom A B).hom = f := rfl

instance : Category (Loc C) where
  Hom := Hom
  id A := {
    hom := 𝟙 A.obj,
    restricts := ⟨Over.homMk (𝟙 (A.rel : C))⟩
  }
  comp {X Y Z} f g := {
    hom := f.hom ≫ g.hom,
    restricts := ⟨by simpa [← tensorHom_comp_tensorHom, Over.mapComp_eq]
      using (Over.map (g.hom ⊗ₘ g.hom)).map (Classical.choice f.restricts) ≫ (Classical.choice g.restricts)⟩
  }

variable [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
variable [∀ X : C, (tensorRight X).PreservesMonomorphisms] 

open SymmetricCategory in
noncomputable def tensorObj (A B : Loc C) : Loc C where
  obj := A.obj ⊗ B.obj
  rel := (MonoOver.map (tensorμ _ _ _ _)).obj (MonoOver.mk (A.rel.arrow ⊗ₘ B.rel.arrow)) 
  restricts := sorry
    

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
  restricts := sorry

scoped infixr:75 " ⊗ₘₗ " => tensorHom

noncomputable def associator (X Y Z : Loc C) : (X ⊗ₗ Y) ⊗ₗ Z ≅ X ⊗ₗ Y ⊗ₗ Z where
  hom := {
    hom := (α_ X.obj Y.obj Z.obj).hom
    restricts := sorry
  }
  inv := {
    hom := (α_ X.obj Y.obj Z.obj).inv
    restricts := sorry
  }
  hom_inv_id := by
    simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
  inv_hom_id := by
    simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]

noncomputable def tensorUnit : Loc C where
  obj := 𝟙_ C
  rel := ⊤
  restricts := ⟨Over.homMk (β_ (𝟙_ C) (𝟙_ C)).hom⟩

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
      restricts := sorry
    }
    inv := {
      hom := (λ_ X.obj).inv
      restricts := sorry
    }
    hom_inv_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
    inv_hom_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
  }
  rightUnitor X := {
    hom := {
      hom := (ρ_ X.obj).hom
      restricts := sorry
    }
    inv := {
      hom := (ρ_ X.obj).inv
      restricts := sorry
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
  associator_naturality f₁ f₂ f₃ := sorry
  leftUnitor_naturality := sorry
  rightUnitor_naturality := sorry
  pentagon := sorry
  triangle := sorry

