/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Tactic.CategoryTheory.Coherence

public import Locality.Restricts

/-!
# Categorical localities

Localities are symmetric monomorphisms into tensor squares. When tensoring preserves
monomorphisms, their category inherits a symmetric monoidal structure.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Category MonoOver Over Classical
open scoped MonoidalCategory


/-- A monomorphism into the tensor square of an object to which the braiding restricts. -/
@[ext]
structure Locality {C} [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C) where
  rel : MonoOver (X ⊗ X)
  restricts : Restricts (β_ X X).hom rel rel

variable (C) [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- An object equipped with a categorical locality. -/
@[ext]
structure Loc where
  obj : C
  locality : Locality obj

namespace Loc

variable {C} (X : Loc C)

abbrev rel := X.locality.rel
abbrev restricts := X.locality.restricts

variable {X}

@[simp]
lemma mk_rel {X : C} {L : Locality X} : (mk X L).rel = L.rel := rfl

theorem flip_iso {X : C} {L : Locality X} : IsIso (choice L.restricts) := by
  obtain u := (Over.map (β_ X X).hom).map (choice L.restricts)
  simp [← Functor.comp_obj, ← Over.mapComp_eq, Over.mapId_eq] at u
  use u
  have : Mono ((Over.map (β_ X X).hom).obj L.rel.obj).hom :=
    inferInstanceAs (Mono (L.rel.arrow ≫ (β_ X X).hom))
  constructor <;>
    exact Over.OverMorphism.ext ((cancel_mono _).1 ((Over.w _).trans (Over.w _).symm))

/-- A morphism whose tensor square restricts to the locality relations. -/
@[ext]
structure Hom (A B : Loc C) where
  hom : A.obj ⟶  B.obj
  restricts : Restricts (hom ⊗ₘ hom) A.rel B.rel := by cat_disch

variable {X Y : Loc C}

def IsHom (f : X.obj ⟶  Y.obj) : Prop := Restricts (f ⊗ₘ f) X.rel Y.rel

instance : Coe (Hom X Y) (X.obj ⟶  Y.obj) where
  coe f := f.hom

theorem Hom.eq_iff {f g : Hom X Y} : f = g ↔ f.hom = g.hom := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    ext
    exact h

instance : Category (Loc C) where
  Hom := Hom
  id A := {
    hom := 𝟙 A.obj,
    restricts := ⟨Over.homMk (𝟙 (A.rel : C))⟩
  }
  comp {X Y Z} f g := {
    hom := f.hom ≫ g.hom,
    restricts := ⟨by simpa [← tensorHom_comp_tensorHom, Over.mapComp_eq]
      using (Over.map (g.hom ⊗ₘ g.hom)).map (choice f.restricts) ≫ (choice g.restricts)⟩
  }

variable [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
variable [∀ X : C, (tensorRight X).PreservesMonomorphisms]

open SymmetricCategory in
/-- The tensor product of localities, using interchange to group the two copies of each factor. -/
def tensorObj (A B : Loc C) : Loc C where
  obj := A.obj ⊗ B.obj
  locality := {
    rel := (MonoOver.map (tensorμ _ _ _ _)).obj (MonoOver.mk (A.rel.arrow ⊗ₘ B.rel.arrow))
    restricts := by
      obtain ⟨u⟩ := A.restricts
      obtain ⟨v⟩ := B.restricts
      fconstructor
      refine Over.homMk ?f ?w
      · exact u.left ⊗ₘ v.left
      · dsimp
        rw [tensorHom_comp_tensorHom_assoc, u.w, v.w]
        dsimp
        simp only [← tensorHom_comp_tensorHom_assoc, assoc, tensorμ_braid_swap]
  }

scoped infixr:70 " ⊗ₗ " => tensorObj
scoped infixr:75 " ⟶ₗ " => Loc.Hom

lemma tensorObj_obj {A B : Loc C} : (A ⊗ₗ B).obj = A.obj ⊗ B.obj := rfl

lemma tensorObj_rel {A B : Loc C} : (A ⊗ₗ B).rel = .mk (X := (A.obj ⊗ B.obj) ⊗ A.obj ⊗ B.obj)
    ((A.rel.arrow ⊗ₘ B.rel.arrow) ≫ tensorμ A.obj A.obj B.obj B.obj) := rfl

lemma tensorObj_rel_arrow {A B : Loc C} :
    (A ⊗ₗ B).rel.arrow = (A.rel.arrow ⊗ₘ B.rel.arrow) ≫ tensorμ A.obj A.obj B.obj B.obj := rfl

lemma tensorObj_rel_obj (A B : Loc C) : (A ⊗ₗ B).rel.obj.1 = A.rel.obj.1 ⊗ B.rel.obj.1 := rfl

def tensorHom {A₁ A₂ B₁ B₂ : Loc C} (f : Hom A₁ B₁) (g : Hom A₂ B₂) :
    Hom (A₁ ⊗ₗ A₂) (B₁ ⊗ₗ B₂) where
  hom := f.hom ⊗ₘ g.hom
  restricts := by
    obtain ⟨u⟩ := f.restricts
    obtain ⟨v⟩ := g.restricts
    fconstructor
    refine Over.homMk ?f ?w
    · exact u.left ⊗ₘ v.left
    · dsimp [tensorObj]
      rw [tensorHom_comp_tensorHom_assoc, u.w, v.w]
      dsimp
      simp only [← tensorHom_comp_tensorHom_assoc, assoc, tensorμ_natural]

scoped infixr:75 " ⊗ₘₗ " => tensorHom

def associator (X Y Z : Loc C) : (X ⊗ₗ Y) ⊗ₗ Z ≅ X ⊗ₗ Y ⊗ₗ Z where
  hom := {
    hom := (α_ X.obj Y.obj Z.obj).hom
    restricts := by
      fconstructor
      refine Over.homMk ?_ ?_
      · exact (α_ X.rel.obj.left Y.rel.obj.left Z.rel.obj.left).hom
      · dsimp [tensorObj_rel_arrow, tensorObj_obj, tensorObj_rel_obj]
        rw [← tensorHom_comp_whiskerLeft]
        simp only [assoc]
        rw [← associator_naturality_assoc, ← tensor_associativity]
        simp only [tensorHom_comp_whiskerRight_assoc]
  }
  inv := {
    hom := (α_ X.obj Y.obj Z.obj).inv
    restricts := by
      fconstructor
      refine Over.homMk ?_ ?_
      · exact (α_ X.rel.obj.left Y.rel.obj.left Z.rel.obj.left).inv
      · dsimp [tensorObj_rel_arrow, tensorObj_obj, tensorObj_rel_obj]
        rw [Iso.inv_comp_eq, ← tensorHom_comp_whiskerLeft]
        simp only [assoc]
        rw [← associator_naturality_assoc, ← tensor_associativity_assoc]
        simp only [tensorHom_comp_whiskerRight, ← assoc,
          tensorHom_comp_tensorHom, Iso.hom_inv_id,
          id_tensorHom_id, comp_id]
    }
  hom_inv_id := by
    simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
  inv_hom_id := by
    simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]

/-- The monoidal unit equipped with the total relation. -/
def tensorUnit : Loc C where
  obj := 𝟙_ C
  locality := {
    rel := ⊤
    restricts := ⟨Over.homMk (β_ (𝟙_ C) (𝟙_ C)).hom⟩
  }

omit [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms] in
@[simp]
lemma tensorUnit_obj : tensorUnit.obj = 𝟙_ C := rfl

omit [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms] in
@[simp]
lemma tensorUnit_rel : tensorUnit.rel.obj.left = 𝟙_ C ⊗ 𝟙_ C := rfl

omit [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms] in
@[simp]
lemma tensorUnit_arrow : tensorUnit.rel.arrow = 𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C) := by
  simp [tensorUnit]

instance : MonoidalCategoryStruct (Loc C) where
  tensorObj A B := tensorObj A B
  whiskerLeft A {B₁ B₂} f := tensorHom (𝟙 A) f
  whiskerRight A {B₁ f} B₂ := tensorHom f (𝟙 B₂)
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor X := {
    hom := {
      hom := (λ_ X.obj).hom
      restricts := by
        fconstructor
        refine Over.homMk ?_ ?_
        · exact (λ_ (𝟙_ C)).hom ▷ X.rel.obj.left ≫ (λ_ X.rel.obj.left).hom
        · dsimp [tensorObj_rel_arrow, tensorObj_obj, tensorObj_rel_obj,
            tensorUnit_obj, tensorUnit_rel]
          simp only [tensorUnit_arrow, id_tensorHom, whiskerLeft_id, assoc]
          rw [← leftUnitor_naturality, tensor_left_unitality]
          rw [← whisker_exchange_assoc]
          simp only [hom_inv_whiskerRight_assoc]
    }
    inv := {
      hom := (λ_ X.obj).inv
      restricts := by
        fconstructor
        refine Over.homMk ?_ ?_
        · exact (λ_ X.rel.obj.left).inv ≫ (λ_ (𝟙_ C)).inv ▷ X.rel.obj.left
        · dsimp [tensorObj_rel_arrow, tensorObj_obj, tensorObj_rel_obj,
            tensorUnit_obj, tensorUnit_rel]
          simp only [tensorUnit_arrow, id_tensorHom, whiskerLeft_id, assoc]
          rw [Iso.inv_comp_eq, ← leftUnitor_naturality_assoc, tensor_left_unitality_assoc]
          simp only [tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id, comp_id]
          rw [whisker_exchange_assoc]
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
        fconstructor
        refine Over.homMk ?_ ?_
        · exact X.rel.obj.left ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X.rel.obj.left).hom
        · dsimp [tensorObj_rel_arrow, tensorObj_obj, tensorObj_rel_obj,
            tensorUnit_obj, tensorUnit_rel]
          simp only [tensorUnit_arrow, tensorHom_id, id_whiskerRight, assoc]
          rw [← rightUnitor_naturality, tensor_right_unitality]
          rw [whisker_exchange_assoc]
          simp only [whiskerLeft_hom_inv_assoc]
    }
    inv := {
      hom := (ρ_ X.obj).inv
      restricts := by
        fconstructor
        refine Over.homMk ?_ ?_
        · exact (ρ_ X.rel.obj.left).inv ≫ X.rel.obj.left ◁ (λ_ (𝟙_ C)).inv
        · dsimp [tensorObj_rel_arrow, tensorObj_obj, tensorObj_rel_obj,
            tensorUnit_obj, tensorUnit_rel]
          simp only [tensorUnit_arrow, tensorHom_id, id_whiskerRight, assoc]
          rw [Iso.inv_comp_eq, ← rightUnitor_naturality_assoc, tensor_right_unitality_assoc]
          simp only [tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id, comp_id]
          rw [← whisker_exchange_assoc]
    }
    hom_inv_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
    inv_hom_id := by
      simp [CategoryStruct.id, CategoryStruct.comp, tensorObj_obj]
  }

instance : MonoidalCategory (Loc C) := by
  constructor
  all_goals
    dsimp only [autoParam]
    intros
    apply Hom.ext
    dsimp only [CategoryStruct.comp, CategoryStruct.id, MonoidalCategoryStruct.tensorHom,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorObj,
      MonoidalCategoryStruct.tensorUnit, tensorHom, associator, tensorObj_obj, tensorUnit_obj]
  all_goals simp [whisker_exchange_assoc, pentagon, triangle]

instance : BraidedCategory (Loc C) := by
  refine {
    braiding := fun X Y ↦ {
      hom := {
        hom := (β_ X.obj Y.obj).hom
        restricts := by
          refine ⟨Over.homMk (β_ X.rel.obj.left Y.rel.obj.left).hom ?_⟩
          dsimp [MonoidalCategoryStruct.tensorObj, tensorObj]
          rw [← BraidedCategory.braiding_naturality_assoc, assoc]
          simp [tensorμ, tensorHom_def,
            SymmetricCategory.braiding_swap_eq_inv_braiding Y.obj X.obj]
      }
      inv := {
        hom := (β_ X.obj Y.obj).inv
        restricts := by
          rw [← SymmetricCategory.braiding_swap_eq_inv_braiding X.obj Y.obj]
          refine ⟨Over.homMk (β_ Y.rel.obj.left X.rel.obj.left).hom ?_⟩
          dsimp [MonoidalCategoryStruct.tensorObj, tensorObj]
          rw [← BraidedCategory.braiding_naturality_assoc, assoc]
          simp [tensorμ, tensorHom_def,
            SymmetricCategory.braiding_swap_eq_inv_braiding X.obj Y.obj]
      }
      hom_inv_id := ?_
      inv_hom_id := ?_
    }
    braiding_naturality_right := ?_
    braiding_naturality_left := ?_
    hexagon_forward := ?_
    hexagon_reverse := ?_
  }
  all_goals
    intros
    apply Hom.ext
    dsimp only [CategoryStruct.comp, CategoryStruct.id, MonoidalCategoryStruct.tensorHom,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj,
      tensorHom, associator, tensorObj_obj]
  all_goals simp

instance : SymmetricCategory (Loc C) where
  symmetry X Y := by
    apply Hom.ext
    exact SymmetricCategory.symmetry X.obj Y.obj
