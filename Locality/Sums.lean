/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Locality.Defs
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Summability of locality morphisms

Summable locality morphisms can be added, and pairwise summability of three morphisms gives
associativity of their partial sum. Strong locality endomorphisms form a module.
-/

@[expose] public section

open CategoryTheory Category MonoidalCategory
open scoped MonoidalCategory Loc

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable {𝕜} [Field 𝕜]

namespace Loc.Hom

/-- Two locality morphisms are summable if their mixed tensor restricts to the relations. -/
abbrev summable {X Y : Loc C} (f g : X ⟶ₗ Y) := Restricts (f ⊗ₘ g) X.rel Y.rel

lemma summable_braiding {X Y : Loc C} {f g : X ⟶ₗ Y} (h : summable f g) :
    Restricts (g ⊗ₘ f) X.rel Y.rel := by
  obtain ⟨u⟩ := h
  obtain ⟨v⟩ := Y.restricts
  obtain ⟨w⟩ := X.restricts
  exact ⟨Over.homMk (w.left ≫ u.left ≫ v.left)⟩
  
variable [Preadditive C] [MonoidalPreadditive C]
open MonoidalPreadditive Preadditive

/-- The sum of two summable locality morphisms. -/
def sum {X Y : Loc C} {f g : X ⟶ₗ Y} (h : summable f g) : X ⟶ₗ Y where
  hom := f.hom + g.hom
  restricts := by
    obtain ⟨u⟩ := f.restricts
    obtain ⟨v⟩ := g.restricts
    obtain ⟨w'⟩ := summable_braiding h
    obtain ⟨w⟩ := h
    dsimp [Over.map, Comma.mapRight] at u v w w'
    fconstructor
    refine Over.homMk (u.left + v.left + w.left + w'.left) ?_
    dsimp
    simp only [add_comp, comp_add, add_tensor, tensor_add, u.w, v.w, w'.w, w.w]
    ac_rfl

lemma sum_summable {X Y : Loc C} {f g h : X ⟶ₗ Y}
    (hfg : summable f g) (hfh : summable f h) (hgh : summable g h) : summable (sum hfg) h := by
  obtain ⟨u⟩ := hfh
  obtain ⟨v⟩ := hgh
  dsimp [Over.map, Comma.mapRight] at u v
  refine ⟨Over.homMk (u.left + v.left) ?_⟩
  dsimp [sum]
  simp only [add_comp, comp_add, add_tensor, u.w, v.w]

lemma sum_summable' {X Y : Loc C} {f g h : X ⟶ₗ Y}
    (hfg : summable f g) (hfh : summable f h) (hgh : summable g h) : summable f (sum hgh) := by
  obtain ⟨u⟩ := hfg
  obtain ⟨v⟩ := hfh
  constructor
  dsimp [Over.map, Comma.mapRight] at u v
  refine Over.homMk  (u.left + v.left) ?_
  dsimp [sum]
  simp only [add_comp, tensor_add, comp_add, u.w, v.w]

lemma sum_assoc {X Y : Loc C} {f g h : X ⟶ₗ Y}
    (hfg : summable f g) (hfh : summable f h) (hgh : summable g h) :
    sum (sum_summable hfg hfh hgh) = sum (sum_summable' hfg hfh hgh) := by
  ext
  dsimp [sum]
  ac_rfl

/-- The locality endomorphisms that are summable with the identity. -/
def Strong (X : Loc C) := {f : X ⟶ₗ X | summable f (𝟙 X)}

namespace Strong

variable {X : Loc C}

omit [Preadditive C] [MonoidalPreadditive C] in
lemma sum (f g : Strong X) : summable f.val g.val := by
  obtain ⟨u⟩ := f.property
  obtain ⟨v⟩ := summable_braiding g.property
  exact ⟨Over.homMk (u.left ≫ v.left) (w := by simp [CategoryStruct.id,
  MonoidalCategory.tensorHom_def])⟩

instance : Zero (Strong X) where
  zero := {
    val := {
      hom := 0,
      restricts := ⟨Over.homMk 0⟩
    }
    property := ⟨Over.homMk 0⟩
  }

instance : Add (Strong X) where
  add f g := {
    val := Loc.Hom.sum (sum f g)
    property := by
      obtain ⟨u⟩ := f.property
      obtain ⟨v⟩ := g.property
      dsimp [Over.map, Comma.mapRight] at u v
      refine ⟨Over.homMk (u.left + v.left) ?_⟩
      dsimp [Loc.Hom.sum]
      simp only [add_comp, comp_add, add_tensor, u.w, v.w]  }

instance : AddCommMonoid (Strong X) := by
  refine {
    nsmul := nsmulRec
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    add_comm := ?_
  }
  all_goals
    intros
    apply Subtype.ext
    apply Loc.Hom.ext
    first
    | exact add_assoc _ _ _
    | exact zero_add _
    | exact add_zero _
    | exact add_comm _ _

variable [Linear 𝕜 C] [MonoidalLinear 𝕜 C]

instance : SMul 𝕜 (Strong X) where
  smul r f := {
    val := {
      hom := r • f.val.hom
      restricts := by
        obtain ⟨u⟩ := f.val.restricts
        constructor
        refine Over.homMk (r ^ 2 • u.left) ?_
        simp [pow_two, mul_smul, Linear.comp_smul, tensorHom_def]
    }
    property := by
      obtain ⟨u⟩ := f.property
      constructor
      refine Over.homMk (r • u.left) ?_
      dsimp
      simp [tensorHom_def, Linear.comp_smul]
  }

@[simp]
lemma smul_def {r : 𝕜} {f : Strong X} : (r • f).val.hom = r • f.val.hom := rfl

@[simp]
lemma add_def {f g : Strong X} : (f + g).val.hom = f.val.hom + g.val.hom := rfl

@[simp]
lemma zero_hom : (0 : Strong X).val.hom = 0 := rfl

instance : Module 𝕜 (Strong X) where
  mul_smul x y b := by
    apply Subtype.ext
    apply Loc.Hom.ext
    simp [mul_smul]
  one_smul b := by
    apply Subtype.ext
    apply Loc.Hom.ext
    simp
  smul_zero b := by
    apply Subtype.ext
    apply Loc.Hom.ext
    simp
  smul_add x a b := by
    apply Subtype.ext
    apply Loc.Hom.ext
    simp
  add_smul x y a := by
    apply Subtype.ext
    apply Loc.Hom.ext
    simp [add_smul]
  zero_smul x := by
    apply Subtype.ext
    apply Loc.Hom.ext
    simp

end Loc.Hom.Strong
