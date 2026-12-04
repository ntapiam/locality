/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence
public import Locality.Defs

/-!
# The Grothendieck construction for localities

The Grothendieck construction of the slices over tensor squares contains the full subcategory
of monic, flip-stable relations. This subcategory is equivalent to the category of localities.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

variable (C) [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The slice functor over tensor squares, acting by postcomposition with the tensor square of a map. -/
abbrev 𝕃 := Functor.diag C ⋙ MonoidalCategory.tensor C ⋙ Over.mapFunctor C

abbrev ℱ := Grothendieck (𝕃 C)

/-- Select the monic relations to which the flip restricts. -/
abbrev Symm : ObjectProperty (ℱ C) :=
  fun X ↦ ∃ h : Mono X.fiber.hom, Restricts (β_ X.base X.base).hom ⟨X.fiber, h⟩ ⟨X.fiber, h⟩

abbrev L := (Symm C).FullSubcategory

/-- Send a monic, flip-stable relation in the Grothendieck construction to its locality. -/
def I : (L C) ⥤ (Loc C) where
  obj F := {
    obj := F.obj.base
    locality := {
      rel := ⟨F.obj.fiber, by obtain ⟨h, _⟩ := F.property; exact h⟩
      restricts := by
        obtain ⟨_, h⟩ := F.property
        exact h
    }
  }
  map f := by
    fconstructor
    · simp
      exact f.hom.base
    · constructor
      dsimp
      exact f.hom.fiber

instance : (I C).Faithful where
  map_injective {X Y} f g h := by
    have hbase : f.hom.base = g.hom.base := congrArg Loc.Hom.hom h
    apply ObjectProperty.hom_ext
    apply Grothendieck.ext _ _ hbase
    have : Mono Y.obj.fiber.hom := Y.property.choose
    apply Over.OverMorphism.ext
    apply (cancel_mono Y.obj.fiber.hom).1
    exact (Over.w _).trans (Over.w _).symm

instance : (I C).Full where
  map_surjective f := by
    obtain ⟨u⟩ := f.restricts
    refine ⟨⟨{ base := f.hom, fiber := u }⟩, ?_⟩
    apply Loc.Hom.ext
    rfl

instance : (I C).EssSurj where
  mem_essImage X := by
    refine ⟨⟨{ base := X.obj, fiber := X.rel.obj }, ?_⟩, ⟨Iso.refl _⟩⟩
    exact ⟨inferInstance, X.restricts⟩

instance : (I C).IsEquivalence where

noncomputable def grothendieckEquivalence : L C ≌ Loc C :=
  (I C).asEquivalence
    




