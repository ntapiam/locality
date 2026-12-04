/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Locality.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Auslander and Bass classes

An adjunction restricts to an equivalence between the objects with invertible unit and the
objects with invertible counit.
-/

@[expose] public section

open CategoryTheory ObjectProperty Category

variable {C D} [Category C] [Category D]
variable {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)

/-- The Auslander class consists of objects at which the unit is an isomorphism. -/
def AusProp : ObjectProperty C := fun X ↦ IsIso (h.unit.app X)
/-- The Bass class consists of objects at which the counit is an isomorphism. -/
def BasProp : ObjectProperty D := fun X ↦ IsIso (h.counit.app X)
def Aus := FullSubcategory (AusProp h)
def Bas := FullSubcategory (BasProp h)

instance : Category (Aus h) := FullSubcategory.category (AusProp h)
instance : Category (Bas h) := FullSubcategory.category (BasProp h)

variable {h : L ⊣ R}

@[simp]
lemma aus_full : Aus h = (AusProp h).FullSubcategory := rfl

theorem aus_bas : ∀ X : Aus h, BasProp h (L.obj X.obj) := by
  intro X
  have : IsIso (h.unit.app X.obj) := X.property
  have : L.map (h.unit.app X.obj) ≫ h.counit.app (L.obj X.obj) = 𝟙 (L.obj X.obj) := by simp
  exact IsIso.of_isIso_fac_left (hh := IsIso.id _) this
  
theorem bas_aus : ∀ X : Bas h, AusProp h (R.obj X.obj) := by
  intro X
  have : IsIso (h.counit.app X.obj) := X.property
  have : h.unit.app (R.obj X.obj) ≫ R.map (h.counit.app X.obj) = 𝟙 (R.obj X.obj) := by simp
  exact IsIso.of_isIso_fac_right (hh := IsIso.id _) this

def comm1 : (AusProp h).ι ⋙ L ≅ (BasProp h).lift ((AusProp h).ι ⋙ L) aus_bas ⋙ (BasProp h).ι :=
  (BasProp h).liftCompιIso ((AusProp h).ι ⋙ L) aus_bas

def comm2 : (BasProp h).ι ⋙ R ≅ (AusProp h).lift ((BasProp h).ι ⋙ R) bas_aus ⋙ (AusProp h).ι :=
  (AusProp h).liftCompιIso ((BasProp h).ι ⋙ R) bas_aus

def Lᵣ := (BasProp h).lift ((AusProp h).ι ⋙ L) aus_bas
def Rᵣ := (AusProp h).lift ((BasProp h).ι ⋙ R) bas_aus

noncomputable def AusBas.Restrict (h : L ⊣ R) : Lᵣ (h := h) ⊣ Rᵣ :=
    h.restrictFullyFaithful (AusProp h).fullyFaithfulι (BasProp h).fullyFaithfulι comm1 comm2

instance (X : (AusProp h).FullSubcategory) : IsIso ((AusBas.Restrict h).unit.app X) := by
  apply (isIso_iff_of_reflects_iso _ (AusProp h).ι).mp
  unfold AusBas.Restrict
  erw [Adjunction.map_restrictFullyFaithful_unit_app]
  dsimp [comm1, comm2, ObjectProperty.liftCompιIso,
    ObjectProperty.lift, ObjectProperty.ι, Lᵣ, Rᵣ]
  simpa only [AusProp, CategoryTheory.Functor.map_id, comp_id] using X.property

instance (Y : (BasProp h).FullSubcategory) : IsIso ((AusBas.Restrict h).counit.app Y) := by
  apply (isIso_iff_of_reflects_iso _ (BasProp h).ι).mp
  unfold AusBas.Restrict
  erw [Adjunction.map_restrictFullyFaithful_counit_app]
  dsimp [comm1, comm2, ObjectProperty.liftCompιIso,
    ObjectProperty.lift, ObjectProperty.ι, Lᵣ, Rᵣ]
  simpa only [BasProp, CategoryTheory.Functor.map_id, id_comp] using Y.property

/-- The equivalence induced by the adjunction on its Auslander and Bass classes. -/
noncomputable def AusBas.equivalence (h : L ⊣ R) : Aus h ≌ Bas h :=
  (AusBas.Restrict h).toEquivalence

