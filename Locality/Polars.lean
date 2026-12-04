/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Limits.Shapes.Equivalence
public import Locality.Defs
public import Locality.Restricts

/-!
# Polars and relative localities

Polars are terminal objects in the full subcategories of admissible slice arrows. Symmetry
identifies left and right admissibility. Relative localities require polars to come from a
second category.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Category MonoOver Limits
open scoped MonoidalCategory

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable {X : C} (L : Locality X) (A : MonoOver X)

namespace Locality

/-- An arrow is left admissible if its tensor with `A` factors through the locality relation. -/
def IsAdmissible : ObjectProperty (Over X) :=
  fun j ↦ Nonempty (Over.tensor j A.obj ⟶  L.rel.obj)

/-- An arrow is right admissible if `A` tensored with it factors through the locality relation. -/
def IsRightAdmissible : ObjectProperty (Over X) :=
  fun j ↦ Nonempty (Over.tensor A.obj j ⟶  L.rel.obj)

abbrev Admissible := (L.IsAdmissible A).FullSubcategory

abbrev RightAdmissible := (L.IsRightAdmissible A).FullSubcategory

/-- The terminal left-admissible arrow, when it exists. -/
noncomputable abbrev Polar [HasTerminal (L.Admissible A)] :=
  ⊤_ (L.Admissible A)

noncomputable abbrev RightPolar [HasTerminal (L.RightAdmissible A)]  :=
  ⊤_ (L.RightAdmissible A)

variable {A L}

theorem admissible_iff_rightAdmissible (j : Over X) :
    L.IsAdmissible A j ↔ L.IsRightAdmissible A j := by
  constructor
  · intro h
    obtain ⟨u⟩ := h
    obtain ⟨v⟩ := L.restricts
    constructor
    refine Over.homMk ?_ ?_
    · exact (β_ A.obj.left j.left).hom ≫ u.left ≫ v.left
    · simp [assoc, v.w]
  · intro h
    obtain ⟨u⟩ := h
    obtain ⟨v⟩ := L.restricts
    constructor
    refine Over.homMk ?_ ?_
    · exact (β_ j.left A.obj.left).hom ≫ u.left ≫ v.left
    · simp [assoc, v.w]

def PolarEquiv : CategoryTheory.Equivalence (L.Admissible A) (L.RightAdmissible A) where
  functor := {
    obj j := ⟨j.obj, (admissible_iff_rightAdmissible j.obj).mp j.property⟩
    map f := ⟨f.hom⟩
  }
  inverse := {
    obj j := ⟨j.obj, (admissible_iff_rightAdmissible j.obj).mpr j.property⟩
    map f := ⟨f.hom⟩
  }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

theorem hasTerminal_admissible_iff_rightAdmissible :
    HasTerminal (L.Admissible A) ↔ HasTerminal (L.RightAdmissible A) :=
  (PolarEquiv (L := L) (A := A)).hasTerminal_iff

noncomputable def polarIsoRightPolar
    [HasTerminal (L.Admissible A)] [HasTerminal (L.RightAdmissible A)] :
    (L.Polar A).obj ≅ (L.RightPolar A).obj :=
  (L.IsRightAdmissible A).ι.mapIso
    (PreservesTerminal.iso (PolarEquiv (L := L) (A := A)).functor)

namespace Admissible

variable (j : L.Admissible A) (f : Over j.obj.left)

def comp_admissible : L.Admissible A := by
  fconstructor
  · exact .mk (f.hom ≫ j.obj.hom)
  · let ⟨u, _, h⟩ := j.property
    simp at u h
    constructor
    refine Over.homMk ?f ?w
    · simp
      use f.hom ▷ A.obj.left ≫ u
    · simp [tensorHom_def, h]

@[simp]
lemma comp_left : (j.comp_admissible f).obj.left = f.left := rfl

@[simp]
lemma comp_hom  : (j.comp_admissible f).obj.hom = f.hom ≫ j.obj.hom := rfl

theorem Polar_mono [HasTerminal (L.Admissible A)] : Mono (L.Polar A).obj.hom := by
  constructor
  intro Z f g h
  let w : (L.Polar A).comp_admissible (.mk f) ⟶  L.Polar A := by
    constructor
    apply Over.homMk f
  let v : (L.Polar A).comp_admissible (.mk f) ⟶  L.Polar A := by
    constructor
    refine Over.homMk g (by simp [← h])
  cases ObjectProperty.hom_ext_iff.mp (terminalIsTerminal.hom_ext w v)
  rfl

end Admissible

end Locality

namespace Loc

variable {D} [Category D]
variable (G : D ⥤ C)

/-- Every monomorphism into `G.obj Y` has a polar represented by the image under `G` of a
monomorphism into `Y`. -/
def IsRelative {Y : D} (L : Locality (G.obj Y)) : Prop :=
  ∀ i : MonoOver (G.obj Y), ∃ j : MonoOver Y, ∃ h : L.IsAdmissible i ((Over.post G).obj j.obj),
    Nonempty (IsTerminal (⟨_ , h⟩ : L.Admissible i))

structure Relative where
  obj : D
  locality : Locality (G.obj obj)
  isRelative : IsRelative G locality

namespace Relative 

abbrev toLoc (R : Relative G) : Loc C := ⟨G.obj R.obj, R.locality⟩

@[ext]
structure Hom (A B : Relative G)  where
  hom : A.obj ⟶  B.obj
  is_locHom : Loc.IsHom (X := A.toLoc) (Y := B.toLoc) (G.map hom)

abbrev Hom.locHom {A B : Relative G} (f : Hom G A B) : Loc.Hom A.toLoc B.toLoc :=
  ⟨G.map f.hom, f.is_locHom⟩

instance : Category (Relative G) where
  Hom := Hom G
  id A := {
    hom := 𝟙 A.obj
    is_locHom := by
      refine ⟨Over.homMk (𝟙 _) ?_⟩
      simp
  }
  comp f g := {
    hom := f.hom ≫ g.hom
    is_locHom := by
      simpa [Loc.IsHom, CategoryStruct.comp, Hom.locHom] using
        (CategoryStruct.comp (obj := Loc C) f.locHom g.locHom).restricts
  }
  id_comp f := by
    apply Hom.ext
    exact Category.id_comp f.hom
  comp_id f := by
    apply Hom.ext
    exact Category.comp_id f.hom
  assoc f g h := by
    apply Hom.ext
    exact Category.assoc f.hom g.hom h.hom
end Relative
end Loc
