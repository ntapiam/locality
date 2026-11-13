module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Locality.Defs
public import Locality.Restricts

@[expose] public section

open CategoryTheory MonoidalCategory Category MonoOver
open scoped MonoidalCategory

variable {C} [Category C] [MonoidalCategory C]

abbrev Over.tensor {Y Z : C} (A : Over Y) (B : Over Z) : Over (Y ⊗ Z) := Over.mk (A.hom ⊗ₘ B.hom)

@[simp]
lemma Over.tensor.left {Y Z : C} {A : Over Y} {B : Over Z} :
    (Over.tensor A B).left = A.left ⊗ B.left := rfl

@[simp]
lemma Over.tensor.hom {Y Z : C} {A : Over Y} {B : Over Z} :
    (Over.tensor A B).hom = A.hom ⊗ₘ B.hom := rfl

variable [SymmetricCategory C] {X : Loc C} (A : MonoOver X.obj)

def IsLeftAdmissible : ObjectProperty (Over X.obj) :=
  fun j ↦ Nonempty (Over.tensor j A.obj ⟶  X.rel.obj)

abbrev LeftAdmissible := (IsLeftAdmissible A).FullSubcategory

noncomputable abbrev Polar [Limits.HasTerminal (LeftAdmissible A)] :=
  ⊤_ (LeftAdmissible A)

variable {A} (j : LeftAdmissible A) (f : Over j.obj.left)

def LeftAdmissible.comp_admissible : LeftAdmissible A := by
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
lemma LeftAdmissible.comp_left : (j.comp_admissible f).obj.left = f.left := rfl

@[simp]
lemma LeftAdmissible.comp_hom  : (j.comp_admissible f).obj.hom = f.hom ≫ j.obj.hom := rfl

theorem Polar_mono [Limits.HasTerminal (LeftAdmissible A)] : Mono (Polar A).obj.hom := by
  constructor
  intro Z f g h
  let w : (Polar A).comp_admissible (.mk f) ⟶  Polar A := by
    constructor
    apply Over.homMk f
  let v : (Polar A).comp_admissible (.mk f) ⟶  Polar A := by
    constructor
    refine Over.homMk g (by simp [← h])
  cases ObjectProperty.hom_ext_iff.mp (Limits.terminalIsTerminal.hom_ext w v)
  rfl

namespace Loc

variable {D} [Category D]
variable (G : D ⥤ C) [G.PreservesMonomorphisms]
variable (X)

structure IsRelative (Y : D) : Prop where
  obj_eq : X.obj = G.obj Y
  property : ∀ A : Subobject X.obj, ∃ B : Subobject Y,
    (Subobject.map (eqToHom obj_eq)).obj (LeftPolar A) = .mk (G.map B.arrow)

structure Relative where
  obj : D
  toLoc : Loc C
  [complete : CompleteSemilatticeSup (Subobject toLoc.obj)]
  isRelative : IsRelative toLoc G obj

attribute [instance] Relative.complete

@[simp]
lemma Relative.obj_eq {A : Relative G} : A.toLoc.obj = G.obj A.obj := A.isRelative.obj_eq

structure Relative.Hom (A B : Relative G)  where
  hom : A.obj ⟶  B.obj
  locHom : Loc.Hom A.toLoc B.toLoc
  eq : G.map hom = (eqToHom' A.isRelative.obj_eq) ≫ locHom.hom ≫ (eqToHom B.isRelative.obj_eq)

instance : Category (Relative G) where
  Hom := Relative.Hom G
  id X := {
    hom := 𝟙 (X.obj)
    locHom := 𝟙 (X.toLoc)
    eq := by simp [CategoryStruct.id]
  }
  comp f g := {
    hom := f.hom ≫ g.hom
    locHom := CategoryStruct.comp (obj := Loc C) f.locHom g.locHom
    eq := by
      simp only [CategoryStruct.comp, assoc, G.map_comp]
      rw [f.eq, g.eq]
      simp
  }

end Loc
