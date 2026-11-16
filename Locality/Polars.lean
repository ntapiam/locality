module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Locality.Defs
public import Locality.Restricts

@[expose] public section

open CategoryTheory MonoidalCategory Category MonoOver Limits
open scoped MonoidalCategory

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable {X : C} (L : Locality X) (A : MonoOver X)

def Locality.IsAdmissible : ObjectProperty (Over X) :=
  fun j ↦ Nonempty (Over.tensor j A.obj ⟶  L.rel.obj)

abbrev Locality.Admissible := (L.IsAdmissible A).FullSubcategory

noncomputable abbrev Locality.Polar [HasTerminal (L.Admissible A)] :=
  ⊤_ (L.Admissible A)

variable {A L} (j : L.Admissible A) (f : Over j.obj.left)

def Locality.Admissible.comp_admissible : L.Admissible A := by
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
lemma Admissible.comp_left : (j.comp_admissible f).obj.left = f.left := rfl

@[simp]
lemma Admissible.comp_hom  : (j.comp_admissible f).obj.hom = f.hom ≫ j.obj.hom := rfl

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

namespace Loc

variable {D} [Category D]
variable (G : D ⥤ C)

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
