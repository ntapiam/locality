import Locality.Defs

open CategoryTheory Category
open scoped MonoidalCategory

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable {X : Loc C}

def LeftPolars (Y : Subobject X.obj) :=
  {Z : Subobject X.obj | X.rel.Factors (Y.arrow ⊗ₘ Z.arrow)} 

def RightPolars (Y : Subobject X.obj) :=
  {Z : Subobject X.obj | X.rel.Factors (Z.arrow ⊗ₘ Y.arrow)} 

lemma Polars.leftPolars_eq_rightPolars {Y : Subobject X.obj} : LeftPolars Y = RightPolars Y := by
  ext Z
  constructor
  all_goals
    intro hz
    obtain ⟨u, hu⟩ := hz
    obtain ⟨g, _ ,w⟩ := X.restricts
  · use (β_ (Z : C) Y).hom ≫ u ≫ g
    apply (Iso.cancel_iso_hom_left (β_ _ _) _ _).mp
    simp_all [← BraidedCategory.braiding_naturality, ← assoc]
    rw [assoc, w, ← assoc, hu]
  · use (β_ (Y : C) Z).hom ≫ u ≫ g
    apply (Iso.cancel_iso_hom_left (β_ _ _) _ _).mp
    simp_all [← BraidedCategory.braiding_naturality, ← assoc]
    rw [assoc, w, ← assoc, hu]
    
variable [CompleteSemilatticeSup (Subobject X.obj)]

def LeftPolar (Y : Subobject X.obj) : Subobject X.obj := sSup (LeftPolars Y)

def RightPolar (Y : Subobject X.obj) : Subobject X.obj := sSup (RightPolars Y)

lemma Polars.leftPolar_eq_rightPolar {Y : Subobject X.obj} : LeftPolar Y = RightPolar Y := by
  apply congrArg sSup
  exact leftPolars_eq_rightPolars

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
