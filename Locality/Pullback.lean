/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module

public import Locality.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback


/-!
# Pullback locality relations

A monomorphism pulled back along a map out of a tensor square defines a locality whenever the
flip restricts. Equivariance gives a sufficient condition.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits
open scoped MonoidalCategory Loc

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable [Limits.HasPullbacks C]

namespace Locality

variable {X Y : C} (g : X ⊗ X ⟶  Y) (i : MonoOver Y)

/-- The monomorphism obtained by pulling back `i` along `g`. -/
noncomputable abbrev Pullback.rel : MonoOver (X ⊗ X) :=
  ⟨.mk <| pullback.fst g i.arrow, pullback.fst_of_mono⟩

variable {g i}

noncomputable def GenPullback (h : Restricts (β_ X X).hom (Pullback.rel g i) (Pullback.rel g i)) :
  Locality X := ⟨Pullback.rel g i, h⟩

/-- An equivariant map into a monomorphism stable under `t` induces a pullback locality. -/
noncomputable def GenPullback.ofHom (t : Y ⟶ Y) (ht : Restricts t i i)
    (hg : (β_ X X).hom ≫ g = g ≫ t) : Locality X where
  rel := Pullback.rel g i
  restricts := by
    obtain ⟨u⟩ := ht
    refine ⟨Over.homMk
      (pullback.map _ _ _ _ (β_ X X).hom u.left t hg.symm u.w.symm) ?_⟩
    simp [pullback.map, Pullback.rel]

/-- Pull back a locality relation along the tensor square of `f`. -/
noncomputable def Pullback (L : Locality Y) (f : X ⟶ Y) : Locality X :=
  GenPullback.ofHom (β_ Y Y).hom L.restricts (BraidedCategory.braiding_naturality f f).symm
end Locality

namespace Loc

variable {X Y : C} {g : X ⊗ X ⟶  Y} {i : MonoOver Y}

noncomputable def GenPullback
    (h : Restricts (β_ X X).hom (Locality.Pullback.rel g i) (Locality.Pullback.rel g i)) :
    Loc C where
  obj := X
  locality := Locality.GenPullback h

noncomputable def GenPullback.ofHom (t : Y ⟶ Y) (ht : Restricts t i i)
    (hg : (β_ X X).hom ≫ g = g ≫ t) : Loc C where
  obj := X
  locality := Locality.GenPullback.ofHom t ht hg

noncomputable def Pullback (L : Locality Y) (f : X ⟶  Y) : Loc C where
  obj := X
  locality := L.Pullback f

end Loc
