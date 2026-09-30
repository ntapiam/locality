import Locality.Defs
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Basic.Real.Basic

open CategoryTheory Category MonoidalCategory
open scoped MonoidalCategory Loc

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]

namespace Loc.Hom

abbrev summable {X Y : Loc C} (f g : X ⟶ₗ Y) := Restricts (f ⊗ₘ g) X.rel Y.rel

lemma summable_braiding {X Y : Loc C} {f g : X ⟶ₗ Y} (h : summable f g) :
    Restricts (g ⊗ₘ f) X.rel Y.rel := by
  obtain ⟨u⟩ := h
  obtain v := Y.restriction
  obtain w := X.restriction
  
  exact ⟨Over.homMk (w.left ≫ u.left ≫ v.left)⟩
  
variable [EnrichedOrdinaryCategory (ModuleCat ℝ) C]

def sum {X Y : Loc C} {f g : X ⟶ₗ Y} (h : Loc.Hom.summable f g) : X ⟶ₗ Y where
  hom := (eHomEquiv (ModuleCat ℝ)).symm (eHomEquiv (ModuleCat ℝ) f.hom + eHomEquiv (ModuleCat ℝ)
  g.hom)
  restricts := sorry

def Strong (X : Loc C) := {f : X ⟶ₗ X | summable f (𝟙 X)}

namespace Strong

variable {X : Loc C}

lemma sum (f g : Strong X) : summable f.val g.val := by
  obtain ⟨u⟩ := f.property
  obtain ⟨v⟩ := summable_braiding g.property
  exact ⟨Over.homMk (u.left ≫ v.left) (w := by simp [CategoryStruct.id,
  MonoidalCategory.tensorHom_def])⟩

instance : Zero (Strong X) where
  zero := {
    val := {
      hom := (eHomEquiv (ModuleCat ℝ)).symm 0,
      restricts := sorry
    }
    property := ⟨Over.homMk ((eHomEquiv (ModuleCat ℝ)).symm 0)⟩
      
  }

instance : Add (Strong X) where
  add f g := {
    val := Loc.Hom.sum (sum f g)
    property := sorry
  }

instance : AddCommMonoid (Strong X) where
  add_assoc a b c := by



end Loc.Hom
