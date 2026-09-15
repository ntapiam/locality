import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Subobject.FactorThru

open CategoryTheory MonoidalCategory MonoOver

variable {C} [Category C]

section mathlib

variable [MonoidalCategory C]
variable [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
variable [∀ X : C, (tensorRight X).PreservesMonomorphisms] 

instance [BraidedCategory C] {X₁ X₂ Y₁ Y₂ : C} : IsIso (tensorμ X₁ X₂ Y₁ Y₂) where
  out := by
    use tensorδ X₁ X₂ Y₁ Y₂
    simp

instance {X Y Z : C} (f : X ⟶  Y) [Mono f] : Mono (f ▷ Z) := by
  rw [← curriedTensor_map_app, ← Functor.flip_obj_map]
  infer_instance

instance {X Y Z : C} (f : X ⟶  Y) [Mono f] : Mono (Z ◁ f) := by
  rw [← curriedTensor_obj_map]
  infer_instance

instance {X₁ X₂ : C} {Y₁ Y₂ : C} (f : X₁ ⟶  Y₁) (g : X₂ ⟶  Y₂) [Mono f] [Mono g] :
    Mono (f ⊗ₘ g) := by
  rw [tensorHom_def]
  infer_instance

end mathlib

def Restricts {X Y : C} (f : X ⟶  Y) (A : MonoOver X) (B : MonoOver Y) :=
  ∃ g : (A : C) ⟶  (B : C), A.arrow ≫ f = g ≫ B.arrow

namespace Restricts

variable {X Y Z : C} {R : MonoOver X} {S : MonoOver Y} (f : X ⟶  Y)

theorem to_map [Mono f] : Restricts f R ((map f).obj R) := by
  use 𝟙 (R : C)
  simp
  
theorem target_eq {S' : MonoOver Y} (f : X ⟶  Y) (h : Restricts f R S) 
    (h_eq : S = S') : Restricts f R S' := by simpa [h_eq] using h

lemma def_eq (A : MonoOver X) (B : MonoOver Y) :
    Restricts f A B = ∃ g : (A : C) ⟶  (B : C), A.arrow ≫ f = g ≫ B.arrow := rfl

section tensor

variable [MonoidalCategory C]
variable [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
variable [∀ X : C, (tensorRight X).PreservesMonomorphisms]
variable {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} {R₁ : MonoOver X₁} {R₂ : MonoOver X₂} {S₁ : MonoOver Y₁}
  {S₂ : MonoOver Y₂} {f : X₁ ⟶  Y₁} {g : X₂ ⟶  Y₂} 

theorem tensor_equiv (hr₁ : Restricts f R₁ S₁) (hr₂ : Restricts g R₂ S₂) (e₁ : X₁ ⊗ X₂ ≅ Z₁)
    (e₂ : Y₁ ⊗ Y₂ ≅ Z₂) :
    Restricts (e₁.inv ≫ (f ⊗ₘ g) ≫ e₂.hom) (mk ((R₁.arrow ⊗ₘ R₂.arrow) ≫ e₁.hom))
      (mk ((S₁.arrow ⊗ₘ S₂.arrow) ≫ e₂.hom)) := by
  obtain ⟨f', hf'⟩ := hr₁
  obtain ⟨g', hg'⟩ := hr₂
  use f' ⊗ₘ g'
  simp [hf', hg']

lemma tensor (hr₁ : Restricts f R₁ S₁) (hr₂ : Restricts g R₂ S₂) :
    Restricts (f ⊗ₘ g) (mk (R₁.arrow ⊗ₘ R₂.arrow)) (mk (S₁.arrow ⊗ₘ S₂.arrow)) := by
  simpa using tensor_equiv (Z₁ := X₁ ⊗ X₂) (Z₂ := Y₁ ⊗ Y₂) hr₁ hr₂ (Iso.refl _) (Iso.refl _)

end tensor

end Restricts
