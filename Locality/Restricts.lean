/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.FactorThru

/-!
# Restriction of morphisms

A morphism restricts between two monomorphisms when its composite with the source
monomorphism factors through the target monomorphism. These factorizations can be tensored.
-/

@[expose] public section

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

/-- Tensor two slice arrows to obtain an arrow into the tensor product of their targets. -/
abbrev Over.tensor {Y Z : C} (A : Over Y) (B : Over Z) : Over (Y ⊗ Z) := Over.mk (A.hom ⊗ₘ B.hom)

abbrev Over.Hom.tensor {Y Z : C} {A A' : Over Y} {B B' : Over Z} (f : A ⟶  A')
  (g : B ⟶  B') : Over.tensor A B ⟶  Over.tensor A' B' := Over.homMk (f.left ⊗ₘ g.left)

omit [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms] in
@[simp]
lemma Over.tensor.left {Y Z : C} {A : Over Y} {B : Over Z} :
    (Over.tensor A B).left = A.left ⊗ B.left := rfl

omit [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms] in
@[simp]
lemma Over.tensor.hom {Y Z : C} {A : Over Y} {B : Over Z} :
    (Over.tensor A B).hom = A.hom ⊗ₘ B.hom := rfl

abbrev MonoOver.tensor {X Y : C} (A : MonoOver X) (B : MonoOver Y) : MonoOver (X ⊗ Y) := MonoOver.mk (A.arrow ⊗ₘ B.arrow)

end mathlib

/-- The existence of a factorization through `B` after postcomposing `A` with `f`. -/
abbrev Restricts {X Y : C} (f : X ⟶  Y) (A : MonoOver X) (B : MonoOver Y) :=
  Nonempty ((Over.map f).obj A.obj ⟶  B.obj)

namespace Restricts

variable {X Y Z : C} {R : MonoOver X} {S : MonoOver Y} (f : X ⟶  Y)

section tensor

variable [MonoidalCategory C]
variable [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
variable [∀ X : C, (tensorRight X).PreservesMonomorphisms]
variable {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} {R₁ : MonoOver X₁} {R₂ : MonoOver X₂} {S₁ : MonoOver Y₁}
  {S₂ : MonoOver Y₂} {f : X₁ ⟶  Y₁} {g : X₂ ⟶  Y₂} 

lemma tensor (hr₁ : Restricts f R₁ S₁) (hr₂ : Restricts g R₂ S₂) :
    Restricts (f ⊗ₘ g) (mk (R₁.arrow ⊗ₘ R₂.arrow)) (mk (S₁.arrow ⊗ₘ S₂.arrow)) := by
  obtain ⟨u, _, _⟩ := hr₁
  obtain ⟨v, _, _⟩ := hr₂
  exact ⟨Over.homMk (u ⊗ₘ v)⟩
  
end tensor

end Restricts
