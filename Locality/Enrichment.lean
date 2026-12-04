/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module

public import Locality.Defs
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Locality enrichment

The hom-spaces of a monoidal linear category carry locality relations defined by factorization.
These hom-localities enrich the ambient category, and their self-local vectors recover locality
morphisms.
-/

@[expose] public section

namespace Loc

open CategoryTheory MonoidalCategory TensorProduct MonoidalPreadditive Preadditive
open scoped MonoidalCategory TensorProduct

variable {C} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {𝕜} [Field 𝕜] [Linear 𝕜 C] [MonoidalLinear 𝕜 C]

/-- Linearize tensoring two morphisms and precompose with the source relation. -/
def Ψ {X Y : Loc C} : (X.obj ⟶  Y.obj) ⊗[𝕜] (X.obj ⟶  Y.obj) →ₗ[𝕜] (X.rel.obj.left ⟶  Y.obj ⊗ Y.obj)
:= by
  refine lift <| LinearMap.mk₂ 𝕜 (fun f g ↦ X.rel.arrow ≫ (f ⊗ₘ g)) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp [tensorHom_def]

abbrev ι {X Y : Loc C} :
    (X.rel.obj.left ⟶  Y.rel.obj.left) →ₗ[𝕜] (X.rel.obj.left ⟶  Y.obj ⊗ Y.obj) :=
  Linear.rightComp 𝕜 X.rel.obj.left Y.rel.arrow 

/-- The subspace of tensors whose induced map factors through the target relation. -/
def homLocRel {X Y : Loc C} : Submodule 𝕜 ((X.obj ⟶  Y.obj) ⊗[𝕜] (X.obj ⟶  Y.obj)) :=
  ι.range.comap Ψ

theorem tmul_mem_homLoc_iff {X Y : Loc C} {f g : X.obj ⟶  Y.obj} :
    f ⊗ₜ[𝕜] g ∈ homLocRel ↔ Restricts (f ⊗ₘ g) X.rel Y.rel := by
  constructor
  · rintro ⟨u, h⟩
    exact ⟨Over.homMk u h⟩
  · rintro ⟨h⟩
    exact ⟨h.left, h.w⟩

def homLocality (X Y : Loc C) : Locality (ModuleCat.of 𝕜 (X.obj ⟶  Y.obj)) where
  rel := .mk (hf := (ModuleCat.mono_iff_injective _).mpr homLocRel.subtype_injective)
    (ModuleCat.ofHom homLocRel.subtype)
  restricts := by
    obtain ⟨s⟩ := X.restricts
    obtain ⟨r⟩ := Y.restricts
    let b := (TensorProduct.comm 𝕜 (X.obj ⟶ Y.obj) (X.obj ⟶ Y.obj)).toLinearMap
    have hb : Ψ.comp b = (Linear.leftComp 𝕜 _ s.left).comp
        ((Linear.rightComp 𝕜 _ (β_ Y.obj Y.obj).hom).comp Ψ) := by
      exact TensorProduct.ext' fun _ _ => by
        simp [b, Ψ, BraidedCategory.braiding_naturality, reassoc_of% s.w]
    refine ⟨Over.homMk (ModuleCat.ofHom
      (LinearMap.codRestrict homLocRel (b.comp homLocRel.subtype) ?_)) rfl⟩
    rintro ⟨t, a, ha⟩
    refine ⟨s.left ≫ a ≫ r.left, ?_⟩
    simpa [← ha, r.w] using (LinearMap.congr_fun hb t).symm
      
def homLoc (X Y : Loc C) : Loc (ModuleCat 𝕜) where
  obj := ↧(X.obj ⟶  Y.obj)
  locality := homLocality X Y

/-- A vector is self-local if its tensor square belongs to the relation. -/
abbrev homLoc.selfLocal {X : Loc (ModuleCat 𝕜)} (v : X.obj) :=
  v ⊗ₜ[𝕜] v ∈ X.rel.arrow.hom.range

theorem selfLocal_mem_iff {X Y : Loc C} {f : X.obj ⟶  Y.obj} : f ⊗ₜ[𝕜] f ∈ homLocRel ↔ IsHom f :=
  tmul_mem_homLoc_iff

theorem selfLocal_iff_isHom {X Y : Loc C} {f : (homLoc (𝕜 := 𝕜) X Y).obj} :
    homLoc.selfLocal f ↔ IsHom f := (congrArg (fun S => f ⊗ₜ[𝕜] f ∈ S)
  (Submodule.range_subtype homLocRel)).to_iff.trans selfLocal_mem_iff

section LocAmb

variable (𝕜 C)

/-- The objects of the ambient category enriched in categorical locality vector spaces. -/
structure LocAmb where
  toLoc : Loc C

namespace LocAmb

open ModuleCat LinearMap

variable {𝕜 C}

instance : EnrichedCategory (Loc (ModuleCat 𝕜)) (LocAmb C) where
  Hom X Y := homLoc X.toLoc Y.toLoc
  id X := {
    hom := ofHom (toSpanSingleton 𝕜 _ (𝟙 X.toLoc.obj))
    restricts := by
      apply (tmul_mem_homLoc_iff (𝕜 := 𝕜)).mp
      fconstructor
      · apply ofHom
        simp [MonoidalCategory.tensorUnit_carrier]
        refine (toSpanSingleton 𝕜 _ ⟨((𝟙 X.toLoc.obj) ⊗ₜ[𝕜] (𝟙 X.toLoc.obj)), ?_⟩).comp
          (TensorProduct.lid 𝕜 𝕜).toLinearMap
        exact tmul_mem_homLoc_iff.mpr (𝟙 X.toLoc : X.toLoc ⟶  X.toLoc).restricts
      · apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        show (a * b) • ((𝟙 X.toLoc.obj) ⊗ₜ[𝕜] (𝟙 X.toLoc.obj)) =
          (a • 𝟙 X.toLoc.obj) ⊗ₜ[𝕜] (b • 𝟙 X.toLoc.obj)
        simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  }
  comp X Y Z := {
    hom := ofHom <| lift (Linear.comp X.toLoc.obj Y.toLoc.obj Z.toLoc.obj)
    restricts := by
      apply (tmul_mem_homLoc_iff (𝕜 := 𝕜)).mp
      let c := lift (Linear.comp (S := 𝕜) X.toLoc.obj Y.toLoc.obj Z.toLoc.obj)
      let θ := lift <| LinearMap.compl₁₂
        (Linear.comp (S := 𝕜) (Y.toLoc.obj ⊗ Y.toLoc.obj) (Z.toLoc.obj ⊗ Y.toLoc.obj)
          (Z.toLoc.obj ⊗ Z.toLoc.obj))
        ((tensorRight Y.toLoc.obj).mapLinearMap 𝕜) ((tensorLeft Z.toLoc.obj).mapLinearMap 𝕜)
      have hθ : Ψ (X := Y.toLoc) (Y := Z.toLoc) =
          (Linear.leftComp 𝕜 _ Y.toLoc.rel.arrow).comp θ :=
        TensorProduct.ext' fun f g =>
          congrArg (Y.toLoc.rel.arrow ≫ ·) (tensorHom_def f g)
      have hm : Ψ.comp ((TensorProduct.map c c).comp
          (tensorμ (of 𝕜 _) (of 𝕜 _) (of 𝕜 _) (of 𝕜 _)).hom) =
          (lift (Linear.comp _ _ _)).comp (TensorProduct.map Ψ θ) :=
        TensorProduct.ext_fourfold' fun f g h k => by
          show X.toLoc.rel.arrow ≫ ((f ≫ h) ⊗ₘ (g ≫ k)) =
            (X.toLoc.rel.arrow ≫ (f ⊗ₘ g)) ≫ (h ▷ Y.toLoc.obj ≫ Z.toLoc.obj ◁ k)
          simp [← tensorHom_def, ← tensorHom_comp_tensorHom]
      let d := ((homLoc (𝕜 := 𝕜) X.toLoc Y.toLoc ⊗ homLoc Y.toLoc Z.toLoc).rel.arrow ≫
        (ofHom c ⊗ₘ ofHom c)).hom
      have hd : (homLocRel (X := X.toLoc) (Y := Z.toLoc)).mkQ.comp d = 0 := by
        refine TensorProduct.ext' fun p q => ?_
        obtain ⟨p, a, ha⟩ := p
        obtain ⟨q, b, hb⟩ := q
        rw [hθ] at hb
        refine (Submodule.Quotient.mk_eq_zero _).2 ⟨a ≫ b, ?_⟩
        exact (Category.assoc a b Z.toLoc.rel.arrow).trans
          ((congrArg (a ≫ ·) hb).trans
            ((Category.assoc a Y.toLoc.rel.arrow (θ q)).symm.trans
              ((congrArg (· ≫ θ q) ha).trans
                (LinearMap.congr_fun hm (p ⊗ₜ[𝕜] q)).symm)))
      fconstructor
      · exact ofHom (codRestrict homLocRel d
          (fun t => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hd t)))
      · rfl
  }
  id_comp X Y := by
    apply Loc.Hom.ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun f => ?_
    show ((1 : 𝕜) • 𝟙 X.toLoc.obj) ≫ f = f
    rw [one_smul]
    exact Category.id_comp f
  comp_id X Y := by
    apply Loc.Hom.ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun f => ?_
    show f ≫ ((1 : 𝕜) • 𝟙 Y.toLoc.obj) = f
    rw [one_smul]
    exact Category.comp_id f
  assoc W X Y Z := by
    apply Loc.Hom.ext
    apply ModuleCat.hom_ext
    exact TensorProduct.ext_threefold' fun f g h => Category.assoc f g h

end LocAmb

end LocAmb
