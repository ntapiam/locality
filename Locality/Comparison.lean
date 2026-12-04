/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Locality.Defs
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Comparison of locality vector spaces

Taking the span of the related pure tensors is left adjoint to taking the inverse image of
a categorical locality relation along the pure tensor map.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory TensorProduct

universe u

/-- A vector space with a symmetric relation whose singleton polars are subspaces. -/
structure SetLocVect (𝕜 : Type u) [Field 𝕜] where
  obj : ModuleCat.{u} 𝕜
  polar : obj → Submodule 𝕜 obj
  symm {x y : obj} : y ∈ polar x → x ∈ polar y

namespace SetLocVect

variable {𝕜 : Type u} [Field 𝕜]

/-- The polar of a subset, given by the intersection of its singleton polars. -/
def polarSet (V : SetLocVect 𝕜) (S : Set V.obj) : Submodule 𝕜 V.obj :=
  ⨅ s : S, V.polar s

@[ext] structure Hom (V W : SetLocVect 𝕜) where
  hom : V.obj ⟶ W.obj
  map_mem {x y : V.obj} : y ∈ V.polar x → hom y ∈ W.polar (hom x)

instance : Category (SetLocVect 𝕜) where
  Hom := Hom
  id V := ⟨𝟙 V.obj, fun h => h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun h => g.map_mem (f.map_mem h)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

private theorem restricts_iff_range {M N : ModuleCat.{u} 𝕜}
    {A : MonoOver M} {B : MonoOver N} {f : M ⟶ N} :
    Restricts f A B ↔ A.arrow.hom.range ≤ B.arrow.hom.range.comap f.hom := by
  constructor
  · rintro ⟨v⟩ _ ⟨x, rfl⟩
    exact ⟨v.left x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom v.w) x⟩
  · intro h
    let e := LinearEquiv.ofInjective B.arrow.hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
    let v := LinearMap.codRestrict B.arrow.hom.range (f.hom.comp A.arrow.hom)
      (fun x => h ⟨x, rfl⟩)
    refine ⟨Over.homMk (ModuleCat.ofHom (e.symm.toLinearMap.comp v)) ?_⟩
    exact ModuleCat.hom_ext (LinearMap.ext fun x => congrArg Subtype.val (e.apply_symm_apply (v x)))

abbrev submoduleRel {M : ModuleCat.{u} 𝕜} (S : Submodule 𝕜 M) : MonoOver M :=
  MonoOver.mk (hf := (ModuleCat.mono_iff_injective _).2 S.subtype_injective) (ModuleCat.ofHom S.subtype)

/-- The submodule spanned by pure tensors of related vectors. -/
def relSpan (V : SetLocVect 𝕜) : Submodule 𝕜 (V.obj ⊗ V.obj : ModuleCat 𝕜) :=
  Submodule.span 𝕜 {t | ∃ x y : V.obj, y ∈ V.polar x ∧ x ⊗ₜ[𝕜] y = t}

abbrev LβObj (V : SetLocVect 𝕜) : Loc (ModuleCat 𝕜) where
  obj := V.obj
  locality := {
    rel := submoduleRel V.relSpan
    restricts := by
      apply restricts_iff_range.mpr
      erw [Submodule.range_subtype V.relSpan]
      rw [relSpan, Submodule.span_le]
      rintro _ ⟨x, y, h, rfl⟩
      apply Submodule.mem_comap.mpr
      erw [ModuleCat.MonoidalCategory.braiding_hom_apply]
      exact Submodule.subset_span ⟨y, x, V.symm h, rfl⟩
  }

abbrev RβObj (V : Loc (ModuleCat 𝕜)) : SetLocVect 𝕜 where
  obj := V.obj
  polar x := V.rel.arrow.hom.range.comap (TensorProduct.mk 𝕜 V.obj V.obj x)
  symm {x y} h := by
    have hi : (β_ V.obj V.obj).hom.hom (x ⊗ₜ[𝕜] y) ∈ V.rel.arrow.hom.range :=
      restricts_iff_range.mp V.restricts h
    apply Submodule.mem_comap.mpr
    rw [TensorProduct.mk_apply]
    erw [← ModuleCat.MonoidalCategory.braiding_hom_apply (M := V.obj) (N := V.obj) x y]
    exact hi

theorem linearize_iff {V : SetLocVect 𝕜} {W : Loc (ModuleCat 𝕜)} (f : V.obj ⟶ W.obj) :
    Restricts (f ⊗ₘ f) (submoduleRel V.relSpan) W.rel ↔
      ∀ x y : V.obj, y ∈ V.polar x → f y ∈ (RβObj W).polar (f x) := by
  rw [restricts_iff_range]
  erw [Submodule.range_subtype V.relSpan]
  rw [relSpan, Submodule.span_le]
  constructor
  · intro h x y hp
    have ht : (f ⊗ₘ f).hom (x ⊗ₜ[𝕜] y) ∈ W.rel.arrow.hom.range :=
      h (a := x ⊗ₜ[𝕜] y) ⟨x, y, hp, rfl⟩
    apply Submodule.mem_comap.mpr
    rw [TensorProduct.mk_apply]
    erw [← ModuleCat.MonoidalCategory.tensorHom_tmul f f x y]
    exact ht
  · rintro h _ ⟨x, y, hp, rfl⟩
    apply Submodule.mem_comap.mpr
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    exact h x y hp

/-- Linearize a set-based locality by taking the span of its related pure tensors. -/
def Lβ : SetLocVect 𝕜 ⥤ Loc (ModuleCat 𝕜) where
  obj := LβObj
  map {V W} f := {
    hom := f.hom
    restricts := (linearize_iff (W := LβObj W) f.hom).2 fun x y h => by
      rw [Submodule.mem_comap, TensorProduct.mk_apply]
      erw [Submodule.range_subtype W.relSpan]
      exact Submodule.subset_span ⟨_, _, f.map_mem h, rfl⟩
  }
  map_id _ := Loc.Hom.ext rfl
  map_comp _ _ := Loc.Hom.ext rfl

/-- Recover a set-based locality by testing pure tensors against the categorical relation. -/
def Rβ : Loc (ModuleCat 𝕜) ⥤ SetLocVect 𝕜 where
  obj := RβObj
  map {V W} f := {
    hom := f.hom
    map_mem {x y} h := by
      have ht : (f.hom ⊗ₘ f.hom).hom (x ⊗ₜ[𝕜] y) ∈ W.rel.arrow.hom.range :=
        restricts_iff_range.mp f.restricts h
      apply Submodule.mem_comap.mpr
      rw [TensorProduct.mk_apply]
      erw [← ModuleCat.MonoidalCategory.tensorHom_tmul f.hom f.hom x y]
      exact ht
  }
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- The comparison adjunction, whose hom-set bijection fixes the underlying linear maps. -/
def betaAdjunction : Lβ (𝕜 := 𝕜) ⊣ Rβ :=
  Adjunction.mkOfHomEquiv {
    homEquiv _ _ := {
      toFun f := ⟨f.hom, fun {x y} => (linearize_iff f.hom).1 f.restricts x y⟩
      invFun f := ⟨f.hom, (linearize_iff f.hom).2 fun _ _ => f.map_mem⟩
      left_inv _ := Loc.Hom.ext rfl
      right_inv _ := Hom.ext rfl
    }
    homEquiv_naturality_left_symm _ _ := Loc.Hom.ext rfl
    homEquiv_naturality_right _ _ := Hom.ext rfl
  }

end SetLocVect
