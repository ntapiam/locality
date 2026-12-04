/-
Copyright (c) 2026 Nikolas Tapia. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module
public import Locality.Defs

/-!
# Functoriality of locality categories

Strong and lax braided functors induce functors on localities using pushforward and pullback.
A monoidal adjunction lifts to these locality functors.
-/

@[expose] public section

namespace Loc

open CategoryTheory Functor LaxMonoidal OplaxMonoidal Category Limits
open scoped MonoidalCategory Loc

variable {C D} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
variable [SymmetricCategory C] [SymmetricCategory D]

/-- Forget the locality relation and keep the underlying object and morphisms. -/
def forget : Loc C ⥤ C where
  obj X := X.obj
  map f := f.hom

def inject : C ⥤ Loc C where
  obj X := {
    obj := X
    locality := {
      rel := .mk (𝟙 (X ⊗ X))
      restricts := ⟨Over.homMk (β_ X X).hom⟩
    }
  }
  map f := {
    hom := f
    restricts := ⟨Over.homMk (f ⊗ₘ f)⟩
  }

instance : Faithful forget (C := Loc C) where
  map_injective h := Hom.ext h

instance : Faithful inject (C := C) where
  map_injective h := by
    cases h
    rfl

instance : Full inject (C := C) where
  map_surjective {X Y} f := by
    let ⟨f, _⟩ := f
    dsimp [inject] at f
    use f
    rfl

/-- Push locality relations forward along a braided functor preserving monomorphisms. -/
def Functorₗ (F : C ⥤ D) [F.Braided] [F.PreservesMonomorphisms] : Loc C ⥤ Loc D where
  obj X := {
    obj := F.obj X.obj
    locality := {
      rel := .mk (F.map X.rel.arrow ≫ (δ F X.obj X.obj))
      restricts := by
        obtain ⟨g⟩ := X.restricts
        refine ⟨Over.homMk (F.map g.left) ?_⟩
        have hg := g.w
        dsimp at hg ⊢
        rw [← assoc, ← F.map_comp, hg]
        simp [map_comp, assoc, map_braiding]
    }
  }
  map f := {
    hom := F.map f
    restricts := by
      obtain ⟨g⟩ := f.restricts
      refine ⟨Over.homMk (F.map g.left) ?_⟩
      have hg := g.w
      dsimp at hg ⊢
      rw [← assoc, ← F.map_comp, hg]
      simp
  }
  map_id := by simp [CategoryStruct.id]
  map_comp := by simp [CategoryStruct.comp]

/-- Pull back the image of a locality relation along the lax monoidal structure map. -/
noncomputable def Functorᵣ (G : D ⥤ C) [G.LaxBraided] [G.PreservesMonomorphisms]
    [HasPullbacks C] : Loc D ⥤ Loc C where
  obj X := 
    {
      obj := G.obj X.obj
      locality := {
        rel := .mk (pullback.snd (G.map X.rel.arrow) (μ G X.obj X.obj))
        restricts := by
          obtain ⟨g⟩ := X.restricts
          refine ⟨Over.homMk (pullback.lift
            (pullback.fst _ _ ≫ G.map g.left)
            (pullback.snd _ _ ≫ (β_ (G.obj X.obj) (G.obj X.obj)).hom) ?_) ?_⟩
          · have hg := g.w
            dsimp at hg ⊢
            rw [assoc, ← G.map_comp, hg, G.map_comp, ← assoc,
              pullback.condition, assoc, LaxBraided.braided, assoc]
          · simp
      }
    }
  map f := {
    hom := G.map f
    restricts := by
      obtain ⟨g⟩ := f.restricts
      refine ⟨Over.homMk (pullback.lift
        (pullback.fst _ _ ≫ G.map g.left)
        (pullback.snd _ _ ≫ (G.map f.hom ⊗ₘ G.map f.hom)) ?_) ?_⟩
      · have hg := g.w
        dsimp at hg ⊢
        rw [assoc, ← G.map_comp, hg, G.map_comp, ← assoc,
          pullback.condition, assoc, ← μ_natural, assoc]
      · simp
  }
  map_id := by simp [CategoryStruct.id]
  map_comp := by simp [CategoryStruct.comp]

namespace Functor

variable {F : C ⥤ D} [F.Braided] [F.PreservesMonomorphisms]
variable {G : D ⥤ C} [G.LaxBraided] [G.PreservesMonomorphisms]

@[simp]
lemma functorₗ_obj {X : Loc C} : ((Functorₗ F).obj X).obj = F.obj X.obj := rfl

@[simp]
lemma functorₗ_map {X Y : Loc C} {f : Hom X Y} : ((Functorₗ F).map f).hom = F.map f.hom := rfl

variable [HasPullbacks C]

@[simp]
lemma functorᵣ_obj {X : Loc D} : ((Functorᵣ G).obj X).obj = G.obj X.obj := rfl

@[simp]
lemma functorᵣ_map {X Y : Loc D} {f : Hom X Y} : ((Functorᵣ G).map f).hom = G.map f.hom := rfl

/-- Lift a monoidal adjunction to the corresponding locality categories. -/
noncomputable def adjoint (h : F ⊣ G) [h.IsMonoidal] : Functorₗ F ⊣ Functorᵣ G :=
  .mkOfHomEquiv {
    homEquiv X Y := {
      toFun f := {
        hom := (h.homEquiv X.obj Y.obj) f.hom
        restricts := by
          obtain ⟨g⟩ := f.restricts
          refine ⟨Over.homMk (pullback.lift
            (h.unit.app X.rel.obj.left ≫ G.map g.left)
            (X.rel.arrow ≫
              ((h.unit.app X.obj ≫ G.map f.hom) ⊗ₘ (h.unit.app X.obj ≫ G.map f.hom))) ?_) ?_⟩
          · have hg := g.w
            dsimp [Functorₗ] at hg ⊢
            erw [assoc, ← G.map_comp, hg]
            simp only [map_comp, assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
            erw [μ_natural, ← h.unit_app_tensor_comp_map_δ_assoc]
            erw [← h.unit_naturality_assoc]
          · dsimp [Functorᵣ]
            erw [pullback.lift_snd, Adjunction.homEquiv_unit]
      }
      invFun f := {
        hom := (h.homEquiv X.obj Y.obj).symm f.hom
        restricts := by
          obtain ⟨g⟩ := f.restricts
          refine ⟨Over.homMk
            (F.map (g.left ≫ pullback.fst _ _) ≫ h.counit.app Y.rel.obj.left) ?_⟩
          have hg := g.w
          dsimp [Functorₗ, Functorᵣ] at hg ⊢
          erw [assoc, ← h.counit_naturality, ← assoc, ← F.map_comp,
            assoc, pullback.condition, ← assoc, hg]
          simp only [map_comp, assoc]
          erw [h.map_μ_comp_counit_app_tensor, ← δ_natural_assoc,
            MonoidalCategory.tensorHom_comp_tensorHom]
          simp only [Adjunction.homEquiv_counit]
      }
      left_inv f := by
        apply Hom.ext
        exact (h.homEquiv _ _).symm_apply_apply f.hom
      right_inv f := by
        apply Hom.ext
        exact (h.homEquiv _ _).apply_symm_apply f.hom
    }
    homEquiv_naturality_left_symm {X X' Y} f g := by
      apply Hom.ext
      exact h.homEquiv_naturality_left_symm f.hom g.hom
    homEquiv_naturality_right {X Y Y'} f g := by
      apply Hom.ext
      exact h.homEquiv_naturality_right f.hom g.hom
  }

end Functor

end Loc
