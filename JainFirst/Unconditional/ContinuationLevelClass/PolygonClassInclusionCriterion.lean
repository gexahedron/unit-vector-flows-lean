module

public import JainFirst.Floer.Cards.PolygonMapCore
public import TauCeti.Algebra.Homology.HomotopyCofiber
import all JainFirst.Floer.Cards.PolygonMapCore
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Injectivity of inclusion on labelled polygon classes

Polygon classes are degree-two chains modulo boundaries, including
classes with nonzero end data. A quasi-isomorphism alone does not
automatically give injectivity on these classes. Injectivity in the next
chain degree supplies the additional condition: a class killed by the
map has zero boundary and hence comes from ordinary homology.

For an identity map of the ambient space with enlarged boundary labels,
the two required conditions are imposed on the actual labelled-chain
inclusion. TauCeti's mapping-cone theorem supplies the quasi-isomorphism;
its degreewise monomorphism theorem supplies the map in degree one.

This criterion does not assume or prove that arbitrary label inclusions
satisfy those conditions. The concrete graph-to-coefficient inclusion
must discharge them separately.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.PolygonClass

private theorem mono_opcyclesMap_from_homology_and_boundary
    {C : Type*} [Category* C] [Preadditive C]
    {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    [S₁.HasHomology] [S₂.HasHomology]
    [Mono (ShortComplex.homologyMap φ)] [Mono φ.τ₃] :
    Mono (ShortComplex.opcyclesMap φ) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro A x hx
  have hBoundary : x ≫ S₁.fromOpcycles = 0 := by
    apply (cancel_mono φ.τ₃).1
    rw [Category.assoc,← ShortComplex.fromOpcycles_naturality,
      ← Category.assoc,hx,zero_comp,zero_comp]
  have hHomology : S₁.liftHomology x hBoundary ≫ ShortComplex.homologyMap φ = 0 := by
    apply (cancel_mono S₂.homologyι).1
    rw [Category.assoc,ShortComplex.homologyι_naturality,
      ← Category.assoc,S₁.liftHomology_ι,hx,zero_comp]
  have hLift : S₁.liftHomology x hBoundary = 0 := by
    apply (cancel_mono (ShortComplex.homologyMap φ)).1
    simpa only [zero_comp] using hHomology
  calc
    x = S₁.liftHomology x hBoundary ≫ S₁.homologyι :=
      (S₁.liftHomology_ι x hBoundary).symm
    _ = 0 := by rw [hLift,zero_comp]

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

/-- An actual identity-on-ambient label inclusion is injective on all
integral polygon classes if its labelled-chain map is a quasi-isomorphism
and is injective in degree zero. The end boundary need not vanish. -/
theorem inclusion_map_injective_of_labelled_chain_quasiIso
    {ι : Type} {X : TopCat.{0}} (L A : ι → Set X)
    (h : ∀ i,L i ⊆ A i)
    (hQuasi : QuasiIso (labelledMap L A (𝟙 X) id h))
    (hZero : Mono ((labelledMap L A (𝟙 X) id h).f 0)) :
    Function.Injective (map L A (𝟙 X) id h) := by
  let f := mapComplex L A (𝟙 X) id h
  let α := Arrow.homMk' (labelledMap L A (𝟙 X) id h)
    (𝔐 (𝟙 X)) (labelledMap_comm L A (𝟙 X) id h)
  have hIdentity : 𝔐 (𝟙 X) = 𝟙 (Cₛ X) := by
    simp only [SSet.chainComplexMap,CategoryTheory.Functor.map_id]
  have hLeftQuasi : QuasiIso α.left := by
    change QuasiIso (labelledMap L A (𝟙 X) id h)
    exact hQuasi
  have hLeftMono : Mono (α.left.f ((ComplexShape.down ℕ).next 1)) := by
    rw [(ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
    change Mono ((labelledMap L A (𝟙 X) id h).f 0)
    exact hZero
  have hRightQuasi : QuasiIso α.right := by
    change QuasiIso (𝔐 (𝟙 X))
    rw [hIdentity]
    infer_instance
  have hRightMono : Mono (α.right.f 1) := by
    change Mono ((𝔐 (𝟙 X)).f 1)
    rw [hIdentity]
    infer_instance
  have hConeQuasi : QuasiIso f := by
    change QuasiIso (mapArrowHom (labelledInclusion X L) (labelledInclusion X A)
      (fun j ↦ ⟨j + 1,rfl⟩) α)
    exact quasiIso_mapArrowHom _ _ _ α
  have hConeMono : Mono (f.f 1) := by
    change Mono ((mapArrowHom (labelledInclusion X L) (labelledInclusion X A)
      (fun j ↦ ⟨j + 1,rfl⟩) α).f 1)
    exact mono_mapArrowHom_f _ _ _ α 1
  have hHomologyMono : Mono (HomologicalComplex.homologyMap f 2) := inferInstance
  have hBoundaryMono :
      Mono (((shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map f).τ₃) := by
    change Mono (f.f ((ComplexShape.down ℕ).next 2))
    rw [(ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl)]
    exact hConeMono
  have hOpcyclesMono : Mono (HomologicalComplex.opcyclesMap f 2) := by
    have hShort : Mono (ShortComplex.homologyMap
        ((shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map f)) := by
      change Mono (HomologicalComplex.homologyMap f 2)
      exact hHomologyMono
    exact @mono_opcyclesMap_from_homology_and_boundary (ModuleCat ℤ)
      _ _ _ _ ((shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map f)
      _ _ hShort hBoundaryMono
  exact (ModuleCat.mono_iff_injective (HomologicalComplex.opcyclesMap f 2)).1 hOpcyclesMono

end JainFirst.PolygonClass

#print axioms JainFirst.PolygonClass.inclusion_map_injective_of_labelled_chain_quasiIso
