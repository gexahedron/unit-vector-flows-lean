module

public import JainFirst.Floer.V3.Weights
public import TauCeti.Algebra.Homology.PrincipalIdealRing
import all JainFirst.Floer.V3.Weights
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all Mathlib.Algebra.Homology.ComplexShape

/-!
# Integral winding on open universal sides

Integral singular cycles split off the singular chains. A coordinate period therefore has
a cocycle representative on all one-chains, including open chains. The negative first
projection of the labelled mapping cone descends to opcycles; on the convention used by
`PolygonClass.ofChains` this evaluates the positively supplied side chain.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype E]

local notation "Xₐ" => TopCat.of (Dart E → UnitSphere)

/-- Every labelled polygon class has an ambient-chain and side-chain representative. -/
theorem polygonClass_exists_ofChains {ι : Type} {X : TopCat.{0}} (L : ι → Set X)
    (B : PolygonClass X L) : ∃ c l, PolygonClass.ofChains L c l = B := by
  let f := labelledInclusion X L
  obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective ((polygonComplex X L).pOpcycles 2)).mp
    inferInstance B
  refine ⟨sndX f 2 t, -fstX f 2 1 (by simp) t, ?_⟩
  change (polygonComplex X L).pOpcycles 2
    (inrX f 2 (sndX f 2 t) - inlX f 1 2 (by simp) (-fstX f 2 1 (by simp) t)) =
      (polygonComplex X L).pOpcycles 2 t
  apply congrArg ((polygonComplex X L).pOpcycles 2)
  rw [map_neg, sub_neg_eq_add, add_comm]
  have h : fstX f 2 1 (by simp) ≫ inlX f 1 2 (by simp) + sndX f 2 ≫ inrX f 2 = 𝟙 _ := by
    apply ext_to_X f 2 1 (by simp) <;>
      simp only [Preadditive.add_comp, Category.assoc, inlX_fstX, inrX_fstX, inlX_sndX,
        inrX_sndX, Category.comp_id, comp_zero, add_zero, zero_add, Category.id_comp]
  exact ConcreteCategory.congr_hom h t

/-- A representative of an absolute homology class has no labelled sides. -/
theorem polygonClass_absolute_of_cycle {ι : Type} {X : TopCat.{0}} (L : ι → Set X)
    (z : (Cₛ X).cycles 2) :
    PolygonClass.absolute L ((Cₛ X).homologyπ 2 z) =
      PolygonClass.ofChains L ((Cₛ X).iCycles 2 z) 0 := by
  unfold PolygonClass.absolute PolygonClass.ofChains
  dsimp only
  rw [← ModuleCat.comp_apply, homologyπ_naturality_assoc, homology_π_ι,
    cyclesMap_i_assoc, ModuleCat.comp_apply, map_zero, sub_zero]
  rfl

/-- A single-label disc includes the same absolute homology class as the ambient map. -/
theorem polygonClass_disc_absolute {ι : Type} {X : TopCat.{0}} (L : ι → Set X) (j : ι) :
    (TopPair.ofSubset (L j)).singularHomologyπ Zₘ 2 ≫ PolygonClass.disc L j =
      PolygonClass.absolute L := by
  have hq : inr (JainFirst.pairInclusion X L j) ≫ PolygonClass.discComparison L j =
      PolygonClass.pairQuotient L j := by
    unfold PolygonClass.discComparison
    exact inr_desc _ _ _
  have hg : inr (JainFirst.pairInclusion X L j) ≫ PolygonClass.discInclusion L j =
      inr (labelledInclusion X L) := by
    ext n : 1
    change inrX (JainFirst.pairInclusion X L j) n ≫
      (PolygonClass.discInclusion L j).f n = inrX (labelledInclusion X L) n
    unfold PolygonClass.discInclusion
    rw [inrX_mapArrowHom_f]
    rfl
  change homologyMap (PolygonClass.pairQuotient L j) 2 ≫ _ = _
  rw [← hq, homologyMap_comp]
  unfold PolygonClass.disc PolygonClass.absolute
  rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← homologyMap_comp, hg]

/-- Extend each coordinate period from cycles to all integral singular one-chains. -/
def normalizationWindingCocycle
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (positive : Bool) (i : Dart E) :
    (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ :=
  retraction ((Cₛ (TopCat.of (cliffordTorus (Dart E)))).iCycles 1) ≫
    (Cₛ (TopCat.of (cliffordTorus (Dart E)))).homologyπ 1 ≫ torusPeriod e positive i

omit [Fintype E] in
/-- The chosen cocycles annihilate boundaries and have exactly the prescribed periods. -/
theorem WindingRepresentative_holds
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (positive : Bool) :
    WindingRepresentative e positive (normalizationWindingCocycle e positive) := by
  intro i
  constructor
  · unfold normalizationWindingCocycle
    rw [ChainComplex.d_comp_retraction_iCycles_comp_homologyπ_assoc, zero_comp]
  · unfold normalizationWindingCocycle
    rw [IsSplitMono.id_assoc]

variable (G : Graph V E)

/-- Actual side-chain winding vanishes on every absolute class. -/
theorem universalBoundaryWinding_absolute
    {ν : PolygonClass Xₐ (V2.decoratedLabels G) →+
      (Dart E → ℤ)}
    {ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ}
    (hν : UniversalBoundaryWinding G ν ω)
    (B : (Cₛ Xₐ).homology 2) :
    ν (PolygonClass.absolute (X := Xₐ) (V2.decoratedLabels G) B) = 0 := by
  obtain ⟨z, rfl⟩ := (Cₛ Xₐ).moduleCat_homologyπ_surjective 2 B
  rw [polygonClass_absolute_of_cycle]
  ext i
  rw [hν.1]
  simp

private theorem sideCocycle_closed
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0)
    (i : Dart E) :
    (polygonComplex Xₐ (V2.decoratedLabels G)).d 3 2 ≫
      (-fstX (labelledInclusion Xₐ (V2.decoratedLabels G)) 2 1 (by simp) ≫
        (universalSide G).f 1 ≫ ω i) = 0 := by
  rw [Preadditive.comp_neg]
  change -((homotopyCofiber.d
    (labelledInclusion Xₐ (V2.decoratedLabels G)) 3 2 ≫
      fstX _ 2 1 (by simp)) ≫ (universalSide G).f 1 ≫ ω i) = 0
  rw [d_fstX _ 3 2 1 (by simp) (by simp), Preadditive.neg_comp, neg_neg, Category.assoc,
    ← Hom.comm_assoc, hω i, comp_zero, comp_zero]

/-- The universal side cocycle descends through the actual polygon boundary relations. -/
def normalizationBoundaryWinding
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0) :
    PolygonClass Xₐ (V2.decoratedLabels G) →+
      (Dart E → ℤ) :=
  AddMonoidHom.pi fun i ↦
    ((polygonComplex Xₐ (V2.decoratedLabels G)).descOpcycles
      (-fstX (labelledInclusion Xₐ (V2.decoratedLabels G)) 2 1 (by simp) ≫
        (universalSide G).f 1 ≫ ω i) 3 (by simp) (sideCocycle_closed G ω hω i)).hom.toAddMonoidHom

/-- On every representative, winding is the evaluation of its actual universal side. -/
theorem normalizationBoundaryWinding_ofChains
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0)
    (c : (Cₛ Xₐ).X 2)
    (l : (labelledChains Xₐ (V2.decoratedLabels G)).X 1)
    (i : Dart E) :
    normalizationBoundaryWinding G ω hω
      (PolygonClass.ofChains (X := Xₐ) (V2.decoratedLabels G) c l) i =
      ω i ((universalSide G).f 1 l) := by
  let f := labelledInclusion Xₐ (V2.decoratedLabels G)
  change ((polygonComplex Xₐ (V2.decoratedLabels G)).descOpcycles _ 3 (by simp) _)
    ((polygonComplex Xₐ (V2.decoratedLabels G)).pOpcycles 2 _) = _
  rw [← ModuleCat.comp_apply, p_descOpcycles]
  change -((ω i) ((universalSide G).f 1
    (fstX f 2 1 (by simp) (inrX f 2 c - inlX f 1 2 (by simp) l)))) = _
  rw [map_sub, ← ModuleCat.comp_apply (inrX f 2), inrX_fstX,
    ← ModuleCat.comp_apply (inlX f 1 2 (by simp)), inlX_fstX]
  simp

private theorem universalSide_sourceMap :
    PolygonClass.labelledMap (X := Xₐ) (Y := Xₐ) (V2.graphLabels G) (V2.decoratedLabels G)
      (𝟙 Xₐ) some (fun _ _ h ↦ h) ≫
        universalSide G = 0 := by
  apply Sigma.hom_ext
  intro X
  simp [PolygonClass.labelledMap, universalSide]

/-- The constructed winding vanishes on every source class, including classes with ends. -/
theorem normalizationBoundaryWinding_source
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0)
    (B : PolygonClass Xₐ (V2.graphLabels G)) :
    normalizationBoundaryWinding G ω hω (sourceClassMap G B) = 0 := by
  obtain ⟨c, l, rfl⟩ := polygonClass_exists_ofChains (X := Xₐ) (V2.graphLabels G) B
  ext i
  change normalizationBoundaryWinding G ω hω
    (PolygonClass.map (X := Xₐ) (Y := Xₐ)
      _ _ _ _ _ (PolygonClass.ofChains (X := Xₐ) _ c l)) i = 0
  rw [PolygonClass.map_ofChains, normalizationBoundaryWinding_ofChains]
  have h := congrArg (fun f ↦ f.f 1) (universalSide_sourceMap G)
  have hz := ConcreteCategory.congr_hom h l
  change (universalSide G).f 1
    ((PolygonClass.labelledMap (V2.graphLabels G) (V2.decoratedLabels G)
      (𝟙 Xₐ) some (fun _ _ h ↦ h)).f 1 l) = 0 at hz
  rw [hz, map_zero]

/-- Every cocycle family has the required extension to all decorated polygon classes. -/
theorem UniversalBoundaryWinding_holds
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
    (hω : ∀ i, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0) :
    UniversalBoundaryWinding G (normalizationBoundaryWinding G ω hω) ω :=
  ⟨normalizationBoundaryWinding_ofChains G ω hω,
    normalizationBoundaryWinding_source G ω hω⟩

end JainFirst.Floer.V3
