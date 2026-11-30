module

public import JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.Floer.V3.Weights
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all Mathlib.Algebra.Homology.ComplexShape
import all TauCeti.Topology.Category.TopPair

/-!
# A common evaluation preserving the source end normalization

Forgetting the extra torus decoration retracts decorated polygon classes onto source
classes. Correct any common decorated evaluation by the difference of its source
restriction from the fixed source evaluation, pulled back by this retraction. That
difference vanishes on all discs and absolute classes, so all brane values are preserved.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

section Relabel

variable {ι κ : Type} {X : TopCat.{0}} (A : κ → Set X) (r : ι → κ)

/-- Relabel polygon sides without changing their underlying supports or ambient space. -/
def normalizationRelabel : PolygonClass X (A ∘ r) ⟶ PolygonClass X A :=
  PolygonClass.map (A ∘ r) A (𝟙 X) r (fun _ _ h ↦ h)

private theorem relabel_side_chain (j : ι) :
    Sigma.ι (fun i ↦ Cₛ (TopCat.of ((A ∘ r) i))) j ≫
      PolygonClass.labelledMap (A ∘ r) A (𝟙 X) r (fun _ _ h ↦ h) =
        Sigma.ι (fun i ↦ Cₛ (TopCat.of (A i))) (r j) := by
  rw [PolygonClass.labelledMap, Sigma.ι_comp_desc]
  have h : PolygonClass.labelRestriction (A ∘ r) A (𝟙 X) r (fun _ _ h ↦ h) j =
      𝟙 (TopCat.of (A (r j))) := by ext; rfl
  rw [h]
  simp [SSet.chainComplexMap]

private theorem relabel_disc_complex (j : ι) :
    PolygonClass.discInclusion (A ∘ r) j ≫
      PolygonClass.mapComplex (A ∘ r) A (𝟙 X) r (fun _ _ h ↦ h) =
        PolygonClass.discInclusion A (r j) := by
  unfold PolygonClass.discInclusion PolygonClass.mapComplex
  rw [← mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · exact relabel_side_chain A r j
  · simp [PolygonClass.discArrow, SSet.chainComplexMap]

/-- Relabelling preserves the actual relative class of each single-label disc. -/
theorem normalizationRelabel_disc (j : ι) :
    PolygonClass.disc (A ∘ r) j ≫ normalizationRelabel A r =
      PolygonClass.disc A (r j) := by
  unfold PolygonClass.disc normalizationRelabel PolygonClass.map
  simp only [Category.assoc, ← homologyι_naturality]
  rw [← Category.assoc (homologyMap _ 2), ← homologyMap_comp, relabel_disc_complex]
  rfl

/-- Relabelling preserves absolute classes. -/
theorem normalizationRelabel_absolute :
    PolygonClass.absolute (A ∘ r) ≫ normalizationRelabel A r =
      PolygonClass.absolute A := by
  have h : inr (labelledInclusion X (A ∘ r)) ≫
      PolygonClass.mapComplex (A ∘ r) A (𝟙 X) r (fun _ _ h ↦ h) =
        inr (labelledInclusion X A) := by
    ext n : 1
    change inrX (labelledInclusion X (A ∘ r)) n ≫
      (PolygonClass.mapComplex (A ∘ r) A (𝟙 X) r (fun _ _ h ↦ h)).f n =
        inrX (labelledInclusion X A) n
    unfold PolygonClass.mapComplex
    rw [inrX_mapArrowHom_f]
    simp [SSet.chainComplexMap]
  unfold PolygonClass.absolute normalizationRelabel PolygonClass.map
  rw [Category.assoc, ← homologyι_naturality, ← Category.assoc,
    ← homologyMap_comp, h]

end Relabel

variable {V E : Type} [Fintype E] (G : Graph V E)

local notation "Xₐ" => TopCat.of (Dart E → UnitSphere)

/-- Forget the universal decoration, identifying its support with the source torus. -/
def normalizationSourceRetraction :
    PolygonClass Xₐ (V2.decoratedLabels G) →+
      PolygonClass Xₐ (V2.graphLabels G) :=
  (normalizationRelabel (X := Xₐ) (V2.graphLabels G) V2.decoration).hom.toAddMonoidHom

private theorem retraction_source_side :
    PolygonClass.labelledMap (X := Xₐ) (Y := Xₐ) (V2.graphLabels G) (V2.decoratedLabels G)
      (𝟙 Xₐ) some (fun _ _ h ↦ h) ≫
      PolygonClass.labelledMap (X := Xₐ) (Y := Xₐ) (V2.decoratedLabels G) (V2.graphLabels G)
        (𝟙 Xₐ) V2.decoration (fun _ _ h ↦ h) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro j
  rw [PolygonClass.labelledMap, Sigma.ι_comp_desc_assoc]
  have h : PolygonClass.labelRestriction (X := Xₐ) (Y := Xₐ)
      (V2.graphLabels G) (V2.decoratedLabels G)
      (𝟙 Xₐ) some (fun _ _ h ↦ h) j =
        𝟙 (TopCat.of (V2.graphLabels G j)) := by ext; rfl
  rw [h]
  simpa [SSet.chainComplexMap, V2.decoration] using
    relabel_side_chain (X := Xₐ) (V2.graphLabels G) V2.decoration (some j)

/-- Forgetting the decoration is a left inverse on every source class, including ends. -/
theorem normalizationSourceRetraction_source
    (B : PolygonClass Xₐ (V2.graphLabels G)) :
    normalizationSourceRetraction G (sourceClassMap G B) = B := by
  obtain ⟨c, l, rfl⟩ := polygonClass_exists_ofChains (X := Xₐ) (V2.graphLabels G) B
  change PolygonClass.map (X := Xₐ) (Y := Xₐ) _ _ _ _ _
    (PolygonClass.map (X := Xₐ) (Y := Xₐ) _ _ _ _ _
      (PolygonClass.ofChains (X := Xₐ) _ c l)) = _
  rw [PolygonClass.map_ofChains, PolygonClass.map_ofChains]
  congr 1
  · simp [SSet.chainComplexMap]
  · have h := congrArg (fun f ↦ f.f 1) (retraction_source_side G)
    exact ConcreteCategory.congr_hom h l

variable (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

private def sourceValue
    (βT : Lift (TopPair.ofSubset (X := Xₐ) (cliffordTorus (Dart E))) (twistingClass q)) :
    PolygonClass Xₐ (V2.graphLabels G) →+ Additive Kˣ :=
  (PolygonClass.evaluate (X := Xₐ) (V2.graphLabels G)
    (V2.sourceLifts G q βV βE βT)).toAddMonoidHom

private def decoratedValue
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (cliffordTorus (Dart E)))
      (twistingClass q)) :
    PolygonClass Xₐ (V2.decoratedLabels G) →+ Additive Kˣ :=
  (PolygonClass.evaluate (X := Xₐ) (V2.decoratedLabels G)
    (decoratedLifts G q βV βE βT βU)).toAddMonoidHom

/-- A decorated evaluation with exactly the already chosen source end normalization. -/
def normalizationBaseEvaluation
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (cliffordTorus (Dart E)))
      (twistingClass q)) :
    PolygonClass Xₐ (V2.decoratedLabels G) →+ Additive Kˣ :=
  (decoratedValue G q βV βE βT βU) +
    ((sourceValue G q βV βE βT) -
      ((decoratedValue G q βV βE βT βU)).comp (sourceClassMap G)).comp
        (normalizationSourceRetraction G)

private theorem baseEvaluation_source
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (cliffordTorus (Dart E)))
      (twistingClass q))
    (B : PolygonClass Xₐ (V2.graphLabels G)) :
    normalizationBaseEvaluation G q βV βE βT βU (sourceClassMap G B) =
      (sourceValue G q βV βE βT) B := by
  simp only [normalizationBaseEvaluation, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply, normalizationSourceRetraction_source]
  abel

private theorem sourceClassMap_disc (j : V2.Label) :
    PolygonClass.disc (X := Xₐ) (V2.graphLabels G) j ≫
      PolygonClass.map (X := Xₐ) (Y := Xₐ) (V2.graphLabels G) (V2.decoratedLabels G)
        (𝟙 Xₐ) some (fun _ _ h ↦ h) =
      PolygonClass.disc (X := Xₐ) (V2.decoratedLabels G) (some j) :=
  normalizationRelabel_disc (X := Xₐ) (V2.decoratedLabels G) some j

private theorem baseEvaluation_disc
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (cliffordTorus (Dart E)))
      (twistingClass q)) (j : Option V2.Label)
    (B : ↥((TopPair.ofSubset (X := Xₐ)
      (V2.decoratedLabels G j)).singularHomology Zₘ 2)) :
    normalizationBaseEvaluation G q βV βE βT βU
      (PolygonClass.disc (X := Xₐ) (V2.decoratedLabels G) j B) =
        (decoratedLifts G q βV βE βT βU j).evaluate B := by
  have hr := ConcreteCategory.congr_hom
    (normalizationRelabel_disc (X := Xₐ) (V2.graphLabels G) V2.decoration j) B
  have hs := ConcreteCategory.congr_hom (sourceClassMap_disc G (V2.decoration j)) B
  change normalizationSourceRetraction G
    (PolygonClass.disc (X := Xₐ) (V2.decoratedLabels G) j B) =
      PolygonClass.disc (X := Xₐ) (V2.graphLabels G) (V2.decoration j) B at hr
  change sourceClassMap G
    (PolygonClass.disc (X := Xₐ) (V2.graphLabels G) (V2.decoration j) B) =
      PolygonClass.disc (X := Xₐ) (V2.decoratedLabels G) (some (V2.decoration j)) B at hs
  simp only [normalizationBaseEvaluation, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply]
  change _ + ((sourceValue G q βV βE βT)
    (normalizationSourceRetraction G
      (PolygonClass.disc (X := Xₐ) (V2.decoratedLabels G) j B)) - _) = _
  rw [hr, hs]
  simp only [sourceValue, decoratedValue, LinearMap.toAddMonoidHom_coe]
  erw [PolygonClass.evaluate_disc, PolygonClass.evaluate_disc, PolygonClass.evaluate_disc]
  have h : decoratedLifts G q βV βE βT βU (some (V2.decoration j)) =
      V2.sourceLifts G q βV βE βT (V2.decoration j) := rfl
  erw [h]
  exact add_eq_left.mpr (sub_self _)

/-- The common evaluation preserves all source classes, every disc, and absolute pairing. -/
theorem CompatibleBaseEvaluation_holds
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (cliffordTorus (Dart E)))
      (twistingClass q)) :
    CompatibleBaseEvaluation G q βV βE βT βU
      (normalizationBaseEvaluation G q βV βE βT βU) := by
  refine ⟨baseEvaluation_source G q βV βE βT βU,
    baseEvaluation_disc G q βV βE βT βU, ?_⟩
  intro B
  have hr := ConcreteCategory.congr_hom
    (normalizationRelabel_absolute (X := Xₐ) (V2.graphLabels G) V2.decoration) B
  have hs := ConcreteCategory.congr_hom
    (normalizationRelabel_absolute (X := Xₐ) (V2.decoratedLabels G) some) B
  change normalizationSourceRetraction G
    (PolygonClass.absolute (X := Xₐ) (V2.decoratedLabels G) B) =
      PolygonClass.absolute (X := Xₐ) (V2.graphLabels G) B at hr
  change sourceClassMap G (PolygonClass.absolute (X := Xₐ) (V2.graphLabels G) B) =
    PolygonClass.absolute (X := Xₐ) (V2.decoratedLabels G) B at hs
  simp only [normalizationBaseEvaluation, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply]
  rw [hr, hs]
  simp only [sourceValue, decoratedValue, LinearMap.toAddMonoidHom_coe]
  erw [PolygonClass.evaluate_absolute, PolygonClass.evaluate_absolute]
  abel

end JainFirst.Floer.V3
