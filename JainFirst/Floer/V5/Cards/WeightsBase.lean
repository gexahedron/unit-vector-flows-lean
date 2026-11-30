module

public import JainFirst.Floer.V5.Coefficients
public import JainFirst.Floer.V3.Cards.NormalizationBase
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V3.Cards.NormalizationBase
import all JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.RelativeEvaluation

/-!
# Common evaluation on the placed hybrid supports

The relabelling maps from V3 also apply to the placed supports. Correct the decorated
brane evaluation by its discrepancy on the source, pulled back through the decoration
retraction. This preserves the prescribed evaluation on every source class, including
classes with open ends, and keeps every disc and absolute value.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype E] (G : Graph V E) (g : TorusPlacement E)

local notation "Xₐ" => TopCat.of (Dart E → UnitSphere)

/-- Forget the universal decoration, identifying its support with the source torus. -/
def normalizationSourceRetraction :
    PolygonClass Xₐ (decoratedLabels G g) →+
      PolygonClass Xₐ (placedLabels G g) :=
  (V3.normalizationRelabel (X := Xₐ) (placedLabels G g) V2.decoration).hom.toAddMonoidHom

private theorem retraction_source_side :
    PolygonClass.labelledMap (X := Xₐ) (Y := Xₐ) (placedLabels G g) (decoratedLabels G g)
      (𝟙 Xₐ) some (fun _ _ h ↦ h) ≫
      PolygonClass.labelledMap (X := Xₐ) (Y := Xₐ) (decoratedLabels G g) (placedLabels G g)
        (𝟙 Xₐ) V2.decoration (fun _ _ h ↦ h) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro j
  rw [PolygonClass.labelledMap, Sigma.ι_comp_desc_assoc]
  have h : PolygonClass.labelRestriction (X := Xₐ) (Y := Xₐ)
      (placedLabels G g) (decoratedLabels G g)
      (𝟙 Xₐ) some (fun _ _ h ↦ h) j =
        𝟙 (TopCat.of (placedLabels G g j)) := by ext; rfl
  rw [h]
  simpa [SSet.chainComplexMap, V2.decoration] using
    V3.relabel_side_chain (X := Xₐ) (placedLabels G g) V2.decoration (some j)

/-- Forgetting the decoration is a left inverse on every source class, including ends. -/
theorem normalizationSourceRetraction_source
    (B : PolygonClass Xₐ (placedLabels G g)) :
    normalizationSourceRetraction G g (sourceClassMap G g B) = B := by
  obtain ⟨c, l, rfl⟩ := V3.polygonClass_exists_ofChains (X := Xₐ) (placedLabels G g) B
  change PolygonClass.map (X := Xₐ) (Y := Xₐ) _ _ _ _ _
    (PolygonClass.map (X := Xₐ) (Y := Xₐ) _ _ _ _ _
      (PolygonClass.ofChains (X := Xₐ) _ c l)) = _
  rw [PolygonClass.map_ofChains, PolygonClass.map_ofChains]
  congr 1
  · simp [SSet.chainComplexMap]
  · have h := congrArg (fun f ↦ f.f 1) (retraction_source_side G g)
    exact ConcreteCategory.congr_hom h l

variable (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

private def sourceValue
    (βT : Lift (TopPair.ofSubset (X := Xₐ) (placedLabels G g .torus)) (twistingClass q)) :
    PolygonClass Xₐ (placedLabels G g) →+ Additive Kˣ :=
  (PolygonClass.evaluate (X := Xₐ) (placedLabels G g)
    (sourceLifts G g q βV βE βT)).toAddMonoidHom

private def decoratedValue
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (placedLabels G g .torus))
      (twistingClass q)) :
    PolygonClass Xₐ (decoratedLabels G g) →+ Additive Kˣ :=
  (PolygonClass.evaluate (X := Xₐ) (decoratedLabels G g)
    (decoratedLifts G g q βV βE βT βU)).toAddMonoidHom

/-- A decorated evaluation with exactly the already chosen source end normalization. -/
def normalizationBaseEvaluation
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (placedLabels G g .torus))
      (twistingClass q)) :
    PolygonClass Xₐ (decoratedLabels G g) →+ Additive Kˣ :=
  (decoratedValue G g q βV βE βT βU) +
    ((sourceValue G g q βV βE βT) -
      ((decoratedValue G g q βV βE βT βU)).comp (sourceClassMap G g)).comp
        (normalizationSourceRetraction G g)

private theorem baseEvaluation_source
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (placedLabels G g .torus))
      (twistingClass q))
    (B : PolygonClass Xₐ (placedLabels G g)) :
    normalizationBaseEvaluation G g q βV βE βT βU (sourceClassMap G g B) =
      (sourceValue G g q βV βE βT) B := by
  simp only [normalizationBaseEvaluation, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply, normalizationSourceRetraction_source]
  abel

private theorem sourceClassMap_disc (j : V2.Label) :
    PolygonClass.disc (X := Xₐ) (placedLabels G g) j ≫
      PolygonClass.map (X := Xₐ) (Y := Xₐ) (placedLabels G g) (decoratedLabels G g)
        (𝟙 Xₐ) some (fun _ _ h ↦ h) =
      PolygonClass.disc (X := Xₐ) (decoratedLabels G g) (some j) :=
  V3.normalizationRelabel_disc (X := Xₐ) (decoratedLabels G g) some j

private theorem baseEvaluation_disc
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (placedLabels G g .torus))
      (twistingClass q)) (j : Option V2.Label)
    (B : ↥((TopPair.ofSubset (X := Xₐ)
      (decoratedLabels G g j)).singularHomology Zₘ 2)) :
    normalizationBaseEvaluation G g q βV βE βT βU
      (PolygonClass.disc (X := Xₐ) (decoratedLabels G g) j B) =
        (decoratedLifts G g q βV βE βT βU j).evaluate B := by
  have hr := ConcreteCategory.congr_hom
    (V3.normalizationRelabel_disc (X := Xₐ) (placedLabels G g) V2.decoration j) B
  have hs := ConcreteCategory.congr_hom (sourceClassMap_disc G g (V2.decoration j)) B
  change normalizationSourceRetraction G g
    (PolygonClass.disc (X := Xₐ) (decoratedLabels G g) j B) =
      PolygonClass.disc (X := Xₐ) (placedLabels G g) (V2.decoration j) B at hr
  change sourceClassMap G g
    (PolygonClass.disc (X := Xₐ) (placedLabels G g) (V2.decoration j) B) =
      PolygonClass.disc (X := Xₐ) (decoratedLabels G g) (some (V2.decoration j)) B at hs
  simp only [normalizationBaseEvaluation, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply]
  change _ + ((sourceValue G g q βV βE βT)
    (normalizationSourceRetraction G g
      (PolygonClass.disc (X := Xₐ) (decoratedLabels G g) j B)) - _) = _
  rw [hr, hs]
  simp only [sourceValue, decoratedValue, LinearMap.toAddMonoidHom_coe]
  erw [PolygonClass.evaluate_disc, PolygonClass.evaluate_disc, PolygonClass.evaluate_disc]
  have h : decoratedLifts G g q βV βE βT βU (some (V2.decoration j)) =
      sourceLifts G g q βV βE βT (V2.decoration j) := rfl
  erw [h]
  exact add_eq_left.mpr (sub_self _)

/-- The common evaluation preserves all source classes, every disc, and absolute pairing. -/
theorem CompatibleBaseEvaluation_holds
    (βT βU : Lift (TopPair.ofSubset (X := Xₐ) (placedLabels G g .torus))
      (twistingClass q)) :
    CompatibleBaseEvaluation G g q βV βE βT βU
      (normalizationBaseEvaluation G g q βV βE βT βU) := by
  refine ⟨baseEvaluation_source G g q βV βE βT βU,
    baseEvaluation_disc G g q βV βE βT βU, ?_⟩
  intro B
  have hr := ConcreteCategory.congr_hom
    (V3.normalizationRelabel_absolute (X := Xₐ) (placedLabels G g) V2.decoration) B
  have hs := ConcreteCategory.congr_hom
    (V3.normalizationRelabel_absolute (X := Xₐ) (decoratedLabels G g) some) B
  change normalizationSourceRetraction G g
    (PolygonClass.absolute (X := Xₐ) (decoratedLabels G g) B) =
      PolygonClass.absolute (X := Xₐ) (placedLabels G g) B at hr
  change sourceClassMap G g (PolygonClass.absolute (X := Xₐ) (placedLabels G g) B) =
    PolygonClass.absolute (X := Xₐ) (decoratedLabels G g) B at hs
  simp only [normalizationBaseEvaluation, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply]
  rw [hr, hs]
  simp only [sourceValue, decoratedValue, LinearMap.toAddMonoidHom_coe]
  erw [PolygonClass.evaluate_absolute, PolygonClass.evaluate_absolute]
  abel

end JainFirst.Floer.V5
