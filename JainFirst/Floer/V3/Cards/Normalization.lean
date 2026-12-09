module

public import JainFirst.Floer.V3.Cards.NormalizationBase
public import JainFirst.Floer.V3.Cards.NormalizationCritical
public import JainFirst.Floer.V3.Cards.NormalizationPeriods
public import JainFirst.Floer.V3.Cards.NormalizationPinned
import all JainFirst.Floer.V3.Weights

/-!
# Simultaneous V3 coefficient normalization

All coefficient witnesses use the same actual round torus, singular winding cocycles,
and reference and critical relative lifts. The base evaluation preserves the source
evaluation selected by `PolygonClass.evaluate`, including its choices on open ends.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- All seven frozen normalization cards and the hemisphere sign hold simultaneously.
Only the prescribed vertex and edge lifts are supplied; all normalization data are built. -/
theorem normalizationCards_holds (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q)) :
    ∃ (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : TorusCoordinates e)
      (positive : Bool)
      (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
      (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
        (Dart E → ℤ))
      (βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
        (cliffordTorus (Dart E))) (twistingClass q))
      (roots : Dart E → Kˣ)
      (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
        (cliffordTorus (Dart E))) (twistingClass q))
      (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
        Additive Kˣ)
      (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
        Additive (EquatorJacobian.Completion roots)ˣ),
      WindingRepresentative e positive ω ∧ UniversalBoundaryWinding G ν ω ∧
      TorusPeriodNormalization G e he ν ∧ TorusLiftNormalization q e he βU ∧
      (∀ i, (roots i : K) ^ 2 = (q i : K)) ∧
      CriticalLiftNormalization G q roots ν βT βU ∧
      CompatibleBaseEvaluation G q βV βE βT βU wBase ∧
      PinnedWeights G q roots βV βE βT wBase ν wR := by
  let e := normalizationTorusCoordinates (E := E)
  have he : TorusCoordinates e := TorusCoordinates_holds
  let ω := normalizationWindingCocycle e false
  have hω : WindingRepresentative e false ω := WindingRepresentative_holds e false
  let ν := normalizationBoundaryWinding G ω (fun i ↦ (hω i).1)
  have hν : UniversalBoundaryWinding G ν ω :=
    UniversalBoundaryWinding_holds G ω (fun i ↦ (hω i).1)
  let βU := normalizationTorusLift e he q
  obtain ⟨roots, hr⟩ := exists_cliffordMonodromy q
  let βT := normalizationCriticalLift G q roots ν ω hν βU
  let wBase := normalizationBaseEvaluation G q βV βE βT βU
  have hw : CompatibleBaseEvaluation G q βV βE βT βU wBase :=
    CompatibleBaseEvaluation_holds G q βV βE βT βU
  refine ⟨e, he, false, ω, ν, βU, roots, βT, wBase,
    normalizationPinnedCharacter G roots wBase ν, hω, hν, ?_, ?_, hr, ?_, hw, ?_⟩
  · exact TorusPeriodNormalization_holds G e ν ω hν he hω
  · exact TorusLiftNormalization_holds e he q
  · exact CriticalLiftNormalization_holds G q roots ν ω hν βU
  · exact PinnedWeights_holds G q roots βV βE βT βU wBase ν ω hw hν

end JainFirst.Floer.V3
