module

public import JainFirst.Floer.V5.Cards.WeightsBase
public import JainFirst.Floer.V5.Cards.WeightsPinned
public import JainFirst.Floer.V5.Cards.WeightsTransport
public import JainFirst.Floer.V3.Cards.Normalization
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.Cards.WeightsTransport
import all JainFirst.Floer.V5.Cards.PotentialTransport
import all JainFirst.Floer.V3.Weights
import all JainFirst.TiltedTorusNaturality
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Simultaneous normalization on the tilted hybrid torus

The V3 theorem supplies coordinates, hemisphere weights, cocycles, roots and both
relative lifts. Rotate the torus lifts over the same background and pull the cocycles
along the inverse support map. Rebuild the base evaluation to preserve the prescribed
source normalization. The completed character is then fixed on every hybrid class.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.TiltedTorus
open scoped BigOperators

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- The three hybrid coefficient cards hold simultaneously for every independent rotation.
The vertex and edge lifts and their source end normalization are prescribed inputs. -/
theorem normalizationCards_holds
    (r : Dart E → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q)) :
    let g := productRotation r
    ∃ (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
      (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
        (placedLabels G g .torus)) (twistingClass q))
      (roots : Dart E → Kˣ)
      (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
      (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
      (wR : HybridClass (G := G) (g := g) →+
        Additive (EquatorJacobian.Completion roots)ˣ),
      (∀ i, (roots i : K) ^ 2 = (q i : K)) ∧
      CompatibleBaseEvaluation G g q βV βE βT βU w ∧
      PinnedWeights G g roots w ν wR ∧
      NormalizedTorusCharacters G g q roots βT βU e he ν := by
  obtain ⟨e, he, positive, ω, ν₀, βU₀, roots, βT₀, _, _, hω, hν₀,
    hperiod, hU, hr, hcritical, _, _⟩ := V3.normalizationCards_holds G q βV βE
  let g := productRotation r
  let ω' := transportWindingCocycle G g ω
  have hω' := transportWindingCocycle_closed G g ω (fun i ↦ (hω i).1)
  let ν := normalizationBoundaryWinding G g ω' hω'
  have hν := UniversalBoundaryWinding_holds G g ω' hω'
  let βU := rotatedLift r (cliffordTorus (Dart E)) βU₀
  let βT := rotatedLift r (cliffordTorus (Dart E)) βT₀
  have hdisc (B : DiscClass (cliffordTorus (Dart E))) (i : Dart E) :
      ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) none).hom (torusClassEquiv G g B)) i =
      ν₀ ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (V2.decoratedLabels G) none).hom B) i :=
    transportBoundaryWinding_disc G g ω e positive hω ν₀ hν₀ B i
  have hnorm : NormalizedTorusCharacters G g q roots βT βU e he ν := by
    refine ⟨⟨ω', hω', hν.1⟩, ?_, ?_⟩
    · intro i j b
      refine ⟨?_, ?_⟩
      · exact (evaluate_rotatedLift r _ βU₀ _).trans (hU i b)
      · exact (hdisc _ j).trans (hperiod i j b)
    · intro B'
      obtain ⟨B, rfl⟩ := (torusClassEquiv G g).surjective B'
      change (rotatedLift r _ βT₀).evaluate (torusClassEquiv G g B) =
        (rotatedLift r _ βU₀).evaluate (torusClassEquiv G g B) + _
      refine (evaluate_rotatedLift r _ βT₀ B).trans ((hcritical B).trans ?_)
      apply congrArg₂ (· + ·) (evaluate_rotatedLift r _ βU₀ B).symm
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun n : ℤ ↦ n • Additive.ofMul (roots i)) (hdisc B i).symm
  let w := normalizationBaseEvaluation G g q βV βE βT βU
  refine ⟨e, he, βT, βU, roots, w, ν, normalizationPinnedCharacter G g roots w ν,
    hr, CompatibleBaseEvaluation_holds G g q βV βE βT βU,
    PinnedWeights_holds G g roots w ν hν.2, hnorm⟩

end JainFirst.Floer.V5
