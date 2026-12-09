module

public import JainFirst.Floer.V5.Cards.PotentialTorus
public import JainFirst.Floer.V5.Cards.WeightsNormalization
public import JainFirst.TiltedTorusRoot
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Simultaneous potential and weight witnesses for the hybrid root

The placement is the actual transverse tilted torus. The prescribed vertex and edge
lifts are retained. All three coefficient cards, both finite evaluation families, the
three zero source potentials and the universal completed potential hold together.
The same torus finiteness witness occurs in the critical and universal potentials.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.TiltedTorus
open scoped BigOperators

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Exactly the placement, character and potential clauses requested by the hybrid root.
Both disc-potential clauses explicitly share the same torus finiteness witness. -/
def PotentialWeightCards (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q)) : Prop :=
    ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E),
      TiltedTorusPremises G φ g ∧ TorusDiscTransport (G := G) (g := g) ∧
      ∃ (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
          (placedLabels G g .torus)) (twistingClass q))
        (roots : Dart E → Kˣ),
        (∀ i, (roots i : K) ^ 2 = (q i : K)) ∧
        ∃ (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
          (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
          (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
          (wR : HybridClass (G := G) (g := g) →+
            Additive (EquatorJacobian.Completion roots)ˣ),
          CompatibleBaseEvaluation G g q βV βE βT βU w ∧
          PinnedWeights G g roots w ν wR ∧
          NormalizedTorusCharacters G g q roots βT βU e he ν ∧
          ∃ (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
              (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p))
            (fT : ∀ p : placedLabels G g .torus, Finite (MaslovTwoEvaluationFiber
              (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p)),
            SourcePotentialsZero G g q βV βE βT φ e he fV fT ∧
            (letI := fT
              ∀ p, V3.ringDiscPotential wR none (V4.potentialProductStructure (Dart E))
                (torusMaslov G g e he) p = completedPotential q roots)

/-- The exact potential and weight clauses have simultaneous witnesses on a transverse
placement, with the prescribed graph lifts and no native-count or analytic hypothesis. -/
theorem potentialWeightCards_holds (hc : G.Cubic) (hG : G.Loopless)
    (hdis : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty)
    (q : Dart E → Kˣ)
    (hq : ∀ v, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (q d.val : K)⁻¹ = 0)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q)) :
    PotentialWeightCards G q βV βE := by
  obtain ⟨φ, s, _, htilt⟩ := exists_tiltedTorusPremises G hc hG hdis 1 zero_lt_one
  let r := fun d ↦ slopeRotation (s d)
  let g := productRotation r
  obtain ⟨e, he, βT, βU, roots, w, ν, wR, hr, hbase, hpinned, hnorm⟩ :=
    normalizationCards_holds G r q βV βE
  have hJ := pullback_productRotation_J₀ r
  let fV := V4.j0R5_finite_vertexProductEvaluationFiber G φ
  let fT := finite_torusEvaluationFiber G g hJ e he
  refine ⟨φ, g, htilt, torusDiscTransport_of_pullback_eq hJ,
    βT, βU, roots, hr, e, he, w, ν, wR, hbase, hpinned, hnorm, fV, fT, ?_, ?_⟩
  · apply sourcePotentialsZero_of_torus G φ g q βV βE βT e he fV fT
    · intro v
      let := Fintype.ofFinite (G.Incident v)
      exact ((φ v).sum_comp (fun d : G.Incident v ↦ (q d.val : K)⁻¹)).trans (hq v)
    · let := fT
      intro p
      exact criticalTorusPotentialZero_product G g q roots βT βU e he ν hnorm hJ hr p
  · let := fT
    intro p
    exact ringDiscPotential_product_eq_potential G g q roots βT βU e he ν hnorm
      βV βE w wR hbase hpinned hJ p

end JainFirst.Floer.V5
