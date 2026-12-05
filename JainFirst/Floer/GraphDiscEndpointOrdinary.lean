module

public import JainFirst.Floer.GraphDiscEndpointTransportAcceptance
public import JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Floer.GraphDiscEndpointTransportAcceptance
import all JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.Unconditional.OrdinaryStage.Transport

/-!
# Complete graph-disc endpoints for the same ordinary Hamiltonian family

The boundary structures are the actual frozen structures of `P.data s`.
In its final-time frame the lower endpoint uses that datum's actual
forward time-one map and the upper endpoint remains the original stage.
In its initial-time frame the corresponding inverse time-one map moves
the upper stage.  The brane carriers, native determinant classes and
evaluation fibres are precisely the original ones transported by those
maps.  No new datum, almost complex structure or endpoint selector is
introduced.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.NativeGraphDiscTransport
open JainFirst.Unconditional.OrdinaryStage
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "J₀" => potentialProductStructure (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

/-- The actual lower frozen boundary of the retained family has the
complete original vertex-disc endpoint acceptance. -/
theorem graphDiscEndpointOrdinary_lower (hq : 2 < q) (s : Finset E) (p₀ : G.vertexConstraint) :
    DiscEndpointAcceptance (graphBranes G φ Floer.V2.Label.vertex)
      ((P.data s).complexStructure.freezeSmooth 0) (mixedStageDiscMaslov G φ none) p₀
      (q : ℝ≥0∞) := by
  rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ a F aL P s 0 (Or.inl rfl)]
  exact graphVertexDiscEndpointAcceptance G φ hq p₀

omit [DecidableEq V] in
/-- The actual upper frozen boundary of the same family has complete
endpoint acceptance for every original stage fibre. -/
theorem graphDiscEndpointOrdinary_upper (hq : 2 < q) (s : Finset E) (p₀ : edgeStage s) :
    DiscEndpointAcceptance (nativeStageBrane s)
      ((P.data s).complexStructure.freezeSmooth 1) (mixedStageDiscMaslov G φ (some s)) p₀
      (q : ℝ≥0∞) := by
  rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ a F aL P s 1 (Or.inr rfl)]
  exact graphStageDiscEndpointAcceptance G φ hq s p₀

omit [DecidableEq V] in
/-- The exact pullback equation needed by the transported endpoint is
proved for the actual target boundary structure of this same datum. -/
theorem graphDiscEndpointOrdinary_finalLowerPullback (s : Finset E) :
    J₀ = SmoothAlmostComplexStructure.pullback (chordFlowDiffeomorph (P.data s) hσ 0 1)
      ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0) := by
  rw [OrdinaryNativePotentials.finalFrameLowerStructure G φ a F aL P s]
  exact sourceStructure_eq_pullback _

/-- Complete transported lower endpoint acceptance in the prescribed
final-time frame, using the same actual time-one diffeomorphism and
the original full native determinant transported by its inverse. -/
theorem graphDiscEndpointOrdinary_finalLower (hq : 2 < q) (s : Finset E)
    (p₀ : chordFinalLower (P.data s) G.vertexConstraint) :
    DiscEndpointAcceptance
      (roundDiscHamiltonianTransportBrane (chordFlowDiffeomorph (P.data s) hσ 0 1)
        (graphBranes G φ Floer.V2.Label.vertex))
      ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0)
      (imageMaslov G φ none (chordFlowDiffeomorph (P.data s) hσ 0 1)) p₀
      (q : ℝ≥0∞) := by
  rw [OrdinaryNativePotentials.finalFrameLowerStructure G φ a F aL P s]
  exact graphDiscEndpointImageAcceptance G φ hq none
    (chordFlowDiffeomorph (P.data s) hσ 0 1) p₀

omit [DecidableEq V] in
/-- The upper endpoint of the same final-time frame is the complete
original stage endpoint with its unchanged original full classes. -/
theorem graphDiscEndpointOrdinary_finalUpper (hq : 2 < q) (s : Finset E)
    (p₀ : edgeStage s) :
    DiscEndpointAcceptance (nativeStageBrane s)
      ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 1)
      (mixedStageDiscMaslov G φ (some s)) p₀ (q : ℝ≥0∞) := by
  rw [OrdinaryNativePotentials.finalFrameUpperStructure G φ a F aL P s]
  exact graphStageDiscEndpointAcceptance G φ hq s p₀

/-- The fixed lower endpoint in the actual initial-time frame. -/
theorem graphDiscEndpointOrdinary_initialLower (hq : 2 < q) (s : Finset E)
    (p₀ : G.vertexConstraint) :
    DiscEndpointAcceptance (graphBranes G φ Floer.V2.Label.vertex)
      ((chordFlowStraightenedData (P.data s) hσ).complexStructure.freezeSmooth 0)
      (mixedStageDiscMaslov G φ none) p₀ (q : ℝ≥0∞) := by
  rw [chordFlowStraightened_zero_of_round (P.data s)
    (roundBoundaryData G φ a F aL P s 0 (Or.inl rfl))]
  exact graphVertexDiscEndpointAcceptance G φ hq p₀

/-- The moved upper endpoint in the same initial-time frame uses its
actual inverse time-one map, with its exact prescribed frozen structure. -/
theorem graphDiscEndpointOrdinary_initialUpper (hq : 2 < q) (s : Finset E)
    (p₀ : imageSupport G (some s) (chordFlowDiffeomorph (P.data s) hσ 1 0)) :
    DiscEndpointAcceptance
      (roundDiscHamiltonianTransportBrane (chordFlowDiffeomorph (P.data s) hσ 1 0)
        (nativeStageBrane s))
      ((chordFlowStraightenedData (P.data s) hσ).complexStructure.freezeSmooth 1)
      (imageMaslov G φ (some s) (chordFlowDiffeomorph (P.data s) hσ 1 0)) p₀
      (q : ℝ≥0∞) := by
  rw [chordFlowStraightened_one_of_round (P.data s)
    (roundBoundaryData G φ a F aL P s 1 (Or.inr rfl))]
  exact graphDiscEndpointImageAcceptance G φ hq (some s)
    (chordFlowDiffeomorph (P.data s) hσ 1 0) p₀

end JainFirst.NativeInterface.V2
