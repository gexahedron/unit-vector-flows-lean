module

public import JainFirst.Pairwise.GraphNativeDiscTransportCounts
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Unconditional.OrdinaryStage.Transport
import all JainFirst.Pairwise.HamiltonianImageStripWeights

/-!
# Actual boundary-potential cancellation for the same ordinary family

Every member of the existing ordinary-stage class has the proved round
frozen boundary structures, including its protected base stage. The complete
original native determinant potentials therefore vanish for the same fixed
circulation units at both boundaries. The same datum's final-time frame has
the exact Hamiltonian-pushed lower boundary and the unchanged upper boundary;
its transported original full classes and coefficient-image brane give the
same cancellation. No member or regular perturbation is selected here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryNativePotentials

open Floer Floer.V4 GraphCoefficients NativeGraphDiscTransport
open JainFirst.Unconditional.OrdinaryStage JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL)

local notation "J₀" => potentialProductStructure (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

/-- Freeze the actual prescribed time-boundary structure of the same
ordinary family member, including its protected base stage. -/
theorem boundaryStructure_eq_round (s : Finset E) (t : ℝ) (ht : t = 0 ∨ t = 1) :
    (P.data s).complexStructure.freezeSmooth t = J₀ :=
  freezeSmooth_eq_of_round (P.data s) t (roundBoundaryData G φ a F aL P s t ht)

/-- Finiteness of the original lower native fibre for this same family
member follows from its actual round frozen boundary structure. -/
instance lowerFibre_finite (s : Finset E) (p : G.vertexConstraint) :
    Finite (MaslovTwoEvaluationFiber ((P.data s).complexStructure.freezeSmooth 0)
      (mixedStageDiscMaslov G φ none) p) := by
  rw [boundaryStructure_eq_round G φ a F aL P s 0 (Or.inl rfl)]
  infer_instance

/-- Finiteness of the entire original upper native fibre for the same
family member is derived, with the original full stage classes. -/
instance upperFibre_finite (s : Finset E) (p : edgeStage s) :
    Finite (MaslovTwoEvaluationFiber ((P.data s).complexStructure.freezeSmooth 1)
      (mixedStageDiscMaslov G φ (some s)) p) := by
  rw [boundaryStructure_eq_round G φ a F aL P s 1 (Or.inr rfl)]
  infer_instance

variable {K : Type} [Field K]

/-- The complete original lower-boundary Floer potential of the same
ordinary family member vanishes at the same conserved coefficient units. -/
theorem lowerPotential_eq_zero [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0) (p : G.vertexConstraint) :
    discPotential ((P.data s).complexStructure.freezeSmooth 0) (unitBranes G φ f none)
      (mixedStageDiscMaslov G φ none) p = 0 := by
  have hJ := boundaryStructure_eq_round G φ a F aL P s 0 (Or.inl rfl)
  simpa only [hJ] using graphVertexNative_discPotential_eq_zero G φ f hflow p

/-- The entire original upper-boundary Floer potential of the same
ordinary datum vanishes with the same arbitrary fixed units in characteristic two. -/
theorem upperPotential_eq_zero [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (p : edgeStage s) :
    discPotential ((P.data s).complexStructure.freezeSmooth 1) (unitBranes G φ f (some s))
      (mixedStageDiscMaslov G φ (some s)) p = 0 := by
  have hJ := boundaryStructure_eq_round G φ a F aL P s 1 (Or.inr rfl)
  simpa only [hJ] using NativeGraphStage.discPotential_eq_zero G φ s f p

/-- The two actual native boundary potentials of this one ordinary
family cancel, with its own frozen structures and the same original graph units. -/
theorem boundaryPotentials_cancel [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : G.vertexConstraint) (q : edgeStage s) :
    discPotential ((P.data s).complexStructure.freezeSmooth 0) (unitBranes G φ f none)
        (mixedStageDiscMaslov G φ none) p +
      discPotential ((P.data s).complexStructure.freezeSmooth 1) (unitBranes G φ f (some s))
        (mixedStageDiscMaslov G φ (some s)) q = 0 := by
  rw [lowerPotential_eq_zero G φ a F aL P s f hflow, upperPotential_eq_zero G φ a F aL P]
  exact zero_add 0

/-- The circulation already chosen by the graph proof gives the same
family cancellation simultaneously at every stage and every pair of boundary points. -/
theorem boundaryPotentials_generic_cancel (hb : G.Bridgeless) (s : Finset E)
    (p : G.vertexConstraint) (q : edgeStage s) :
    discPotential ((P.data s).complexStructure.freezeSmooth 0)
        (unitBranes G φ (GenericCirculation.circulation G hb) none)
        (mixedStageDiscMaslov G φ none) p +
      discPotential ((P.data s).complexStructure.freezeSmooth 1)
        (unitBranes G φ (GenericCirculation.circulation G hb) (some s))
        (mixedStageDiscMaslov G φ (some s)) q = 0 :=
  boundaryPotentials_cancel G φ a F aL P s (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v)) p q

omit [DecidableEq E] in
private theorem freeze_eq_of_values
    (D : StripData (sphereProductForm (Dart E))) (t : ℝ)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJ : ∀ x, D.complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x) :
    D.complexStructure.freezeSmooth t = J := by
  ext x v
  change (D.complexStructure.freezeSmooth t).toEndomorphism x v = J.toEndomorphism x v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism, ← hJ x]
  exact D.complexStructure.freeze_apply t x v

/-- The same ordinary datum's final-time frame has exactly the pushed
round lower structure at its actual Hamiltonian time-one image. -/
theorem finalFrameLowerStructure (s : Finset E) :
    (chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0 =
      imageStructure (chordFlowDiffeomorph (P.data s) hσ 0 1) :=
  freeze_eq_of_values _ _ _
    (chordFinalFrame_zero_of_round (P.data s)
      (roundBoundaryData G φ a F aL P s 0 (Or.inl rfl)))

/-- The same final-time frame retains the original upper round structure. -/
theorem finalFrameUpperStructure (s : Finset E) :
    (chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 1 = J₀ :=
  freezeSmooth_eq_of_round _ _
    (chordFinalFrame_one_of_round (P.data s)
      (roundBoundaryData G φ a F aL P s 1 (Or.inr rfl)))

/-- The full lower fibre in the actual final-time frame is finite with
the original determinant index transported by the actual inverse pair map. -/
instance finalFrameLowerFibre_finite (s : Finset E)
    (p : imageSupport G none (chordFlowDiffeomorph (P.data s) hσ 0 1)) :
    Finite (MaslovTwoEvaluationFiber
      ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0)
      (imageMaslov G φ none (chordFlowDiffeomorph (P.data s) hσ 0 1)) p) := by
  rw [finalFrameLowerStructure G φ a F aL P s]
  infer_instance

/-- The upper actual native fibre remains the entire original stage
fibre after passing to the final-time frame of the same datum. -/
instance finalFrameUpperFibre_finite (s : Finset E) (p : edgeStage s) :
    Finite (MaslovTwoEvaluationFiber
      ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 1)
      (mixedStageDiscMaslov G φ (some s)) p) := by
  rw [finalFrameUpperStructure G φ a F aL P s]
  infer_instance

/-- The moved lower boundary's actual final-frame potential vanishes
using the same units, its exact pushed structure, and the original full
native class and brane transported by the actual inverse pair map. -/
theorem finalFrameLowerPotential_eq_zero [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : imageSupport G none (chordFlowDiffeomorph (P.data s) hσ 0 1)) :
    discPotential ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0)
      (chordFinalFrameBranes (P.data s) hσ (unitBranes G φ f none)
        (unitBranes G φ f (some s)) false)
      (imageMaslov G φ none (chordFlowDiffeomorph (P.data s) hσ 0 1)) p = 0 := by
  have hJ := finalFrameLowerStructure G φ a F aL P s
  simpa only [hJ, chordFinalFrameBranes, stripBoundaryBranes,
    timeOneOriginalBackgroundBrane, mixedStageLabels, GraphCoefficients.labels] using
    timeOneOriginalBackgroundPotential_eq_zero G φ (P.data s) none f hflow p

/-- The fixed upper boundary's potential also vanishes for this same
actual final-time-frame datum and the same original graph units. -/
theorem finalFrameUpperPotential_eq_zero [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (p : edgeStage s) :
    discPotential ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 1)
      (chordFinalFrameBranes (P.data s) hσ (unitBranes G φ f none)
        (unitBranes G φ f (some s)) true) (mixedStageDiscMaslov G φ (some s)) p = 0 := by
  have hJ := finalFrameUpperStructure G φ a F aL P s
  simpa only [hJ, chordFinalFrameBranes, stripBoundaryBranes] using
    NativeGraphStage.discPotential_eq_zero G φ s f p

/-- The two original complete boundary potentials cancel for the same
ordinary datum in its final-time frame, with its actual transported lower
and fixed upper boundaries and the same coefficient units. -/
theorem finalFrameBoundaryPotentials_cancel [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : imageSupport G none (chordFlowDiffeomorph (P.data s) hσ 0 1)) (q : edgeStage s) :
    discPotential ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0)
        (chordFinalFrameBranes (P.data s) hσ (unitBranes G φ f none)
        (unitBranes G φ f (some s)) false)
        (imageMaslov G φ none (chordFlowDiffeomorph (P.data s) hσ 0 1)) p +
      discPotential ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 1)
        (chordFinalFrameBranes (P.data s) hσ (unitBranes G φ f none)
          (unitBranes G φ f (some s)) true) (mixedStageDiscMaslov G φ (some s)) q = 0 := by
  rw [finalFrameLowerPotential_eq_zero G φ a F aL P s f hflow,
    finalFrameUpperPotential_eq_zero G φ a F aL P s f q]
  exact zero_add 0

/-- The same already chosen generic circulation cancels the existing
final-frame strip branes' complete boundary potentials over their shared
unchanged original background, for this same family member at every stage. -/
theorem finalFrameBoundaryPotentials_generic_cancel (hb : G.Bridgeless) (s : Finset E)
    (p : imageSupport G none (chordFlowDiffeomorph (P.data s) hσ 0 1)) (q : edgeStage s) :
    discPotential ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 0)
        (chordFinalFrameBranes (P.data s) hσ
          (unitBranes G φ (GenericCirculation.circulation G hb) none)
          (unitBranes G φ (GenericCirculation.circulation G hb) (some s)) false)
        (imageMaslov G φ none (chordFlowDiffeomorph (P.data s) hσ 0 1)) p +
      discPotential ((chordFinalFrameData (P.data s) hσ).complexStructure.freezeSmooth 1)
        (chordFinalFrameBranes (P.data s) hσ
          (unitBranes G φ (GenericCirculation.circulation G hb) none)
          (unitBranes G φ (GenericCirculation.circulation G hb) (some s)) true)
        (mixedStageDiscMaslov G φ (some s)) q = 0 :=
  finalFrameBoundaryPotentials_cancel G φ a F aL P s (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v)) p q

end JainFirst.Pairwise.OrdinaryNativePotentials
