module

public import JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryWeights
public import JainFirst.Pairwise.NativeOrdinaryCurvedBoundary
public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
import all JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual ordinary corrections in the original class-labelled interior

Every original proper-stage broken configuration is an element of the
precise broken summand used by the curved boundary identity. The same
common-threshold correction has that element's full integral class and
scalar coefficient.

The original isolated components have retained index one. The proved
cross-ended energy-index identity and the exact energy of this correction
therefore give retained index two at every neck past the same threshold.
Consequently the actual recovered quotient is an element of the precise
original class-labelled interior used by the compactification consumer.
This is a map of actual solutions into that interior; no injectivity,
quotient collar, boundary convergence or collar coverage is asserted.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open NativeSelectedStageChainFredholm NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

local instance ordinaryBrokenFaceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace ProperStageBrokenConfigurations

/-- The same middle chord and original isolated components, on the
exact broken summand of the curved-boundary consumer. -/
def boundaryFace (b : ProperStageBrokenConfigurations G φ P) :
    NativeOrdinaryCurved.Boundary G φ P b.2.1 b.2.2.1 :=
  Sum.inl ⟨b.2.2.2.1, b.2.2.2.2⟩

/-- Its boundary label is the sum of the two unchanged full integral
quotient classes, in the native outgoing-then-incoming order. -/
theorem boundaryFace_class (b : ProperStageBrokenConfigurations G φ P) :
    NativeOrdinaryCurved.boundaryClass G φ P b.boundaryFace =
      b.2.2.2.2.1.val.polygonClass + b.2.2.2.2.2.val.polygonClass := rfl

end ProperStageBrokenConfigurations

namespace RetainedStageCorrectionFiniteData

/-- The actual correction has exactly the class of this original
element of the prescribed boundary, at the same common threshold. -/
theorem quotient_boundaryFace_class
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    (A.quotient b R hR).polygonClass =
      NativeOrdinaryCurved.boundaryClass G φ P b.boundaryFace :=
  A.quotient_polygonClass_add b R hR

/-- The original quotient coefficient is precisely the scalar weight
of its boundary element in the curved-identity consumer. -/
theorem quotient_boundaryFace_weight
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R)
    {K : Type} [Field K] (f : E → Kˣ) :
    (stageModuliWeight G φ f (A.quotient b R hR) : K) =
      NativeOrdinaryCurved.boundaryWeight G φ P f b.boundaryFace := by
  rw [NativeOrdinaryCurved.boundaryWeight_eq_evaluateClass]
  exact congrArg (fun B ↦ (stripWeight f (stageExponent G φ b.1.val B) : K))
    (A.quotient_boundaryFace_class b R hR)

/-- Both original isolated components have retained index one. Exact
energy addition and the cross-ended retained index formula give index
two for this same correction, throughout its original common interval. -/
theorem nativeStrip_index_two
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (hRegular : RetainedRegular G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    (selectedSection G φ P hw b.1.property (A.nativeStrip b R hR)).linearization.index = 2 := by
  have hLeft :
      (selectedSection G φ P hw b.1.property b.leftRepresentative.val).linearization.index = 1 := by
    apply selectedStage_index_one_of_isolated G φ P hw b.1.property
      b.leftRepresentative.val b.leftRepresentative.property
      (hRegular _ b.1.property _ _ b.leftRepresentative.val b.leftRepresentative.property)
    rw [b.leftRepresentative_point]
    exact b.2.2.2.2.1.property
  have hRight :
      (selectedSection G φ P hw b.1.property b.rightRepresentative.val).linearization.index = 1 := by
    apply selectedStage_index_one_of_isolated G φ P hw b.1.property
      b.rightRepresentative.val b.rightRepresentative.property
      (hRegular _ b.1.property _ _ b.rightRepresentative.val b.rightRepresentative.property)
    rw [b.rightRepresentative_point]
    exact b.2.2.2.2.2.property
  let inputs : Fin (1 + 1) → mixedStageChord G (P.data b.1.val) b.1.val :=
    Fin.cases b.2.2.2.1 (fun _ ↦ b.2.1)
  let outputs : Fin (1 + 1) → mixedStageChord G (P.data b.1.val) b.1.val :=
    Fin.cases b.2.2.1 (fun _ ↦ b.2.2.2.1)
  let pieces : ∀ i : Fin (1 + 1), Strip (P.data b.1.val) (inputs i) (outputs i) :=
    Fin.cases b.leftRepresentative.val (fun _ ↦ b.rightRepresentative.val)
  have hMatch : ∀ i : Fin 1, inputs i.castSucc = outputs i.succ := by
    intro i
    fin_cases i
    rfl
  have hIndex := energy_sub_sum_eq_pi_mul_selectedSection_index_defect
    G φ P hw b.1.property (A.nativeStrip b R hR) inputs outputs pieces rfl hMatch rfl
  change (A.nativeStrip b R hR).energy - (∑ i : Fin 2, (pieces i).energy) =
      Real.pi *
        (((selectedSection G φ P hw b.1.property (A.nativeStrip b R hR)).linearization.index -
          ∑ i : Fin 2,
            (selectedSection G φ P hw b.1.property (pieces i)).linearization.index : ℤ) : ℝ)
    at hIndex
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hIndex
  change (A.nativeStrip b R hR).energy -
      (b.leftRepresentative.val.energy + b.rightRepresentative.val.energy) = Real.pi *
      (((selectedSection G φ P hw b.1.property (A.nativeStrip b R hR)).linearization.index -
        ((selectedSection G φ P hw b.1.property b.leftRepresentative.val).linearization.index +
          (selectedSection G φ P hw b.1.property b.rightRepresentative.val).linearization.index) :
          ℤ) : ℝ) at hIndex
  have hEnergy : (A.nativeStrip b R hR).energy =
      b.leftRepresentative.val.energy + b.rightRepresentative.val.energy := by
    rw [b.leftRepresentative_energy, b.rightRepresentative_energy]
    exact A.energy b R hR
  rw [hEnergy, sub_self, hLeft, hRight, one_add_one_eq_two] at hIndex
  have hZero :
      (((selectedSection G φ P hw b.1.property (A.nativeStrip b R hR)).linearization.index - 2 :
        ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hIndex.symm).resolve_left (ne_of_gt Real.pi_pos)
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp hZero)

/-- The same corrected native quotient belongs to the actual original
index-two interior at precisely the class of its own broken face. -/
def quotientIndexTwoInterior
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (hRegular : RetainedRegular G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    NativeOrdinaryCurved.IndexTwoClassInterior G φ P hw b.1.property b.2.1 b.2.2.1
      (NativeOrdinaryCurved.boundaryClass G φ P b.boundaryFace) :=
  ⟨A.quotient b R hR, A.quotient_boundaryFace_class b R hR,
    ⟨⟨A.nativeStrip b R hR, A.nonstationary b R hR⟩,
      by simp only [quotient, NativeInterface.V2.stripPoint],
      A.nativeStrip_index_two hRegular b R hR⟩⟩

/-- Passing to the class-labelled interior preserves the very same
original correction orbit, without any further selection or reparametrization. -/
@[simp] theorem quotientIndexTwoInterior_val
    (A : RetainedStageCorrectionFiniteData G φ P hw)
    (hRegular : RetainedRegular G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    (A.quotientIndexTwoInterior hRegular b R hR).val = A.quotient b R hR := rfl

end RetainedStageCorrectionFiniteData

end JainFirst.Pairwise.NativeRestoredStage
