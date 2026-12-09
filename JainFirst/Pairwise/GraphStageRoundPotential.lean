module

public import JainFirst.Floer.GraphStageDiscFibre
public import JainFirst.Pairwise.GraphVertexRoundDiscPotential
import all JainFirst.Floer.GraphStageDiscFibre
import all JainFirst.Pairwise.GraphVertexRoundDiscPotential

/-!
# Complete cancellation of the actual round graph-stage disc sum

The entire original degree-one evaluation fibre is finite and is indexed
by unreplaced physical darts and their two hemispheres. Each actual full
hemisphere class has the same reciprocal edge coefficient. Consequently
the complete original native weighted sum vanishes in characteristic two,
for every stage and point and any choice of nonzero global edge units.

The unit-valued branes are the literal coefficient images of the original
integer graph branes. The existing `Floer.discPotential` consumer is also
computed when an actual Maslov function is supplied with its explicit
degree-one calibration; no native determinant-Maslov identity is asserted.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {K : Type} [Field K]

omit [DecidableEq E] in
/-- The literal coefficient image of the original stage brane gives
the original native upper-boundary coefficient on every full class. -/
theorem unitBranes_stage_weight (s : Finset E) (f : E → Kˣ)
    (B : DiscClass (edgeStage s)) :
    ((unitBranes G φ f (some s)).evaluate B).toMul =
      stageUpperDiscUnitWeight G φ s f B := by
  rw [unitBranes_evaluate, stageUpperDiscUnitWeight_eq_stageDegrees]
  rfl

/-- The native coefficient summed over the entire original round stage
evaluation fibre of total native degree one, with proved finiteness. -/
def graphStageRoundWeightedCount (s : Finset E) (f : E → Kˣ) (p : edgeStage s) : K :=
  letI : Finite (GraphStageDegreeOneEvaluationFiber s p) :=
    Finite.of_equiv (StageEquatorDart s × Bool) (graphStageDegreeOneFibreEquiv s p).symm
  letI := Fintype.ofFinite (GraphStageDegreeOneEvaluationFiber s p)
  ∑ u : GraphStageDegreeOneEvaluationFiber s p,
    (stageUpperDiscUnitWeight G φ s f u.1.val : K)

omit [Fintype V] in
/-- Reindex the entire original fibre while retaining its full actual
hemisphere insertion class. -/
theorem graphStageRoundWeightedCount_eq_class_sum (s : Finset E) (f : E → Kˣ)
    (p : edgeStage s) :
    graphStageRoundWeightedCount G φ s f p =
      ∑ d : StageEquatorDart s, ∑ k : Bool,
        (stageUpperDiscUnitWeight G φ s f
          (graphStageDiscClass s d.val.1 d.property d.val.2 k p) : K) := by
  classical
  let : Finite (GraphStageDegreeOneEvaluationFiber s p) :=
    Finite.of_equiv (StageEquatorDart s × Bool) (graphStageDegreeOneFibreEquiv s p).symm
  let := Fintype.ofFinite (GraphStageDegreeOneEvaluationFiber s p)
  unfold graphStageRoundWeightedCount
  calc
    _ = ∑ a : StageEquatorDart s × Bool,
        (stageUpperDiscUnitWeight G φ s f
          (graphStageDiscClass s a.1.val.1 a.1.property a.1.val.2 a.2 p) : K) := by
      apply Fintype.sum_equiv (graphStageDegreeOneFibreEquiv s p)
      intro u
      rw [graphStageDegreeOneFibreEquiv_class s p u]
    _ = _ := Fintype.sum_prod_type _

/-- Every original dart contributes its two actual hemispheres with
exactly the same original reciprocal edge coefficient. -/
theorem graphStageRoundWeightedCount_eq_sum (s : Finset E) (f : E → Kˣ)
    (p : edgeStage s) :
    graphStageRoundWeightedCount G φ s f p =
      ∑ d : StageEquatorDart s, ∑ _k : Bool, (((f d.val.1)⁻¹ : Kˣ) : K) := by
  rw [graphStageRoundWeightedCount_eq_class_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  rw [stageUpperDiscUnitWeight_hemisphere]

/-- The complete original round weighted count is independent of the
evaluation point in the actual stage. -/
theorem graphStageRoundWeightedCount_independent (s : Finset E) (f : E → Kˣ)
    (p q : edgeStage s) :
    graphStageRoundWeightedCount G φ s f p = graphStageRoundWeightedCount G φ s f q := by
  rw [graphStageRoundWeightedCount_eq_sum, graphStageRoundWeightedCount_eq_sum]

/-- The two actual hemispheres at each inactive dart cancel the entire
original minimal-area stage count in characteristic two. No flow equation
or stage-dependent change of the global edge units is needed. -/
theorem graphStageRoundWeightedCount_eq_zero [CharP K 2] (s : Finset E)
    (f : E → Kˣ) (p : edgeStage s) : graphStageRoundWeightedCount G φ s f p = 0 := by
  rw [graphStageRoundWeightedCount_eq_sum]
  apply Finset.sum_eq_zero
  intro d _
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  simp [nsmul_eq_mul, htwo]

/-- The same already fixed generic circulation works at every original
graph stage, without any further coefficient choice. -/
theorem graphStageRoundWeightedCount_generic_eq_zero (hb : G.Bridgeless)
    (s : Finset E) (p : edgeStage s) :
    graphStageRoundWeightedCount G φ s (GenericCirculation.circulation G hb) p = 0 :=
  graphStageRoundWeightedCount_eq_zero G φ s (GenericCirculation.circulation G hb) p

/-- Feed an actual supplied Maslov function to the existing disc-potential
definition. Its explicit calibration proves finiteness of the original
Maslov-two fibre; the function itself is left unchanged. -/
def graphStageRoundDiscPotential (s : Finset E) (f : E → Kˣ)
    (μ : DiscClass (edgeStage s) → ℤ)
    (hμ : ∀ B, μ B = 2 ↔ ∑ a : E, stageDegrees s B a = 1) (p : edgeStage s) : K :=
  letI : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) μ p) :=
    Finite.of_equiv (StageEquatorDart s × Bool)
      ((graphStageMaslovTwoFibreEquiv_of_calibration s μ hμ p).trans
        (graphStageDegreeOneFibreEquiv s p)).symm
  discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f (some s)) μ p

/-- The existing `discPotential`, for the same actual supplied Maslov
function and coefficient-image brane, is the unconditional original
degree-one weighted count once its calibration is established. -/
theorem graphStageRoundDiscPotential_eq_count (s : Finset E) (f : E → Kˣ)
    (μ : DiscClass (edgeStage s) → ℤ)
    (hμ : ∀ B, μ B = 2 ↔ ∑ a : E, stageDegrees s B a = 1) (p : edgeStage s) :
    graphStageRoundDiscPotential G φ s f μ hμ p =
      graphStageRoundWeightedCount G φ s f p := by
  classical
  let : Finite (GraphStageDegreeOneEvaluationFiber s p) :=
    Finite.of_equiv (StageEquatorDart s × Bool) (graphStageDegreeOneFibreEquiv s p).symm
  let : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) μ p) :=
    Finite.of_equiv (StageEquatorDart s × Bool)
      ((graphStageMaslovTwoFibreEquiv_of_calibration s μ hμ p).trans
        (graphStageDegreeOneFibreEquiv s p)).symm
  let := Fintype.ofFinite (GraphStageDegreeOneEvaluationFiber s p)
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) μ p)
  unfold graphStageRoundDiscPotential discPotential graphStageRoundWeightedCount
  apply Fintype.sum_equiv (graphStageMaslovTwoFibreEquiv_of_calibration s μ hμ p)
  intro u
  exact congrArg (fun z : Kˣ ↦ (z : K)) (unitBranes_stage_weight G φ s f u.1.val)

/-- Every calibrated actual Maslov function gives zero round disc
potential for the literal coefficient image of the original stage brane. -/
theorem graphStageRoundDiscPotential_eq_zero [CharP K 2] (s : Finset E)
    (f : E → Kˣ) (μ : DiscClass (edgeStage s) → ℤ)
    (hμ : ∀ B, μ B = 2 ↔ ∑ a : E, stageDegrees s B a = 1) (p : edgeStage s) :
    graphStageRoundDiscPotential G φ s f μ hμ p = 0 := by
  rw [graphStageRoundDiscPotential_eq_count]
  exact graphStageRoundWeightedCount_eq_zero G φ s f p

/-- The original generic edge circulation also gives the calibrated
existing `discPotential` value at every original stage and point. -/
theorem graphStageRoundDiscPotential_generic_eq_zero (hb : G.Bridgeless)
    (s : Finset E) (μ : DiscClass (edgeStage s) → ℤ)
    (hμ : ∀ B, μ B = 2 ↔ ∑ a : E, stageDegrees s B a = 1) (p : edgeStage s) :
    graphStageRoundDiscPotential G φ s (GenericCirculation.circulation G hb) μ hμ p = 0 :=
  graphStageRoundDiscPotential_eq_zero G φ s (GenericCirculation.circulation G hb) μ hμ p

end JainFirst.Pairwise.GraphCoefficients
