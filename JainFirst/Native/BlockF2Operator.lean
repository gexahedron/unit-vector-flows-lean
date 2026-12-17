module

public import JainFirst.Native.BlockF2Sobolev
public import JainFirst.Native.FredholmWeightedOperators
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockFEnds
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Completed first-order operators in the actual growing block norm

The bounded-jet construction is applied to the literal V2 source, rather than to
the existing one-sided weighted end completion. At a stationary corner this
constructs the actual constant-coefficient CR model and proves its smooth-jet
formula. Fredholmness, an inverse, and realization as the derivative of a native
nonlinear chart are not inferred from boundedness or from the spectral estimate.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open NativeInterface.V2

section JetOperator

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A bounded coefficient acts on the literal two-ended raw V2 jet completion. -/
def blockStripJetOperator
    (M : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ]
      CornerCoordinates) ∞ (volume.restrict Floer.openStrip)) :
    StripW1p δ planes p →L[ℝ] StripLp (E := CornerCoordinates) p :=
  (Lp.operatorMultiplication p M).comp (StripW1p δ planes p).subtypeL

/-- The completed operator is the displayed coefficient on the actual raw jet. -/
theorem blockStripJetOperator_ae
    (M : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ]
      CornerCoordinates) ∞ (volume.restrict Floer.openStrip))
    (v : StripW1p δ planes p) :
    blockStripJetOperator δ planes p M v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ M z (v.val z) :=
  Lp.operatorMultiplication_ae M v.val

/-- The essential coefficient bound controls the actual completed operator norm. -/
theorem norm_blockStripJetOperator_le
    (M : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ]
      CornerCoordinates) ∞ (volume.restrict Floer.openStrip)) :
    ‖blockStripJetOperator δ planes p M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro v
  exact Lp.norm_operatorMultiplication_apply_le M v.val

end JetOperator

/-- The bounded constant-corner coefficient is exactly `∂s + J₀ ∂t` in its chart frame. -/
def cornerDbarCoefficient {t : ℝ} (c : Corner t) :
    CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ] CornerCoordinates :=
  (ContinuousLinearMap.fst ℝ CornerCoordinates CornerCoordinates).comp
      (ContinuousLinearMap.snd ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)) +
    ((cornerStructure c).toLinearMap.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ CornerCoordinates CornerCoordinates).comp
        (ContinuousLinearMap.snd ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates))))

/-- The corner coefficient reads the two actual first-derivative slots. -/
theorem cornerDbarCoefficient_apply {t : ℝ} (c : Corner t)
    (v : CornerCoordinates × CornerCoordinates × CornerCoordinates) :
    cornerDbarCoefficient c v = v.2.1 + cornerStructure c v.2.2 := by
  simp only [cornerDbarCoefficient, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    LinearMap.coe_toContinuousLinearMap']

private theorem cornerDbarMemLp {t : ℝ} (c : Corner t) :
    MemLp (fun _ : ℝ × ℝ ↦ cornerDbarCoefficient c) ∞
      (volume.restrict Floer.openStrip) :=
  memLp_top_of_bound continuous_const.aestronglyMeasurable ‖cornerDbarCoefficient c‖
    (ae_of_all _ fun _ ↦ le_rfl)

private def cornerDbarField {t : ℝ} (c : Corner t) :
    Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ] CornerCoordinates)
      ∞ (volume.restrict Floer.openStrip) :=
  (cornerDbarMemLp c).toLp (fun _ ↦ cornerDbarCoefficient c)

/-- The actual constant-corner model on the two-ended weighted strip completion. -/
def cornerStripDbar {t : ℝ} (c : Corner t) (δ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ (fun side _ ↦ if side then upperCornerPlane c else lowerCornerPlane c) p →L[ℝ]
      StripLp (E := CornerCoordinates) p :=
  blockStripJetOperator δ _ p (cornerDbarField c)

/-- The completed stationary model has the precise weighted smooth first-variation formula.
No derivative of the weight is inserted: the raw slots already weight `ξ_s` and `ξ_t`. -/
theorem cornerStripDbar_realizes {t : ℝ} (c : Corner t) (δ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : StripW1p δ
      (fun side _ ↦ if side then upperCornerPlane c else lowerCornerPlane c) p)
    (ξ : ℝ × ℝ → CornerCoordinates)
    (hreal : (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    cornerStripDbar c δ p v =ᵐ[volume.restrict Floer.openStrip]
      (fun z ↦ Real.exp (δ * |z.1|) •
        (fderivWithin ℝ ξ Floer.closedStrip z (1, 0) + cornerStructure c
          (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)))) := by
  filter_upwards [blockStripJetOperator_ae δ _ p (cornerDbarField c) v,
    (cornerDbarMemLp c).coeFn_toLp, hreal] with z hz hc hξ
  change cornerDbarField c z = cornerDbarCoefficient c at hc
  rw [show cornerStripDbar c δ p v z = cornerDbarField c z (v.val z) from hz, hc, hξ]
  unfold stripJet
  rw [map_smul, cornerDbarCoefficient_apply]

end JainFirst.Native.Slice.Block
