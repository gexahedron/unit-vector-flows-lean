module

public import JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
public import JainFirst.Floer.RoundTrineDiscFramedResidual
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscTrineRange
import all JainFirst.Floer.RoundTrineDiscFramedResidual
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationTrine

/-!
# Exact derivative in the original native Cartesian disc completion

Transport the actual nonlinearly framed residual by the verified weak/native
readouts, retaining the original area measure and every raw jet slot.
At the actual round zero its derivative is exactly the original native
Cartesian CR section, not merely a Fredholm operator of the same index.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2800000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private theorem compactDiscLpRead_write (u : DiscLp V q) :
    compactDiscLpRead (compactDiscLpWrite u) = u := by
  apply Lp.ext
  exact (compactDiscLpRead_ae (compactDiscLpWrite u)).trans
    (by simpa only [compactDiscNorm_measure] using compactDiscLpWrite_ae u)

/-- The literal native-norm moving-frame weak residual of a completed
physical round graph state. The measure readback preserves the field a.e. -/
def roundTrineDiscNativeResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : RoundTrineDiscNativeGraph (q := q) i) : Lp V q μ :=
  compactDiscLpWrite (roundTrineDiscFramedResidual hq i (e (roundTrineDiscNativeWeakEquiv hq i x)).val)

theorem compactDiscLpRead_roundTrineDiscNativeResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : RoundTrineDiscNativeGraph (q := q) i) :
    compactDiscLpRead (roundTrineDiscNativeResidual hq i e x) =
      roundTrineDiscFramedResidual hq i (e (roundTrineDiscNativeWeakEquiv hq i x)).val :=
  compactDiscLpRead_write _

/-- Smoothness is in the original native completion and its original Lp target. -/
theorem contDiffOn_roundTrineDiscNativeResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (hC : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source) :
    ContDiffOn ℝ ∞ (roundTrineDiscNativeResidual hq i e) ((roundTrineDiscNativeWeakEquiv hq i) ⁻¹' e.source) := by
  let L : DiscLp V q →L[ℝ] Lp V q μ := compactDiscLpWrite
  let F := roundTrineDiscFramedResidual hq i
  let Q := roundTrineDiscNativeWeakEquiv hq i
  change ContDiffOn ℝ ∞ ((L : _ → _) ∘ F ∘ fun x ↦ (e (Q x)).val) _
  exact (L.contDiff.comp (contDiff_roundTrineDiscFramedResidual hq i)).comp_contDiffOn
    (hC.comp Q.contDiff.contDiffOn (fun _ hx ↦ hx))

/-- The derivative of the actual nonlinear round section on the native graph
is the original complete Cartesian residual. No chart-state or residual
identification is assumed as a separate input. -/
theorem hasFDerivAt_roundTrineDiscNativeResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hC : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source)
    (hD : HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0) :
    HasFDerivAt (roundTrineDiscNativeResidual hq i e)
      (compactDiscResidualL (p := (q : ℝ≥0∞)) (roundTrineNativePlanes i)) 0 := by
  let X := RoundTrineDiscNativeGraph (q := q) i
  let L : DiscLp V q →L[ℝ] Lp V q μ := compactDiscLpWrite
  let Q := roundTrineDiscNativeWeakEquiv hq i
  let D := boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))
  let c : ℂ := -2 * Complex.I
  let F (ξ : RoundTrineDiscWeakGraph hq i) := roundTrineDiscFramedResidual hq i (e ξ).val
  have hF : HasFDerivAt F (c • D) 0 :=
    hasFDerivAt_roundTrineDiscFramedResidual_chart hq i e he₀ he hC hD
  have hF' : HasFDerivAt F (c • D) (Q (0 : X)) := by rwa [map_zero]
  have hQ : HasFDerivAt (fun x : X ↦ Q x) Q.toContinuousLinearMap 0 :=
    Q.toContinuousLinearMap.hasFDerivAt
  have H : HasFDerivAt (roundTrineDiscNativeResidual hq i e)
      (L.comp ((c • D).comp Q.toContinuousLinearMap)) 0 :=
    L.hasFDerivAt.comp 0 (hF'.comp 0 hQ)
  have heq : L.comp ((c • D).comp Q.toContinuousLinearMap) =
      compactDiscResidualL (p := (q : ℝ≥0∞)) (roundTrineNativePlanes i) := by
    apply ContinuousLinearMap.ext
    intro x
    apply compactDiscLpRead_injective
    change compactDiscLpRead (compactDiscLpWrite (c • D (Q x))) =
      compactDiscLpRead (compactDiscResidualL (roundTrineNativePlanes i) x)
    rw [compactDiscLpRead_write]
    exact (compactTrineDbarL_residual hq (triangleFactorRotation i)
      (roundTrineNativePlanes i) (roundTrineNativePlanes_circle i) x).symm
  rwa [heq] at H


/-- The round complex structure in the true real native model, with the
orthonormal affine coordinates used on the solutions. -/
def roundTrineAmbientPrincipal : T →L[ℝ] T :=
  roundTrineAmbientLinear.symm.toContinuousLinearMap.comp
    ((I • ContinuousLinearMap.id ℝ V).comp roundTrineAmbientLinear.toContinuousLinearMap)

/-- The literal native Cartesian differential in the Euclidean sphere
model: second derivative minus the round structure times first derivative. -/
def roundTrineAmbientResidualL (i : Fin 3) :
    RoundTrineDiscAmbientGraph (q := q) i →L[ℝ] Lp T q μ :=
  ((((ContinuousLinearMap.snd ℝ T T) -
      roundTrineAmbientPrincipal.comp (ContinuousLinearMap.fst ℝ T T)).comp
      (ContinuousLinearMap.snd ℝ T (T × T))).compLpL q μ).comp
        (RoundTrineDiscAmbientGraph (q := q) i).subtypeL

def roundTrineAmbientTargetL : Lp V q μ →L[ℝ] Lp T q μ :=
  roundTrineAmbientLinear.symm.toContinuousLinearMap.compLpL q μ

theorem roundTrineAmbientResidualL_conjugated (i : Fin 3)
    (x : RoundTrineDiscAmbientGraph (q := q) i) :
    roundTrineAmbientResidualL i x =
      roundTrineAmbientTargetL (compactDiscResidualL (roundTrineNativePlanes i)
        (roundTrineDiscAmbientNativeEquiv i x)) := by
  let L := roundTrineAmbientLinear
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let A : (T × T × T) →L[ℝ] T :=
    ((ContinuousLinearMap.snd ℝ T T) -
      roundTrineAmbientPrincipal.comp (ContinuousLinearMap.fst ℝ T T)).comp
      (ContinuousLinearMap.snd ℝ T (T × T))
  let B : (V × V × V) →L[ℝ] V :=
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) -
      I • ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
  have hG : (G x).val = compactDiscRawSlotMapLp L.toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  change A.compLpL q μ x.val = roundTrineAmbientTargetL (B.compLpL q μ (G x).val)
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL x.val, B.coeFn_compLpL (G x).val,
    L.symm.toContinuousLinearMap.coeFn_compLpL (B.compLpL q μ (G x).val),
    compactDiscRawSlotMapLp_ae L.toContinuousLinearMap x.val] with z hA hB hL h
  have h' : (G x).val z = compactDiscRawSlotMap L.toContinuousLinearMap (x.val z) :=
    congrArg (fun u : Lp (V × V × V) q μ ↦ u z) hG |>.trans h
  change A.compLpL q μ x.val z =
    L.symm.toContinuousLinearMap.compLpL q μ (B.compLpL q μ (G x).val) z
  rw [hA, hL, hB, h']
  change (x.val z).2.2 - L.symm (I • L (x.val z).2.1) =
    L.symm (L (x.val z).2.2 - I • L (x.val z).2.1)
  rw [map_sub, L.symm_apply_apply]

/-- The moving-frame nonlinear operator on the actual native model. -/
def roundTrineDiscAmbientResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (x : RoundTrineDiscAmbientGraph (q := q) i) : Lp T q μ :=
  roundTrineAmbientTargetL
    (roundTrineDiscNativeResidual hq i e (roundTrineDiscAmbientNativeEquiv i x))

theorem contDiffOn_roundTrineDiscAmbientResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (hC : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source) :
    ContDiffOn ℝ ∞ (roundTrineDiscAmbientResidual hq i e) ((roundTrineDiscAmbientWeakEquiv hq i) ⁻¹' e.source) := by
  apply roundTrineAmbientTargetL.contDiff.comp_contDiffOn
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  have hG : MapsTo G ((roundTrineDiscAmbientWeakEquiv hq i) ⁻¹' e.source)
      ((roundTrineDiscNativeWeakEquiv hq i) ⁻¹' e.source) := fun _ hx ↦ hx
  exact (contDiffOn_roundTrineDiscNativeResidual hq i e hC).comp G.contDiff.contDiffOn hG

/-- In the actual Euclidean native model the true nonlinear derivative
is the literal two-slot Cartesian operator. -/
theorem hasFDerivAt_roundTrineDiscAmbientResidual (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hC : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source)
    (hD : HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0) :
    HasFDerivAt (roundTrineDiscAmbientResidual hq i e) (roundTrineAmbientResidualL i) 0 := by
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let A := compactDiscResidualL (p := (q : ℝ≥0∞)) (roundTrineNativePlanes i)
  let W : Lp V q μ →L[ℝ] Lp T q μ := roundTrineAmbientTargetL
  have hG : HasFDerivAt (roundTrineDiscNativeResidual hq i e) A (G 0) := by
    rw [G.map_zero]
    exact hasFDerivAt_roundTrineDiscNativeResidual hq i e he₀ he hC hD
  have hF : HasFDerivAt (roundTrineDiscAmbientResidual hq i e)
      (W.comp (A.comp G.toContinuousLinearMap)) 0 :=
    W.hasFDerivAt.comp 0 (hG.comp 0 G.toContinuousLinearMap.hasFDerivAt)
  have heq : roundTrineAmbientResidualL (q := q) i = W.comp (A.comp G.toContinuousLinearMap) :=
    ContinuousLinearMap.ext (roundTrineAmbientResidualL_conjugated i)
  rwa [heq]

end JainFirst.NativeInterface.V2
