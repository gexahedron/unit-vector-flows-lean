module

public import JainFirst.Floer.GraphDiscSection
public import JainFirst.Floer.GraphCliffordDiscTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
public import JainFirst.Floer.RoundDiscProductEquatorOffShell
public import JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
public import JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundDiscProductEquatorOffShell
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.RoundDiscHamiltonianTransportResidual
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Native.SliceBlockGeometry

/-!
# Actual nonlinear sections of all Clifford hemisphere branches

The one active scalar hemisphere carries its genuine native nonlinear
section. Every other scalar factor retains its own constant-equator
section. Both hemispheres and all phases are handled, with the reciprocal
sphere rotation transported in the actual inverse differential frame.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "rot" => TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

/-- The actual scalar frame, including the inverse differential for the
outer hemisphere's genuine reciprocal round rotation. -/
def graphCliffordFactorFrame (hq : 2 < q) (k : Bool) (a : Circle) :
    ∀ moving (x : W(graphCliffordFactorPlanes moving)) z,
      TangentSpace (𝓡 2) (graphCliffordFactorMap hq k a moving x z) ≃L[ℝ] F
  | false, x, z => roundDiscEquatorNativeFrame hq a x z
  | true, x, z => by
    cases k
    · exact roundTorusMovingHemisphereDiscNativeFrame hq a x z
    · exact roundDiscHamiltonianTransport_frame rot
        (roundTorusMovingHemisphereDiscNativeFrame hq a⁻¹ x z)

/-- The scalar residual uses the original hemisphere or equator
completion. The reciprocal target transport leaves this readout unchanged. -/
def graphCliffordFactorResidual (hq : 2 < q) :
    (moving : Bool) → W(graphCliffordFactorPlanes moving) → Lp F q μ
  | false => roundDiscEquatorNativeResidual
  | true => roundTorusMovingHemisphereDiscNativeSection hq

/-- Each original scalar factor has its constructed nonlinear physical
section on the same established tube, with its exact original centre. -/
def graphCliffordFactorSection (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool) :
    GraphDiscSection (p := (q : ℝ≥0∞)) (graphCliffordFactorPlanes moving)
      TiltedTorus.sphereStructure (graphCliffordFactorMap hq k a moving 0) roundDiscSphereEquator := by
  obtain ⟨hU, h0, hC, hD, hT⟩ := graphCliffordFactor_tubularRealization hq k a moving
  refine {
    U := graphCliffordFactorRegion hq moving, core := graphCliffordFactorCore hq moving,
    map := graphCliffordFactorMap hq k a moving, frame := graphCliffordFactorFrame hq k a moving,
    residual := graphCliffordFactorResidual hq moving,
    open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := rfl, tube := hT,
    boundary := fun x _ w ↦ graphStageTube_scalar_boundary hq k a moving x w,
    core_smooth := graphDiscTube_core_smooth _ hC hT,
    residual_smooth := ?_, residual_zero := ?_, residual_physical := ?_
  }
  · cases moving
    · exact (roundDiscEquatorNativeResidual (q := q)).contDiff.contDiffOn
    · exact (contDiff_roundTorusMovingHemisphereDiscNativeSection hq).contDiffOn
  · cases moving
    · exact (roundDiscEquatorNativeResidual (q := q)).map_zero
    · exact roundTorusMovingHemisphereDiscNativeSection_zero hq
  · intro x hx
    cases moving
    · exact roundDiscEquatorNativeResidual_ae_physical hq a hx
    · cases k
      · exact roundTorusMovingHemisphereDiscNativeSection_ae_physical hq a hx
      · have ho : ∀ᵐ z ∂μ, z ∈ openDisc := by
          unfold surfaceMeasure
          exact ae_restrict_mem isOpen_ball.measurableSet
        filter_upwards [roundTorusMovingHemisphereDiscNativeSection_ae_physical hq a⁻¹ hx, ho]
          with z hres hz
        have h := roundDiscHamiltonianTransport_cartesian rot TiltedTorus.sphereStructure
          (roundTorusMovingHemisphereDiscNativeCore_smooth hq a⁻¹ hx) hz
          (roundTorusMovingHemisphereDiscNativeFrame hq a⁻¹ x z)
        rw [TiltedTorus.pullback_sphereRotation_structure] at h
        exact hres.trans h.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every chosen active coordinate and either hemisphere gives a smooth
whole-product nonlinear CR section on the literal original completion. -/
theorem exists_graphCliffordDiscSection (hq : 2 < q) (j : ι) (k : Bool) (a : ι → Circle) :
    Nonempty (GraphDiscSection (p := (q : ℝ≥0∞)) (graphCliffordDiscPlanes j)
      (potentialProductStructure ι) (graphCliffordDiscMap hq j k a 0)
      (Set.pi Set.univ (fun _ : ι ↦ roundDiscSphereEquator))) := by
  let : Nonempty ι := ⟨j⟩
  let P : ι → ℂ → Submodule ℝ F := fun i ↦ graphCliffordFactorPlanes (decide (i = j))
  have h := exists_graphDiscPiSection P (fun _ ↦ TiltedTorus.sphereStructure)
    (potentialProductStructure ι) Native.Slice.Block.productStructure_apply
    (fun i ↦ graphCliffordFactorMap hq k (a i) (decide (i = j)) 0)
    (fun _ ↦ roundDiscSphereEquator) (fun i ↦ graphCliffordFactorSection hq k (a i) (decide (i = j)))
  have hc : (fun z i ↦ graphCliffordFactorMap hq k (a i) (decide (i = j)) 0 z) =
      graphCliffordDiscMap hq j k a 0 := by
    funext z i
    change _ = graphCliffordFactorMap hq k (a i) (decide (i = j))
      (graphDiscPiDomainEquiv P 0 i) z
    rw [(graphDiscPiDomainEquiv P).map_zero]
    rfl
  rw [hc] at h
  exact h

end JainFirst.NativeInterface.V2
