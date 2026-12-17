module

public import JainFirst.Pairwise.TrineSpatialIndexProjectionDecay
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Actual trine projection data for the common-end index

The finite and limiting spanning fields are the concrete simultaneous
trine rotations and the independent vertical equator rotations. This
packages both boundary projector estimates in the end orientation of the
canonical integer index.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "outputTail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "tail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
attribute [local instance] complexEuclideanRealInnerProduct

/-- Turn the actual normalized model coordinates into physical tangent
readouts without changing any of the trace planes. -/
def trineSpatialIndexNativeNormalizedFrame
    (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (E : Q → Fibre ≃L[ℝ] H) (q : Q) : TangentSpace I₃ (f q) ≃L[ℝ] H :=
  (trineSpatialCenterFrame f T q).symm.trans (E q)

theorem trineMaslovSpatialReadout_nativeNormalizedFrame
    (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (E : Q → Fibre ≃L[ℝ] H) (q : Q) :
    trineMaslovSpatialReadout f T (trineSpatialIndexNativeNormalizedFrame f T E) q = E q := by
  apply DFunLike.ext
  intro v
  change E q ((trineSpatialCenterFrame f T q).symm (trineSpatialCenterFrame f T q v)) = E q v
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)

local notation "E" => trineMaslovSpatialReadout u.map T A
local notation "He" => trineMaslovStripSupport u
local notation "L" => trineMaslovNormalizedPlanes u.map T A He
local notation "Qend" => trineSpatialIndexNormalizedLimitPlanes u.map T A He
local notation "K" => trineSpatialIndexedMap u.map

/-- The projectors for all literal normalized trine trace planes are smooth,
and both their values and true longitudinal first derivatives
decay to the actual normalized chord planes. -/
theorem trineSpatial_actualNormalizedProjectionData
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hEc : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A) Floer.closedStrip)
    (hEend : ∀ (out j : Bool), ∀ᶠ s in outputTail out, E (stripParameter s, edge j) = E (side out, edge j)) :
    (∀ j, ContDiff ℝ ∞ (fun s : ℝ ↦ (L j s).starProjection)) ∧
      ∀ j d, ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail d,
        ‖(L j s).starProjection - (Qend (!d) j).starProjection‖ +
        ‖deriv (fun r ↦ (L j r).starProjection) s‖ ≤ C * Real.exp (-γ * |s|) := by
  refine ⟨fun j ↦ contDiff_trineSpatialIndexNormalizedTraceProjection u.map T A He
    trineSpatialBoundaryVelocity trineSpatialTangentAt_exists_boundaryAxes
    u.smooth contDiff_trineSpatialBoundaryVelocity hEc j, ?_⟩
  intro j d
  obtain ⟨C, hC, h⟩ := exists_trineSpatial_indexNormalizedProjection_tail_C1 u T A
    trineSpatialBoundaryVelocity trineSpatialTangentAt_exists_boundaryAxes
    contDiff_trineSpatialBoundaryVelocity hCert hγ hDecay (!d) (ha (!d)) j (hEend (!d) j)
  have he : outputTail (!d) = tail d := by cases d <;> rfl
  rw [he] at h
  exact ⟨C, hC.le, h⟩

end JainFirst.Pairwise.TrineAmbient
