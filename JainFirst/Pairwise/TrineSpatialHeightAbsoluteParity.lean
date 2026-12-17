module

public import JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames
import all JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment
import all JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity

/-!
# Absolute parity of the actual first-height derivative

The endpoint signs are calibrated using the two global physical rotation
frames. Every compactified strip boundary has a continuous change of real
frame, whose determinants have the same sign at its two ends. This identifies
the actual native Fredholm parity with the prescribed four chord degrees.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "R³" => (Fin 3 → ℝ)
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Ambient" => (Vec3 × (Vec3 × Vec3))
local notation "edge" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "B" => trineArcBrane

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)

/-- Read the two endpoint columns in the original native tangent fibre. -/
def TrineSpatialHeightModelReadout.endpointPhysicalFrame
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H)) (d b : Bool) :
    R³ →ₗ[ℝ] TangentSpace I₃ (globalArcEndPoint (k (!d)).1 (k (!d)).2) :=
  (trineSpatialIndexNativeNormalizedFrame u.map T R.frame (edge d,edge b)).symm.toLinearMap.comp
    (C b (edge d)).toLinearMap

/-- The selected inverse-flow formula reads the exact normalized endpoint
columns, including the upper time-one transport. -/
theorem TrineSpatialHeightModelReadout.endpointPhysicalFrame_readout
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H)) (d b : Bool) (a : R³) :
    C b (edge d) a =
      trineSpatialRoundPointCoordinates (globalArcEndPoint (k (!d)).1 (k (!d)).2)
        (mfderiv I₃ I₃ (chordFlow D (edge b : ℝ) 0)
          (globalArcEndPoint (k (!d)).1 (k (!d)).2) (R.endpointPhysicalFrame C d b a)) := by
  have h := R.native_endFormula (!d) (edge b) (R.endpointPhysicalFrame C d b a)
  have he : (if (!d) = true then chordStart else chordFinish) = edge d := by cases d <;> rfl
  rw [he] at h
  change (trineSpatialIndexNativeNormalizedFrame u.map T R.frame (edge d,edge b))
    ((trineSpatialIndexNativeNormalizedFrame u.map T R.frame (edge d,edge b)).symm (C b (edge d) a)) = _ at h
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

/-- Its ambient readback is the same continuous physical boundary frame. -/
theorem TrineSpatialHeightModelReadout.endpointPhysicalFrame_raw
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H))
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (d b : Bool) (a : R³) :
    mvfderiv I₃ globalEuclideanEmbedding (globalArcEndPoint (k (!d)).1 (k (!d)).2)
      (R.endpointPhysicalFrame C d b a) = R.physicalBoundaryFrame C b (edge d) a := by
  have hp : u.map (edge d,edge b) = globalArcEndPoint (k (!d)).1 (k (!d)).2 := by
    cases d
    · exact (u.atOutput _).trans (ha true _)
    · exact (u.atInput _).trans (ha false _)
  change mvfderiv I₃ globalEuclideanEmbedding _ _ =
    mvfderiv I₃ globalEuclideanEmbedding (u.map (edge d,edge b)) _
  rw [hp]
  rfl

/-- The normalized endpoint pairing is exactly the physical pairing used
for the already computed height determinant. -/
theorem TrineSpatialHeightModelReadout.endpointPairing_eq_height
    (ε : ℝ) (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H)) (d : Bool) :
    (fun i j : Fin 3 ↦ (inner ℂ (C false (edge d) (Pi.single i 1))
      (C true (edge d) (Pi.single j 1))).im) =
      heightEndpointFramePairing (k (!d)).1 (k (!d)).2 ε (R.endpointPhysicalFrame C d) := by
  ext i j
  simp only [heightEndpointFramePairing, symplecticBoundaryPairingMatrix,
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, LinearMap.comp_apply]
  rw [R.endpointPhysicalFrame_readout C d false, R.endpointPhysicalFrame_readout C d true]
  change (inner ℂ
    (trineSpatialRoundPointCoordinates _ (mfderiv I₃ I₃ (chordFlow D 0 0) _ _))
    (trineSpatialRoundPointCoordinates _ (mfderiv I₃ I₃ (chordFlow D 1 0) _ _))).im = _
  have h00 : chordFlow D 0 0 = id := funext (chordFlow_self D 0)
  have h10 : chordFlow D 1 0 = trineInterpolatedFlow ε 1 (-1) := by
    simpa only [zero_sub] using prescribedHeight_chordFlow_elapsed ε hH 1 0
  rw [h00, mfderiv_id, trineSpatialRoundPointCoordinates_area, h10]
  rfl

private theorem imaginary_relative_eq_endpointPairing
    (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    (W : Bool → Bool → U₃) (C : Bool → C(ChordInterval, R³ →L[ℝ] H))
    (hC : ∀ b d, C b (edge d) = stripMatrixRealFrame (W b d : Mat)) (d : Bool) :
    (((W false d)⁻¹ * W true d : U₃) : Mat).map Complex.im =
      fun i j : Fin 3 ↦ (inner ℂ (C false (edge d) (Pi.single i 1))
        (C true (edge d) (Pi.single j 1))).im := by
  rw [map_imaginary_stripUnitaryRelative_eq_symplecticPairing form hform]
  ext i j
  rw [← hform, hC false d, hC true d, stripMatrixRealFrame_single, stripMatrixRealFrame_single]

/-- Coherent normalized boundary parity is precisely the difference of the
four prescribed physical height-chord degrees. -/
theorem TrineSpatialHeightBoundaryIndexRealization.absoluteParity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    {index : ℤ} (h : TrineSpatialHeightBoundaryIndexRealization R index) :
    (index : ZMod 2) =
      (if (k false).1 = (k false).2 then 0 else 1) -
      (if (k true).1 = (k true).2 then 0 else 1) := by
  obtain ⟨W,C,hCi,hCP,hCe,hParity⟩ := h
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hEq (d : Bool) : (((W false d)⁻¹ * W true d : U₃) : Mat).map Complex.im =
      heightEndpointFramePairing (k (!d)).1 (k (!d)).2 ε (R.endpointPhysicalFrame C d) :=
    (imaginary_relative_eq_endpointPairing form hform W C hCe d).trans
      (R.endpointPairing_eq_height ε hH C d)
  rw [hEq false, hEq true] at hParity
  have hp (b d : Bool) : (B b).embedding (trineStripBoundaryPath u b (edge d)) =
      globalArcEndPoint (k (!d)).1 (k (!d)).2 := by
    rw [trineStripBoundaryPath_embedding]
    cases d
    · exact (u.atOutput _).trans (ha true _)
    · exact (u.atInput _).trans (ha false _)
  have hSign := heightEndpointFramePairing_sign_product
    (fun d ↦ (k (!d)).1) (fun d ↦ (k (!d)).2) ε
    (trineStripBoundaryPath u) (R.physicalBoundaryFrame C)
    (R.physicalBoundaryFrame_injective C hCi)
    (R.physicalBoundaryFrame_range C hCP) hp
    (R.endpointPhysicalFrame C) (R.endpointPhysicalFrame_raw C ha)
  have hI := index_parity_eq_orientedIntersectionDegree_sub
    (det_heightIntersectionMatrix_ne_zero (k true).1 (k true).2 hε hπ)
    (det_heightIntersectionMatrix_ne_zero (k false).1 (k false).2 hε hπ)
    (hParity.trans hSign)
  change (index : ZMod 2) = heightIntersectionDegree (k true).1 (k true).2 ε -
    heightIntersectionDegree (k false).1 (k false).2 ε at hI
  rw [heightIntersectionDegree_eq _ _ hε hπ, heightIntersectionDegree_eq _ _ hε hπ] at hI
  have hSub (a b : ZMod 2) : a - b = b - a := by fin_cases a <;> fin_cases b <;> decide
  exact hI.trans (hSub _ _)

end JainFirst.Pairwise.TrineAmbient
