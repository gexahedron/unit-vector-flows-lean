module

public import JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
public import JainFirst.Pairwise.TrineBoundaryFrameSigns
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.NativeInterface.V2.Data
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all JainFirst.Pairwise.TrineHeightFlowStructure

/-!
# Physical boundary frames for the normalized first-height operator

The coherent Euclidean frames pull back through the same actual square
gauge to continuous frames of the original brane tangents. The two endpoint
pairings can consequently be compared with the literal height determinants.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Matrix Set TauCeti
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
local notation "Ambient" => (Vec3 × (Vec3 × Vec3))
local notation "edge" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "B" => trineArcBrane

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)

/-- The selected normalized readout, reversed and then read in the fixed
Euclidean inclusion of the actual sphere product. -/
def TrineSpatialHeightModelReadout.rawInverse (q : Square) : H →L[ℝ] Ambient :=
  (mvfderiv I₃ globalEuclideanEmbedding (u.map q)).comp
    ((trineSpatialIndexNativeNormalizedFrame u.map T R.frame q).symm.toContinuousLinearMap)

/-- The actual inverse normalized frame is continuous on the entire
compactified square when read in the fixed Euclidean ambient space. -/
theorem TrineSpatialHeightModelReadout.continuous_rawInverse : Continuous R.rawInverse := by
  have hInv : Continuous (fun q ↦ (R.frame q).symm.toContinuousLinearMap) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      R.continuous.clm_inverse (fun _ ↦ ContinuousLinearMap.isInvertible_equiv)
  apply continuous_clm_apply.2
  intro v
  have hM : Continuous (fun q : Square ↦ (q, (R.frame q).symm v)) :=
    continuous_id.prodMk (hInv.clm_apply continuous_const)
  have hT := (continuous_trineSpatialCenterFrame_totalSpace u.map T).comp hM
  have hE : Continuous (fun z : TangentBundle I₃ TrineProduct ↦
      (tangentMap I₃ 𝓘(ℝ, Ambient) globalEuclideanEmbedding z).2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Ambient)).continuous.comp
      (contMDiff_globalEuclideanEmbedding.continuous_tangentMap (by simp)))
  refine (hE.comp hT).congr fun q ↦ ?_
  change (tangentMap I₃ 𝓘(ℝ, Ambient) globalEuclideanEmbedding
    ⟨u.map q, trineSpatialCenterFrame u.map T q ((R.frame q).symm v)⟩).2 = _
  rw [tangentMap_snd, ← mvfderiv_apply_eq_mfderiv_apply]
  rfl

/-- Reading through the inverse gauge and the sphere inclusion loses no
native tangent vector. -/
theorem TrineSpatialHeightModelReadout.rawInverse_injective (q : Square) :
    Injective (R.rawInverse q) :=
  (globalEuclideanEmbedding_derivative_injective (u.map q)).comp
    (trineSpatialIndexNativeNormalizedFrame u.map T R.frame q).symm.injective

/-- The actual boundary path reads exactly its physical edge point. -/
theorem trineStripBoundaryPath_embedding (b : Bool) (t : I) :
    (B b).embedding (trineStripBoundaryPath u b t) = u.map (t, edge b) := by
  cases b <;> rfl

/-- A normalized plane pulls back to precisely the derivative range of the
original brane, in the fixed Euclidean ambient coordinates. -/
theorem TrineSpatialHeightModelReadout.rawInverse_plane (b : Bool) (s : ℝ) :
    (R.planes b s).map (R.rawInverse (stripParameter s, edge b)).toLinearMap =
      (mvfderiv (B b).model (globalEuclideanEmbedding ∘ (B b).embedding)
        (trineStripBoundaryPath u b (stripParameter s))).range := by
  let q : Square := (stripParameter s, edge b)
  let p := trineStripBoundaryPath u b (stripParameter s)
  let A := trineSpatialIndexNativeNormalizedFrame u.map T R.frame q
  have hp : (B b).embedding p = u.map q := trineStripBoundaryPath_embedding b _
  have hPlane : (R.planes b s).map A.symm.toLinearMap = (B b).tangent p := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply (tangentAt_iff_mem_tangent (B b)
        (trineArcBrane_isSmoothEmbedding b).isEmbedding.injective p hp _).mp
      exact (trineMaslovNormalizedPlanes_mem u.map T
        (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u) b s w).mp hw
    · intro hv
      refine ⟨A v, ?_, A.symm_apply_apply v⟩
      apply (trineMaslovNormalizedPlanes_mem u.map T
        (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u) b s (A v)).mpr
      change (B b).TangentAt (u.map q) (A.symm (A v))
      rw [A.symm_apply_apply]
      exact (tangentAt_iff_mem_tangent (B b)
        (trineArcBrane_isSmoothEmbedding b).isEmbedding.injective p hp v).mpr hv
  change (R.planes b s).map
    (((mvfderiv I₃ globalEuclideanEmbedding (u.map q)).toLinearMap).comp A.symm.toLinearMap) = _
  rw [Submodule.map_comp, hPlane]
  rw [mvfderiv_comp p (contMDiff_globalEuclideanEmbedding.mdifferentiableAt (by simp))
    ((trineArcBrane_isSmoothEmbedding b).contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hp]
  rfl

/-- A complete normalized boundary frame gives a complete physical frame of
the actual embedded brane, including both compactified strip ends. -/
def TrineSpatialHeightModelReadout.physicalBoundaryFrame
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H)) (b : Bool) :
    C(ChordInterval, R³ →L[ℝ] Ambient) :=
  ⟨fun t ↦ (R.rawInverse (t, edge b)).comp (C b t),
    (R.continuous_rawInverse.comp (continuous_id.prodMk continuous_const)).clm_comp (C b).continuous⟩

/-- The physical pullback frame is injective at every compactified point. -/
theorem TrineSpatialHeightModelReadout.physicalBoundaryFrame_injective
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H)) (hC : ∀ b t, Injective (C b t))
    (b : Bool) (t : I) : Injective (R.physicalBoundaryFrame C b t) :=
  (R.rawInverse_injective (t,edge b)).comp (hC b t)

/-- Its range is the literal derivative range of the original brane
embedding, with no change of the boundary atlas. -/
theorem TrineSpatialHeightModelReadout.physicalBoundaryFrame_range
    (C : Bool → C(ChordInterval, R³ →L[ℝ] H))
    (hC : ∀ b s, (C b (stripParameter s)).range = R.planes b s) (b : Bool) (s : ℝ) :
    (R.physicalBoundaryFrame C b (stripParameter s)).range =
      (mvfderiv (B b).model (globalEuclideanEmbedding ∘ (B b).embedding)
        (trineStripBoundaryPath u b (stripParameter s))).range := by
  change ((R.rawInverse (stripParameter s, edge b)).comp (C b (stripParameter s))).range = _
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hC]
  exact R.rawInverse_plane b s

/-- The height flow depends only on elapsed time. This identifies the
reverse endpoint differential with the one in the physical sign formula. -/
theorem prescribedHeight_chordFlow_elapsed (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p) (s t : ℝ) :
    chordFlow D s t = trineInterpolatedFlow ε 1 (t - s) := by
  rw [← prescribedHeight_chordFlow D ε hH,
    prescribedHeight_chordFlow_eq_rotations D ε hH,
    prescribedHeight_chordFlow_eq_rotations D ε hH]
  simp only [heightTupleRotation, sub_zero]

end JainFirst.Pairwise.TrineAmbient
