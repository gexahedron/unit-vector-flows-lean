module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
public import JainFirst.Pairwise.MixedStageCompatibleAxisSpan
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import all JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.MixedStageBoundaryRotation

/-! A global polynomial extension of an exact projection onto the
twisted moving trace plane. Its value and longitudinal derivative can
therefore be controlled on one compact ball of ordinary retained jets.
The idempotent need not be orthogonal in the given product sup norm. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2
open Unconditional.StageGluing.Frames.Transport (transpose_mul_self_of_mem)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "R³" => Fin 3 → ℝ
local notation "Raw" => D → R³
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Rot" => D → M₃
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "SphereProduct" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => D → Vec3
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Feature" => Raw × Rot

/-- Raw coordinates of the literal sphere inclusion, as a bounded linear map. -/
def rawOfAmbient : Ambient →L[ℝ] Raw := ContinuousLinearMap.pi fun d ↦
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)

/-- Conversion back to the exact Euclidean ambient fibre. -/
def ambientOfRaw : Raw →L[ℝ] Ambient := ContinuousLinearMap.pi fun d ↦
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ R³) d)

@[simp] theorem ambientOfRaw_rawOfAmbient (w : Ambient) :
    ambientOfRaw (rawOfAmbient w) = w := by
  funext d
  exact toLp_ofLp _ _

/-- Fixed native-chart physical tangent injection at the output chord. -/
def cornerRawInjection (c : SphereProduct) : Fibre →L[ℝ] Raw :=
  rawOfAmbient.comp (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) c)

/-- Fixed bounded left inverse of that injection, on the full ambient
model. No varying chart derivative enters the projector. -/
def cornerRawLeftInverse (c : SphereProduct) : Raw →L[ℝ] Fibre :=
  (mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (sphereProductInclusion D c)).comp
    ambientOfRaw

@[simp] theorem cornerRawLeftInverse_cornerRawInjection (c : SphereProduct) (v : Fibre) :
    cornerRawLeftInverse c (cornerRawInjection c v) = v := by
  simp only [cornerRawLeftInverse, cornerRawInjection, ContinuousLinearMap.comp_apply]
  exact sphereProductNormalize_mfderiv_inclusion D c v

theorem cornerRawInjection_apply (c : SphereProduct) (v : Fibre) (d : D) :
    cornerRawInjection c v d = sphereRawTangent (c d) (v d) := by
  change ofLp (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) c v d) = _
  rw [sphereProductInclusion_mfderiv_apply]
  rfl

/-- The different fixed compatible-axis space on each of the two literal
boundary branes, valid at every stage (also the empty one). -/
def edgeAxisPlane (stage : Finset E) (b : Bool) : Submodule ℝ Raw :=
  if b then mixedStageCompatibleAxisModule stage else graphCompatibleAxisModule G φ .vertex

theorem exists_axisProjection (A : Submodule ℝ Raw) :
    ∃ p : Raw →L[ℝ] Raw, (∀ v, p v ∈ A) ∧ (∀ v ∈ A, p v = v) := by
  obtain ⟨Q,hQ⟩ := exists_isCompl A
  exact ⟨(A.projection Q hQ).toContinuousLinearMap,
    fun v ↦ Submodule.projection_apply_mem hQ v,
    fun v hv ↦ Submodule.projection_apply_of_mem_left hQ hv⟩

/-- Fixed before either a strip point or its neck length is supplied. -/
def edgeAxisProjector (stage : Finset E) (b : Bool) : Raw →L[ℝ] Raw :=
  Classical.choose (exists_axisProjection (edgeAxisPlane G φ stage b))

theorem edgeAxisProjector_mem (stage : Finset E) (b : Bool) (x : Raw) :
    edgeAxisProjector G φ stage b x ∈ edgeAxisPlane G φ stage b :=
  (Classical.choose_spec (exists_axisProjection (edgeAxisPlane G φ stage b))).1 x

theorem edgeAxisProjector_apply_of_mem (stage : Finset E) (b : Bool) {x : Raw}
    (hx : x ∈ edgeAxisPlane G φ stage b) : edgeAxisProjector G φ stage b x = x :=
  (Classical.choose_spec (exists_axisProjection (edgeAxisPlane G φ stage b))).2 x hx

/-- Polynomial lift of a velocity, defined on all raw inputs. -/
def edgeAxisLift (b : Bool) (y w : Raw) : Raw :=
  if b then mixedStageBoundaryAxes y w else graphBraneRotationAxis G φ .vertex y w

/-- Per-dart ambient action of an arbitrary matrix field. -/
def applyRawMatrices (A : Rot) (w : Raw) : Raw := fun d ↦ A d *ᵥ w d

theorem applyRawMatrices_smul (A : Rot) (t : ℝ) (v : Raw) :
    applyRawMatrices A (t • v) = t • applyRawMatrices A v := by
  funext d
  exact (A d).mulVecLin.map_smul t (v d)

theorem contDiff_applyRawMatrices :
    ContDiff ℝ ∞ (fun z : Rot × Raw ↦ applyRawMatrices z.1 z.2) := by
  apply contDiff_pi.2
  intro d
  let L : Rot →L[ℝ] M₃ := ContinuousLinearMap.proj d
  let K : Raw →L[ℝ] R³ := ContinuousLinearMap.proj d
  exact (contDiff_mulVec_three (n := ∞)).comp
    ((L.contDiff.comp contDiff_fst).prodMk (K.contDiff.comp contDiff_snd))

theorem edgeAxisLift_smul (b : Bool) (y w : Raw) (t : ℝ) :
    edgeAxisLift G φ b y (t • w) = t • edgeAxisLift G φ b y w := by
  cases b
  · exact graphBraneRotationAxis_smul G φ .vertex y w t
  · funext d
    exact (crossProduct (y d)).map_smul t (w d)

theorem contDiff_edgeAxisLift (b : Bool) :
    ContDiff ℝ ∞ (fun z : Raw × Raw ↦ edgeAxisLift G φ b z.1 z.2) := by
  cases b
  · exact contDiff_graphBraneRotationAxis G φ .vertex
  · exact contDiff_pi.2 fun d ↦ contDiff_crossProduct.comp
      ((show ContDiff ℝ ∞ (fun z : Raw × Raw ↦ z.1 d) by fun_prop).prodMk
        (show ContDiff ℝ ∞ (fun z : Raw × Raw ↦ z.2 d) by fun_prop))

/-- The actual raw tangent induced by compatible axes at a boundary point. -/
def rawAxisVelocity (a y : Raw) : Raw := fun d ↦ a d ⨯₃ y d

theorem rawAxisVelocity_smul (a y : Raw) (t : ℝ) :
    rawAxisVelocity (t • a) y = t • rawAxisVelocity a y := by
  funext d
  exact DFunLike.congr_fun (crossProduct.map_smul t (a d)) (y d)

theorem contDiff_rawAxisVelocity :
    ContDiff ℝ ∞ (fun z : Raw × Raw ↦ rawAxisVelocity z.1 z.2) :=
  contDiff_pi.2 fun d ↦ contDiff_crossProduct.comp
    ((show ContDiff ℝ ∞ (fun z : Raw × Raw ↦ z.1 d) by fun_prop).prodMk
      (show ContDiff ℝ ∞ (fun z : Raw × Raw ↦ z.2 d) by fun_prop))

theorem contDiff_transposeRawMatrices :
    ContDiff ℝ ∞ (fun A : Rot ↦ fun d ↦ (A d)ᵀ) := by
  apply contDiff_pi.2
  intro d
  exact Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ |>.toContinuousLinearEquiv.contDiff.comp
    (show ContDiff ℝ ∞ (fun A : Rot ↦ A d) by fun_prop)

/-- Process an arbitrary model vector by reading, lifting, projecting in
the fixed axis space, and reading back with the inverse matrix. All of
these formulas extend smoothly to arbitrary matrix/position features. -/
def rawProjector (stage : Finset E) (b : Bool) (c : SphereProduct) (z : Feature × Fibre) : Fibre :=
  let y := z.1.1
  let A := z.1.2
  let ι := cornerRawInjection c
  let a := edgeAxisProjector G φ stage b
    (edgeAxisLift G φ b y (applyRawMatrices A (ι z.2)))
  cornerRawLeftInverse c (applyRawMatrices (fun d ↦ (A d)ᵀ) (rawAxisVelocity a y))

theorem contDiff_rawProjector (stage : Finset E) (b : Bool) (c : SphereProduct) :
    ContDiff ℝ ∞ (rawProjector G φ stage b c) := by
  have hA : ContDiff ℝ ∞ (fun z : Feature × Fibre ↦ z.1.2) := contDiff_snd.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun z : Feature × Fibre ↦ z.1.1) := contDiff_fst.comp contDiff_fst
  have hw := contDiff_applyRawMatrices.comp (hA.prodMk ((cornerRawInjection c).contDiff.comp contDiff_snd))
  have ha := (edgeAxisProjector G φ stage b).contDiff.comp
    ((contDiff_edgeAxisLift G φ b).comp (hy.prodMk hw))
  exact (cornerRawLeftInverse c).contDiff.comp (contDiff_applyRawMatrices.comp
    ((contDiff_transposeRawMatrices.comp hA).prodMk
      (contDiff_rawAxisVelocity.comp (ha.prodMk hy))))

theorem rawProjector_smul (stage : Finset E) (b : Bool) (c : SphereProduct)
    (z : Feature) (v : Fibre) (t : ℝ) :
    rawProjector G φ stage b c (z, t • v) = t • rawProjector G φ stage b c (z, v) := by
  simp only [rawProjector, map_smul, applyRawMatrices_smul, edgeAxisLift_smul,
    rawAxisVelocity_smul]

/-- A homogeneous everywhere-smooth value map is literally equal to its
vertical derivative at zero, giving the desired continuous linear map. -/
def featureProjector (stage : Finset E) (b : Bool) (c : SphereProduct) (z : Feature) : Endo :=
  fiberDerivative (rawProjector G φ stage b c) (z, 0)

theorem featureProjector_apply (stage : Finset E) (b : Bool) (c : SphereProduct)
    (z : Feature) (v : Fibre) : featureProjector G φ stage b c z v = rawProjector G φ stage b c (z, v) := by
  have h := hasFDerivAt_fiberDerivative (rawProjector G φ stage b c)
    (p := (z, 0)) ((contDiff_rawProjector G φ stage b c).differentiable (by simp) _)
  have hc : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd0 : HasFDerivAt (fun w : Fibre ↦ rawProjector G φ stage b c (z, w))
      (featureProjector G φ stage b c z) ((0 : ℝ) • v) := by
    have hz : (0 : ℝ) • v = (0 : Fibre) := zero_smul ℝ v
    rw [hz]
    change HasFDerivAt (fun w : Fibre ↦ rawProjector G φ stage b c (z, w))
      (fiberDerivative (rawProjector G φ stage b c) (z, 0)) 0
    exact h
  have hd := hd0.comp_hasDerivAt (0 : ℝ) hc
  rw [Function.comp_def] at hd
  have he : HasDerivAt (fun t : ℝ ↦ t • rawProjector G φ stage b c (z, v))
      (rawProjector G φ stage b c (z, v)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (rawProjector G φ stage b c (z, v))
  rw [show (fun t : ℝ ↦ rawProjector G φ stage b c (z, t • v)) =
    (fun t : ℝ ↦ t • rawProjector G φ stage b c (z, v)) from funext (rawProjector_smul G φ stage b c z v)] at hd
  exact hd.unique he

theorem contDiff_featureProjector (stage : Finset E) (b : Bool) (c : SphereProduct) :
    ContDiff ℝ ∞ (featureProjector G φ stage b c) :=
  (((contDiff_infty_iff_fderiv.mp (contDiff_rawProjector G φ stage b c)).2).clm_comp
    contDiff_const).comp (contDiff_id.prodMk contDiff_const)

/-- Inverting the per-dart proper rotations needs no neighborhood or
chart-basis regularity. -/
theorem applyRawMatrices_transpose_apply (A : Rot) (hA : ∀ d, A d ∈ SO₃) (w : Raw) :
    applyRawMatrices (fun d ↦ (A d)ᵀ) (applyRawMatrices A w) = w := by
  funext d
  simp only [applyRawMatrices, Matrix.mulVec_mulVec, transpose_mul_self_of_mem (hA d),
    Matrix.one_mulVec]

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
