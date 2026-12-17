module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Matrices
public import JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
public import JainFirst.Unconditional.StageGluing.Frames.Transport.FrameAlgebra
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# The orthogonal twist of the literal ordinary-stage splice frame

Use the fixed compactified exterior corner as an anchor. Its physical
point is the original output chord at time zero at every neck length.
The inverse of the *given* rotation derivative at that corner is the
constant model twist. Its ambient readout at any other point is the
original transport matrix there times the transpose of the matrix at the
corner, acting on the fixed native chart frame of the output chord.

In particular no varying chart basis is required to depend continuously
on the neck length. The argument works on the original entire frame ray,
including at the base stage, without a new non-antipodality threshold.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport (transpose_mul_self_of_mem)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "q₀" => ((chordStart, chordStart) : Square)

section Transport

variable {D : Type} [Fintype D] {U : C(Square, D → UnitSphere)}
  (T : StripProductTransport U)

local notation "Fibre" => D → Plane
local notation "base" => ((stripTransportMidpoint, stripTransportMidpoint) : Square)

/-- The actual sphere rotation differential between its two native
Euclidean model coordinates is a real linear isometry. The SO(3) matrix
is not being asserted to induce an orientation-preserving model change. -/
def dartCornerRead (d : D) : Plane ≃ₗᵢ[ℝ] Plane := by
  let x := U base d
  let R := TiltedTorus.sphereRotation (T.rotations q₀ d)
  let A := R.mfderivToContinuousLinearEquiv (by simp) x
  let fromM := (tangentSpaceCastModel (𝓡 2) x).symm
  let toM := tangentSpaceCastModel (𝓡 2) (R x)
  refine { ((fromM.trans A).trans toM).toLinearEquiv with norm_map' := ?_ }
  intro z
  change ‖toM (A (fromM z))‖ = ‖z‖
  have he : A (fromM z) = mfderiv (𝓡 2) (𝓡 2) R x (fromM z) :=
    DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe R (by simp)) (fromM z)
  calc
    ‖toM (A (fromM z))‖ = ‖toM (mfderiv (𝓡 2) (𝓡 2) R x (fromM z))‖ :=
      congrArg (fun w : TangentSpace (𝓡 2) (R x) ↦ ‖toM w‖) he
    _ = ‖tangentSpaceCastModel (𝓡 2) x (fromM z)‖ :=
      norm_cast_mfderiv_sphereRotation (T.rotations q₀ d) x (fromM z)
    _ = ‖z‖ := congrArg norm ((tangentSpaceCastModel (𝓡 2) x).apply_symm_apply z)

/-- The product's actual model readout at the fixed compactified corner. -/
def cornerModelRead : Fibre ≃ₗᵢ[ℝ] Fibre :=
  { ((T.tangentFromModel q₀).trans (tangentSpaceCastModel (sphereProductModel D) (U q₀))).toLinearEquiv with
    norm_map' := T.norm_tangentFromModel q₀ }

/-- The product readout is exactly the product of the actual per-dart
sphere rotation differentials. -/
theorem cornerModelRead_apply (x : Fibre) (d : D) :
    cornerModelRead T x d = dartCornerRead T d (x d) := by
  let R := TiltedTorus.sphereRotation (T.rotations q₀ d)
  let A := R.mfderivToContinuousLinearEquiv (by simp) (U base d)
  have he : A (x d) = mfderiv (𝓡 2) (𝓡 2) R (U base d) (x d) :=
    DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe R (by simp)) (x d)
  change (T.tangentFromModel q₀ x d : Plane) = (A (x d) : Plane)
  rw [T.tangentFromModel_apply]
  exact (TiltedTorus.mfderiv_productRotation (T.rotations q₀) (U base) x d).trans he.symm

/-- One constant in-strip real isometry of the original model fibre. -/
def cornerTwist : Fibre ≃ₗᵢ[ℝ] Fibre := (cornerModelRead T).symm

/-- The twist on the sup-norm product is the product of real orthogonal
maps on the Euclidean dart planes, with no complex-linearity assertion. -/
theorem cornerTwist_apply (x : Fibre) (d : D) :
    cornerTwist T x d = (dartCornerRead T d).symm (x d) := by
  apply (dartCornerRead T d).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← cornerModelRead_apply]
  exact congrFun ((cornerModelRead T).apply_symm_apply x) d

/-- Exact ambient reader after the twist, in a fixed native corner frame. -/
theorem ambientTangentFrame_cornerTwist_apply (q : Square) (x : Fibre) (d : D) :
    ofLp (T.ambientTangentFrame q (cornerTwist T x) d) =
      T.matrixMap q d *ᵥ ((T.matrixMap q₀ d)ᵀ *ᵥ sphereRawTangent (U q₀ d) (x d)) := by
  have hCorner : T.matrixMap q₀ d *ᵥ sphereRawTangent (U base d) (cornerTwist T x d) =
      sphereRawTangent (U q₀ d) (x d) := by
    rw [← T.ambientTangentFrame_apply q₀ (cornerTwist T x) d]
    change ofLp (mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3)
      (sphereProductInclusion D) (U q₀) (T.tangentFromModel q₀ (cornerTwist T x)) d) = _
    rw [sphereProductInclusion_mfderiv_apply]
    change sphereRawTangent (U q₀ d) (cornerModelRead T (cornerTwist T x) d) = _
    rw [cornerTwist, LinearIsometryEquiv.apply_symm_apply]
  have hcancel (w : Fin 3 → ℝ) :
      (T.matrixMap q₀ d)ᵀ *ᵥ (T.matrixMap q₀ d *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec]
    change ((((T.coords d).matrix q₀)ᵀ * ((T.coords d).matrix q₀)) *ᵥ w) = w
    rw [transpose_mul_self_of_mem ((T.coords d).orthogonal q₀), Matrix.one_mulVec]
  rw [T.ambientTangentFrame_apply, ← hCorner, hcancel]

end Transport

section Retained

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)

/-- At the anchor the actual preglue has its literal original output chord
and the Hamiltonian straightening is at time zero. -/
theorem neckCore_straightened_corner (R : NeckRay W) : (MixedStageCompatibleCoreMap.straightened (neckCore W R) W.axes) q₀ =
      output.val chordStart := by
  rw [MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (mixedStageRoundData W.axes) 0 0 ((neckCore W R).map q₀) = _
  rw [chordFlow_self]
  exact ((W.frames.construction R.val R.property).physical G φ P).2.1 chordStart

/-- The twisted ambient frame is jointly continuous on the original neck
ray times the compactified square. It is built from the given matrices,
not from a new coordinate choice varying freely with the parameter. -/
theorem continuous_neckCore_twisted_ambient (hW : NeckContinuousFrames W) (x : Fibre) :
    Continuous (fun p : NeckRay W × Square ↦
      (T p.1).ambientTangentFrame p.2 (cornerTwist (T p.1) x)) := by
  apply continuous_pi
  intro d
  have h : Continuous (fun p : NeckRay W × Square ↦
      (((T p.1).coords d).matrix p.2) *ᵥ
        ((((T p.1).coords d).matrix q₀)ᵀ *ᵥ sphereRawTangent (output.val chordStart d) (x d))) :=
    ((hW.matrix d).comp continuous_fst |>.eval continuous_snd).matrix_mulVec
      (((hW.matrix d).comp continuous_fst |>.eval continuous_const).matrix_transpose.matrix_mulVec continuous_const)
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp h).congr
    fun p ↦ ?_
  apply ofLp_injective (p := 2)
  change ofLp (toLp 2 _) = _
  rw [ofLp_toLp, ambientTangentFrame_cornerTwist_apply, neckCore_straightened_corner W p.1] ; rfl

end Retained

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.cornerTwist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.cornerTwist_apply

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.ambientTangentFrame_cornerTwist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.ambientTangentFrame_cornerTwist_apply

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.continuous_neckCore_twisted_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.continuous_neckCore_twisted_ambient
