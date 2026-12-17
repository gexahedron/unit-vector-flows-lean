module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceAssembly
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueContinuous
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripParameterTopology
import all JainFirst.Unconditional.StageGluing.Frames.Transport.FrameAlgebra

/-! The exact normalized exterior transport is fixed before neck length.
Both alignments cancel against the given output corner; continuity is not
used in these equalities. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Square" => (ChordInterval × ChordInterval)
local notation "q₀" => ((chordStart, chordStart) : Square)

/-- The same right alignment in two factors cancels exactly. -/
theorem normalizedMatrix_cancel {A : M₃}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (L O : M₃) :
    (L * A) * (O * A)ᵀ = L * Oᵀ := by
  rw [Matrix.transpose_mul]
  calc
    (L * A) * (Aᵀ * Oᵀ) = L * (A * Aᵀ) * Oᵀ := by simp only [Matrix.mul_assoc]
    _ = L * Oᵀ := by rw [mul_transpose_self_of_mem hA, Matrix.mul_one]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)

/-- The finite exterior formula extends literally to the same fixed
compactified corner by continuity of the given transports. -/
theorem transport_output_corner (R : NeckRay W) (d : Dart E) :
    ((T R).coords d).matrix q₀ =
      (W.left.coords d).matrix q₀ * W.frames.leftAlign R.val d := by
  let A := W.frames.leftAlign R.val d
  have hL : Tendsto (fun x : ℝ ↦ ((T R).coords d).matrix (stripParameter x, chordStart))
      atBot (𝓝 (((T R).coords d).matrix q₀)) :=
    ((T R).coords d).matrix.continuous.continuousAt.tendsto.comp
      (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)
  have hR : Tendsto (fun x : ℝ ↦
      (W.left.coords d).matrix (stripParameter (x + R.val), chordStart) * A)
      atBot (𝓝 ((W.left.coords d).matrix q₀ * A)) := by
    have hs : Tendsto (fun x : ℝ ↦ stripParameter (x + R.val)) atBot (𝓝 chordStart) :=
      stripParameter_tendsto_atBot.comp (tendsto_atBot_add_const_right atBot R.val tendsto_id)
    exact (((W.left.coords d).matrix.continuous.continuousAt.tendsto.comp
      (hs.prodMk_nhds tendsto_const_nhds)).mul tendsto_const_nhds)
  have he : (fun x : ℝ ↦ ((T R).coords d).matrix (stripParameter x, chordStart)) =ᶠ[atBot]
      (fun x : ℝ ↦ (W.left.coords d).matrix (stripParameter (x + R.val), chordStart) * A) := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    have h := W.frames.left_eq R.val R.property d (x, 0) (by change (0 : ℝ) ∈ Icc 0 1; simp) hx
    have hc : chordParameter 0 = chordStart := projIcc_of_le_left zero_le_one le_rfl
    simpa only [stripMap, hc, Prod.fst, Prod.snd] using h
  exact tendsto_nhds_unique hL (hR.congr' he.symm)

/-- The normalized left rotation field is independent of every neck
choice, including the arbitrary chart at its moving midpoint. -/
theorem normalized_transport_left (R : NeckRay W) (d : Dart E) (z : ℝ × ℝ)
    (hz : z ∈ Floer.closedStrip) (hleft : z.1 ≤ -1) :
    stripMap ((T R).coords d).matrix z * (((T R).coords d).matrix q₀)ᵀ =
      stripMap (W.left.coords d).matrix (z.1 + R.val, z.2) *
        ((W.left.coords d).matrix q₀)ᵀ := by
  rw [W.frames.left_eq R.val R.property d z hz hleft, transport_output_corner W R d]
  exact normalizedMatrix_cancel (W.frames.leftAlign_mem R.val d R.property) _ _

/-- The right normalized rotation uses the fixed two middle-end
matrices. In particular no right alignment is replaced by a limit. -/
theorem normalized_transport_right (R : NeckRay W) (d : Dart E) (z : ℝ × ℝ)
    (hz : z ∈ Floer.closedStrip) (hright : 1 ≤ z.1) :
    stripMap ((T R).coords d).matrix z * (((T R).coords d).matrix q₀)ᵀ =
      (stripMap (W.right.coords d).matrix (z.1 - R.val, z.2) *
        ((W.right.coords d).matrix (chordStart, stripTransportMidpoint))ᵀ *
        (W.left.coords d).matrix (chordFinish, stripTransportMidpoint)) *
          ((W.left.coords d).matrix q₀)ᵀ := by
  rw [W.frames.right_eq R.val R.property d z hz hright,
    W.frames.rightAlign_eq R.val d R.property, transport_output_corner W R d]
  simpa only [Matrix.mul_assoc] using normalizedMatrix_cancel
    (W.frames.leftAlign_mem R.val d R.property)
    (stripMap (W.right.coords d).matrix (z.1-R.val,z.2) *
      ((W.right.coords d).matrix (chordStart,stripTransportMidpoint))ᵀ *
      (W.left.coords d).matrix (chordFinish,stripTransportMidpoint))
    ((W.left.coords d).matrix q₀)

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.normalized_transport_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.normalized_transport_right
