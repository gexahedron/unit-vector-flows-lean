module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Main
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes

/-! The exact alignments in the ordinary splice parametrix read the same
compact physical phase coordinates selected before gluing. The equality
is of the two literal isometries, not just of their behaviours at zero. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Comparison
open NativeOrdinaryTwistedSpliceSource NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

/-- Injectivity on the actual original tube radius detects equality of
two isometric linear fibre readings, since any vector scales into it. -/
private theorem eq_of_same_tube_of_isometric
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → Z) {r : ℝ} (hr : 0 < r) (hT : InjOn T (ball (0 : X) r))
    (e f : X →L[ℝ] X) (he : ∀ x, ‖e x‖ = ‖x‖) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (h : ∀ x, T (e x) = T (f x)) (x : X) : e x = f x := by
  let c := r / (2 * (‖x‖ + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcx : ‖c • x‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp [c]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg x])
  have hec : e (c • x) ∈ ball (0 : X) r := by
    rw [mem_ball,dist_zero_right,he]
    exact hcx
  have hfc : f (c • x) ∈ ball (0 : X) r := by
    rw [mem_ball,dist_zero_right,hf]
    exact hcx
  have hEq := hT hec hfc (h (c • x))
  rw [map_smul,map_smul] at hEq
  exact smul_right_injective X hc.ne' hEq

private theorem shifted_compactTube_axes_eq {V E : Type} [Fintype E]
    {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {a b : Dart E → Vec3} {m n : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {S : StripProductTransport (n.straightened b)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ShiftedOn T S Ω c K) (hab : a = b) {s₀ s : ℝ}
    (hs₀ : s₀ ∈ Ω) (hs : s ∈ Ω) (t : ChordInterval) (x : Dart E → Plane) :
    mixedStageCompatibleCoreSpatialCompactTube G φ a m T ((stripParameter s,t),x) =
      mixedStageCompatibleCoreSpatialCompactTube G φ b n S
        ((stripParameter (s+c),t),h.align s₀ x) := by
  subst a
  exact h.compactTube φ hs₀ hs t x

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W)

local notation "Fibre" => Dart E → Plane
local notation "Q" z:max => ((stripParameter (z : Point).1,chordParameter (z : Point).2) : Square)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

private theorem componentTube_left_eq
    (w : Point) (x : Fibre) :
    leftTube W (w,x) = Mo.left.tube.tube (w,leftComponentCoordinate W x) := by
  rw [leftTube_component, ← Mo.left.tube.compactTube_pullback, Mo.left.compactTube_eq, Mo.left_frame]

private theorem componentTube_right_eq
    (w : Point) (x : Fibre) :
    rightTube W (w,x) = Mo.right.tube.tube (w,rightComponentCoordinate W x) := by
  rw [rightTube_component, ← Mo.right.tube.compactTube_pullback,
    Mo.right.compactTube_eq, Mo.right_frame]

/-- On the translated left component the parametrix and the physical
phase read exactly the same fixed component-coordinate map. -/
theorem align_cornerTwist_left (R : NeckRay W) (x : Fibre) :
    ((shiftedOn_left W Mo R.val R.property).align (-1)) (cornerTwist (T R) x) =
      leftComponentCoordinate W x := by
  let L := shiftedOn_left W Mo R.val R.property
  let w : Point := ((-1 : ℝ)+R.val,0)
  have hw : w ∈ Floer.closedStrip := by
    change (0 : ℝ) ∈ Icc 0 1
    simp
  have hgate : w.1-R.val ≤ (-1 : ℝ) := by dsimp [w]; linarith
  have hshift : w-(R.val,0) = ((-1,0) : Point) := by
    apply Prod.ext
    · change (-1 : ℝ)+R.val-R.val = -1
      ring
    · change (0 : ℝ)-0 = 0
      ring
  have hchord : chordParameter 0 = chordStart := projIcc_of_le_left zero_le_one le_rfl
  have he (y : Fibre) :
      Mo.left.tube.tube (w,(L.align (-1)) (cornerTwist (T R) y)) =
        Mo.left.tube.tube (w,leftComponentCoordinate W y) := by
    have h₀ := shifted_compactTube_axes_eq φ L (W.restored_framed R.val R.property).1
      (mem_Iic.mpr le_rfl) (mem_Iic.mpr le_rfl) chordStart (cornerTwist (T R) y)
    have h₁ := restoredTube_left W R w hw hgate y
    rw [hshift] at h₁
    rw [← (B R).coefficientSection.tube.compactTube_pullback,
      (B R).coefficientSection.compactTube_eq] at h₁
    rw [componentTube_left_eq W Mo] at h₁
    rw [← Mo.left.tube.compactTube_pullback,Mo.left.compactTube_eq]
    change mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G u) Mo.left.frame
        (((stripParameter ((-1 : ℝ)+R.val),chordParameter 0) : Square),
          (L.align (-1)) (cornerTwist (T R) y)) = _
    rw [hchord,← h₀]
    simpa only [Prod.fst,Prod.snd,hchord] using h₁
  exact eq_of_same_tube_of_isometric (fun y ↦ Mo.left.tube.tube (w,y))
    Mo.left.tube.radius_pos (Mo.left.tube.tube_injective w)
    ((L.align (-1)).toContinuousLinearMap.comp (cornerTwist (T R)).toContinuousLinearEquiv.toContinuousLinearMap)
    (leftComponentCoordinate W).toContinuousLinearEquiv.toContinuousLinearMap
    (fun z ↦ (L.norm_apply (mem_Iic.mpr le_rfl) _).trans ((cornerTwist (T R)).norm_map z))
    (leftComponentCoordinate W).norm_map he x

/-- The right alignment uses the actual output-to-middle transport of
the fixed left component; an independent right corner does not suffice. -/
theorem align_cornerTwist_right (R : NeckRay W) (x : Fibre) :
    ((shiftedOn_right W Mo R.val R.property).align 1) (cornerTwist (T R) x) =
      rightComponentCoordinate W x := by
  let L := shiftedOn_right W Mo R.val R.property
  let w : Point := ((1 : ℝ) + -R.val,0)
  have hw : w ∈ Floer.closedStrip := by
    change (0 : ℝ) ∈ Icc 0 1
    simp
  have hgate : 1 ≤ w.1+R.val := by dsimp [w]; linarith
  have hshift : w-(-R.val,0) = ((1,0) : Point) := by
    apply Prod.ext
    · change (1 : ℝ)+ -R.val - -R.val = 1
      ring
    · change (0 : ℝ)-0 = 0
      ring
  have hchord : chordParameter 0 = chordStart := projIcc_of_le_left zero_le_one le_rfl
  have he (y : Fibre) :
      Mo.right.tube.tube (w,(L.align 1) (cornerTwist (T R) y)) =
        Mo.right.tube.tube (w,rightComponentCoordinate W y) := by
    have h₀ := shifted_compactTube_axes_eq φ L (W.restored_framed R.val R.property).1
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr le_rfl) chordStart (cornerTwist (T R) y)
    have h₁ := restoredTube_right W R w hw hgate y
    rw [hshift] at h₁
    rw [← (B R).coefficientSection.tube.compactTube_pullback,
      (B R).coefficientSection.compactTube_eq] at h₁
    rw [componentTube_right_eq W Mo] at h₁
    rw [← Mo.right.tube.compactTube_pullback,Mo.right.compactTube_eq]
    change mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G v) Mo.right.frame
        (((stripParameter ((1 : ℝ)+ -R.val),chordParameter 0) : Square),
          (L.align 1) (cornerTwist (T R) y)) = _
    rw [hchord,← h₀]
    simpa only [Prod.fst,Prod.snd,hchord] using h₁
  exact eq_of_same_tube_of_isometric (fun y ↦ Mo.right.tube.tube (w,y))
    Mo.right.tube.radius_pos (Mo.right.tube.tube_injective w)
    ((L.align 1).toContinuousLinearMap.comp (cornerTwist (T R)).toContinuousLinearEquiv.toContinuousLinearMap)
    (rightComponentCoordinate W).toContinuousLinearEquiv.toContinuousLinearMap
    (fun z ↦ (L.norm_apply (mem_Ici.mpr le_rfl) _).trans ((cornerTwist (T R)).norm_map z))
    (rightComponentCoordinate W).norm_map he x

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.align_cornerTwist_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.align_cornerTwist_left

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.align_cornerTwist_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.align_cornerTwist_right
