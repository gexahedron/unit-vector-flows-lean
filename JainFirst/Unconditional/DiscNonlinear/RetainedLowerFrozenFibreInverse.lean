module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! A local inverse of the actual retained compact lower fibre. Even at the
boundary of the strip, the vertical variable ranges over an open ball.
No trace, inverse-coordinate reader or replacement tube is postulated. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
  {centre : C(ChordInterval × ChordInterval, M)} {δ : ℝ}
  (Q : RetainedNativeDiscSection A x lower upper centre δ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- This is a local diffeomorphism on the full physical fibre, not just
a one-sided inverse restricted to boundary-legal displacements. -/
theorem frozenLower_compact_localDiffeomorph (r : ℝ) {a : E} (ha : a ∈ ball 0 Q.tube.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E) I ∞
      (fun v : E ↦ Q.tube.compactTube ((stripParameter r,chordStart),v)) a := by
  let w : ℝ × ℝ := (r,0)
  have hw : w ∈ Floer.closedStrip := by simp [w,Floer.closedStrip]
  have he : (fun v : E ↦ Q.tube.compactTube ((stripParameter r,chordStart),v)) =
      (fun v : E ↦ Q.tube.tube (w,v)) := by
    funext v
    rw [← show chordParameter (0 : ℝ) = chordStart from projIcc_left zero_le_one]
    exact Q.tube.compactTube_pullback w v
  rw [he]
  have hs : ContMDiffOn 𝓘(ℝ,E) I ∞ (fun v : E ↦ Q.tube.tube (w,v)) (ball 0 Q.tube.radius) :=
    Q.tube.tube_smooth.comp (show ContDiff ℝ ∞ (fun v : E ↦ (w,v)) from
      contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun _ hv ↦ ⟨hw,hv⟩)
  apply isLocalDiffeomorphAt_of_mfderiv_eq hs isOpen_ball ha BoundarylessManifold.isInteriorPoint
    (by simp) (e := (Q.tube.tube_frame w a ha).symm)
  exact ContinuousLinearMap.ext (Q.tube.tube_frame_symm w a ha)

/-- For each original vertical basepoint, an actual differentiable inverse
has both local laws, and its derivative is exactly the original tube frame. -/
theorem frozenLower_compact_inverse_germs (r : ℝ) {a : E} (ha : a ∈ ball 0 Q.tube.radius) :
    let Y := fun v : E ↦ Q.tube.compactTube ((stripParameter r,chordStart),v)
    ∃ B : M → E, B (Y a) = a ∧ MDifferentiableAt I 𝓘(ℝ,E) B (Y a) ∧
      (∀ᶠ v in 𝓝 a, B (Y v) = v) ∧ (∀ᶠ y in 𝓝 (Y a), Y (B y) = y) ∧
      ∀ b : TangentSpace I (Y a), mfderiv I 𝓘(ℝ,E) B (Y a) b =
        Q.tube.tube_frame (r,0) a ha b := by
  let Y := fun v : E ↦ Q.tube.compactTube ((stripParameter r,chordStart),v)
  have h := Q.frozenLower_compact_localDiffeomorph r ha
  have hL : h.localInverse ∘ Y =ᶠ[𝓝 a] id := h.localInverse_eventuallyEq_left
  refine ⟨h.localInverse,hL.eq_of_nhds,h.mdifferentiableAt_localInverse (by simp),
    hL,h.localInverse_eventuallyEq_right,?_⟩
  let e := h.mfderivToContinuousLinearEquiv (by simp)
  have hf (v : E) : e v = (Q.tube.tube_frame (r,0) a ha).symm v := by
    change mfderiv 𝓘(ℝ,E) I Y a v = _
    have hy : Y = (fun v : E ↦ Q.tube.tube ((r,0),v)) := by
      funext v
      change Q.tube.compactTube ((stripParameter r,chordStart),v) = _
      rw [← show chordParameter (0 : ℝ) = chordStart from projIcc_left zero_le_one]
      exact Q.tube.compactTube_pullback (r,0) v
    rw [hy]
    exact (Q.tube.tube_frame_symm (r,0) a ha v).symm
  intro b
  change e.symm b = _
  apply e.injective
  rw [e.apply_symm_apply,hf,ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.frozenLower_compact_localDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.frozenLower_compact_localDiffeomorph

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.frozenLower_compact_inverse_germs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.frozenLower_compact_inverse_germs
