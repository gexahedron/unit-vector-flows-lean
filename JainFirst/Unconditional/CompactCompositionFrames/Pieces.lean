module

public import JainFirst.Unconditional.CompactCompositionError.RoundTrip

/-! The two given full chords determine the end estimates for a compact fixed strip. No separate limiting-level assumption is needed. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeSelectedContinuationSection

variable {E : Type} [Fintype E]
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Amb" => (Dart E → Vec3)
local notation "ωD" => sphereProductForm (Dart E)



open JainFirst.Pairwise
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "j" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

theorem compact_piece_bound {Pm Pp : StripData ωD} (K : CompactContinuationFamily Pm Pp)
    (b : HilbertParameters) {L₀ L₁ : Set Mₛ} (endM : NondegenerateEnd Pm L₀ L₁)
    (endP : NondegenerateEnd Pp L₀ L₁)
    (x : HamiltonianChord Pm L₀ L₁) (y : HamiltonianChord Pp L₀ L₁)
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) y.val x.val) :
    ∃ B, ∀ z ∈ JainFirst.Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ j (stripMap u.map w)) JainFirst.Floer.closedStrip z‖ ≤ B := by
  have := endM.low_boundaryless
  have := endM.high_boundaryless
  have := endM.low_manifold
  have := endM.high_manifold
  have := endP.low_boundaryless
  have := endP.high_boundaryless
  have := endP.low_manifold
  have := endP.high_manifold
  exact exists_firstJet_bound_of_nondegenerate hσ endM.low_support endM.high_support
    endP.low_support endP.high_support endM.nondegenerate endP.nondegenerate
    (sOut := 0) (sIn := 1) (K.family.exact_negative b) (K.family.exact_positive b)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u x rfl y rfl
    (⇑(cobordismFixedBoundary_sphereProductInclusion (Dart E)))
    contMDiff_cobordismFixedBoundary_sphereProductInclusion

end JainFirst.Unconditional.CompactCompositionFrames
