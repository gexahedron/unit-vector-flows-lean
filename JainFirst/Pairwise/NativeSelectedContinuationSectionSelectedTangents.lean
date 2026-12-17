module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-! Identify the pushed branes with the literal original cylindrical tracks,
not just with branes having the same range. Together with the displaced
vertical chain rule this preserves the original boundary tangent conditions. -/

@[expose] public noncomputable section

open Function Manifold Set
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- On each fixed compactified source slice, the moving lower profile is a
smooth function of the planar coordinate. -/
theorem contDiff_movingProfile_at_boundary (c : ChordInterval) :
    ContDiff ℝ ∞ (movingProfile W forward c) := by
  have h₀ : ContDiff ℝ ∞ W.outgoingProfile :=
    contDiff_cylindricalTestProfile W.H (W.C + 1)
  have h₁ : ContDiff ℝ ∞ W.incomingProfile :=
    contDiff_cylindricalTestProfile W.H (-W.C - 2)
  change ContDiff ℝ ∞ (fun x ↦ W.outgoingProfile x +
    movingBoundaryClock forward c * (W.incomingProfile x - W.outgoingProfile x))
  exact h₀.add (contDiff_const.mul (h₁.sub h₀))

/-- The actual smooth embedded lower brane is the fibre image using the
same vertex carrier and its native charts. In particular its tangent is
that image at every displaced point, not just at the central solution. -/
theorem gaugeImage_outgoingLower_eq_movingLower
    (h₀ : ContDiff ℝ ∞ W.outgoingProfile) (c : ChordInterval) :
    (cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge P h₀)).continuationGaugeImage
        (planarGaugeDiffeomorph (D := RemainingDart edge) W
          (taperedGaugeClock forward (c, chordStart))) =
      lowerBrane G φ edge P (contDiff_movingProfile_at_boundary W forward c) := by
  let d := planarGaugeDiffeomorph (D := RemainingDart edge) W
    (taperedGaugeClock forward (c, chordStart))
  let B := lowerBrane G φ edge P h₀
  let h := contDiff_movingProfile_at_boundary W forward c
  change { B with embedding := d ∘ lowerEmbedding G φ edge P h₀ } =
    { B with embedding := lowerEmbedding G φ edge P h }
  have he : (fun p : ℝ × (V → TrineLevel) ↦ d (lowerEmbedding G φ edge P h₀ p)) =
      (fun p : ℝ × (V → TrineLevel) ↦ lowerEmbedding G φ edge P h p) := by
    funext p
    change planarGaugeMotion W (taperedGaugeClock forward (c, chordStart))
      (lowerEmbedding G φ edge P h₀ p) = lowerEmbedding G φ edge P h p
    simp only [lowerEmbedding_apply, planarGaugeMotion]
    have hclock : taperedGaugeClock forward (c, chordStart) = movingBoundaryClock forward c := by
      simp [taperedGaugeClock]
    rw [hclock, movingProfile_eq_shear]
  rw [show (d ∘ lowerEmbedding G φ edge P h₀ :
      (ℝ × (V → TrineLevel)) → CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) =
      lowerEmbedding G φ edge P h from he]

variable [Fact (R < 1 / 8)]

local instance continuationSelectedTangentsTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance continuationSelectedTangentsTraceManifold : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The taper is the identity on the complete fixed upper brane, including
its original native embedding. -/
theorem gaugeImage_upper_eq_upper (stage : Finset E) (c : ChordInterval) :
    (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR stage)).continuationGaugeImage
        (planarGaugeDiffeomorph (D := RemainingDart edge) W
          (taperedGaugeClock forward (c, chordFinish))) = upperBrane edge hR stage := by
  let d := planarGaugeDiffeomorph (D := RemainingDart edge) W
    (taperedGaugeClock forward (c, chordFinish))
  let B := upperBrane edge hR stage
  change { B with embedding := d ∘ upperEmbedding edge hR stage } = B
  have h : d ∘ upperEmbedding edge hR stage = B.embedding := by
    funext p
    exact planarGaugeMotion_upper W forward c (upperEmbedding edge hR stage p)
  rw [h]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
