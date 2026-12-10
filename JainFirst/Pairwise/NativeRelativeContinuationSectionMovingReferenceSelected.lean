module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEndJets

/-!
# The reference chart on the retained original cylindrical member

The fixed branes are the actual original lower and upper embeddings.  The
same retained endpoint certificates supply the required full end jets at
the original common weight.  No further boundary embedding, chart readout,
or end-jet assumption is supplied by the caller.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingReferenceSelectedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingReferenceSelectedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

/-- The moving image is the literal original lower embedding with its
original carrier and charts, including at displaced points. -/
theorem retainedReferenceLowerGauge_eq_actualLower
    (forward : Bool) (T : ℝ) (c : ChordInterval) :
    (cobordismFixedBoundary_embeddingBrane
      (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart))).continuationGaugeImage
        ((relativeContinuationTubeGauge WB forward 0 T).action (c, chordStart)) =
      lowerBrane G φ edge P₀ (profile_smooth WB forward T c) := by
  let d := (relativeContinuationTubeGauge (D := RemainingDart edge) WB forward 0 T).action (c, chordStart)
  let h₀ := profile_smooth WB forward 0 chordStart
  let h := profile_smooth WB forward T c
  let B := lowerBrane G φ edge P₀ h₀
  change { B with embedding := d ∘ lowerEmbedding G φ edge P₀ h₀ } =
    { B with embedding := lowerEmbedding G φ edge P₀ h }
  have he : (fun x : ℝ × (V → TrineLevel) ↦ d (lowerEmbedding G φ edge P₀ h₀ x)) =
      (fun x : ℝ × (V → TrineLevel) ↦ lowerEmbedding G φ edge P₀ h x) := by
    funext x
    change planarGaugeMotion WB (sectionGaugeClock forward 0 T (c, chordStart))
      (lowerEmbedding G φ edge P₀ h₀ x) = lowerEmbedding G φ edge P₀ h x
    simp only [lowerEmbedding_apply, planarGaugeMotion]
    have hclock : sectionGaugeClock forward 0 T (c, chordStart) =
        compactClock forward T c - compactClock forward 0 c := by
      simp [sectionGaugeClock]
    have hprofile : profile WB forward 0 chordStart = profile WB forward 0 c := by
      simp only [profile, compactClock_zero]
    rw [hclock, hprofile, ← profile_eq_shear WB forward 0 c x.1,
      cylindricalTestComplexShear_add, sub_add_cancel, profile_eq_shear]
  rw [show (d ∘ lowerEmbedding G φ edge P₀ h₀ :
      (ℝ × (V → TrineLevel)) → CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) =
      lowerEmbedding G φ edge P₀ h from he]

/-- The full original upper embedding is unchanged by the same relative
motion; the equality retains its original carrier and smooth atlas. -/
theorem retainedReferenceUpperGauge_eq_actualUpper
    (forward : Bool) (T : ℝ) (c : ChordInterval) :
    (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)).continuationGaugeImage
        ((relativeContinuationTubeGauge WB forward 0 T).action (c, chordFinish)) =
      upperBrane edge hR s := by
  let d := (relativeContinuationTubeGauge (D := RemainingDart edge) WB forward 0 T).action (c, chordFinish)
  let B := upperBrane edge hR s
  change { B with embedding := d ∘ upperEmbedding edge hR s } = B
  have he : d ∘ upperEmbedding edge hR s = B.embedding := by
    funext x
    exact sectionGaugeMotion_upper WB forward 0 T c (upperEmbedding edge hR s x)
  rw [he]

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- The literal reference chart type, specialized to the original buffered
member, its actual original embeddings, and the same full native strip. -/
abbrev RetainedMovingReferenceReadout
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
    {forward : Bool}
    (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
    (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
    (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
    {input output : HamiltonianChord (retainedData hQ W p s b)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge
        (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
      (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
        (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (δ : ℝ) :=
  MovingReferenceReadout (D := RemainingDart edge)
    (NativeCylindricalAdmissible.bufferedWindow W) forward
    (lowerEmbedding G φ edge
      (originalHeightData (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false))
      (profile_smooth (NativeCylindricalAdmissible.bufferedWindow W) forward 0 chordStart))
    (upperEmbedding edge hR s)
    (compactSupport edge (originalMovedLower G
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a))
    p₀.1 u δ

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exact displaced lower traces in the original moving slice, on the
original fixed state completion and at every later finite neck. -/
theorem RetainedMovingReferenceReadout.actualLowerTangent {δ : ℝ}
    (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
    (T : ℝ) (v : StripW1p δ C.planes 4) (hv : v ∈ C.tube.core) (r : ℝ)
    (ξ : ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) :
    (relativeMovingTube WB forward C.tube p₀.1 T).frame v (r, 0) ξ ∈ C.planes false r ↔
      (lowerSlice G φ edge hRef Up hUp WB a forward T (stripParameter r)).TangentAt
        (stripMap ((relativeMovingTube WB forward C.tube p₀.1 T).map v) (r, 0)) ξ := by
  simpa only [retainedReferenceLowerGauge_eq_actualLower, lowerSlice] using
    C.relativeTube_lower_tangent WB forward T v hv r ξ

/-- Exact displaced upper traces in the original fixed upper brane. -/
theorem RetainedMovingReferenceReadout.actualUpperTangent {δ : ℝ}
    (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
    (T : ℝ) (v : StripW1p δ C.planes 4) (hv : v ∈ C.tube.core) (r : ℝ)
    (ξ : ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) :
    (relativeMovingTube WB forward C.tube p₀.1 T).frame v (r, 1) ξ ∈ C.planes true r ↔
      (upperBrane edge hR s).TangentAt
        (stripMap ((relativeMovingTube WB forward C.tube p₀.1 T).map v) (r, 1)) ξ := by
  simpa only [retainedReferenceUpperGauge_eq_actualUpper] using
    C.relativeTube_upper_tangent WB forward T v hv r ξ

/-- Construct the retained member's complete reference readout directly
from its original endpoint spectral-rate certificates. -/
theorem exists_retainedMovingReferenceReadout {δ : ℝ} (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    Nonempty (RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ) := by
  have hlo (c : ChordInterval) :
      range (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)) =
        cobordismFixedBoundaryLower (profile WB forward 0 c) K₀ := by
    rw [lowerEmbedding_range]
    have hprofile : profile WB forward 0 chordStart = profile WB forward 0 c := by
      simp only [profile, compactClock_zero]
    rw [hprofile, originalMovedLower]
  have hEnd := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus p₀.1 p₀.2 u
  exact exists_movingReferenceReadout WB forward
    (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart))
    (upperEmbedding edge hR s) K₀ hlo p₀.1 u hδ hEnd

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
