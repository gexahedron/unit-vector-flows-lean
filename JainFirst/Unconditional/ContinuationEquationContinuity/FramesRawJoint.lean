module

public import JainFirst.Unconditional.ContinuationEquationContinuity.PreglueSmooth
public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-!
# Joint smoothness of the literal raw continuation preglues

The original preglue theorem supplies joint smoothness across both moving
seams. Composition with the actual inverse chord flow gives the straightened
family used by the compact rotation construction. Taking the genuine ambient
raw projections gives its full finite family of sphere coordinates. The
moving construction uses the same operation on the physical sphere factors.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt)
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip

section Straightening

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)

/-- Joint smoothness is preserved by the same original inverse chord
flow. The equality includes both physical boundary lines. -/
theorem contMDiffOn_straightC_joint (Y : ℝ → C(Square, M)) {N : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p : ℝ × Point ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀)) :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p : ℝ × Point ↦ stripMap (C.straightC (Y p.1)) p.2) (Ici N ×ˢ S₀) := by
  have h := C.back_smooth.comp_contMDiffOn
    ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn.prodMk hY)
  exact h.congr (fun p hp ↦ C.stripMap_straightC (Y p.1) hp.2)

end Straightening

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set (D → UnitSphere)} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The literal full raw straightening of a jointly smooth compact
family is jointly smooth in the neck and the original physical strip point. -/
theorem contDiffOn_rawStraightC_joint {γ : C(ChordInterval, D → UnitSphere)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (Y : ℝ → C(Square, D → UnitSphere)) {N : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × Point) (sphereProductModel D) ∞
      (fun p : ℝ × Point ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      fun d ↦ rawPt (stripMap (C.straightC (Y p.1)) p.2 d)) (Ici N ×ˢ S₀) := by
  have hAmbient := ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn
    (contMDiffOn_straightC_joint C Y hY)).contDiffOn
  apply contDiffOn_pi.2
  intro d
  exact ((rawProj d).contDiff.comp_contDiffOn hAmbient).congr
    (fun p _ ↦ (rawProj_sphereIncl (stripMap (C.straightC (Y p.1)) p.2) d).symm)

/-- Actual negative preglue raw coordinates, across both moving seams. -/
theorem contDiffOn_negativeRawStraight_joint
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    {N : ℝ} (B : NegativeBreakingPreglueAt C w u N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      fun d ↦ rawPt (stripMap (C.straightC (negativeBreakingPreglue C w u p.1)) p.2 d))
      (Ici N ×ˢ S₀) :=
  contDiffOn_rawStraightC_joint C _ (contMDiffOn_negativeBreakingPreglue_joint C w u B)

/-- Actual positive preglue raw coordinates, with their original sign. -/
theorem contDiffOn_positiveRawStraight_joint
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    {N : ℝ} (B : PositiveBreakingPreglueAt C w u N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      fun d ↦ rawPt (stripMap (C.straightC (positiveBreakingPreglue C w u p.1)) p.2 d))
      (Ici N ×ˢ S₀) :=
  contDiffOn_rawStraightC_joint C _ (contMDiffOn_positiveBreakingPreglue_joint C w u B)

end Compact

section Moving

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual sphere coordinates of a moving ambient family are
smooth finite-dimensional projections of the physical ambient map. -/
theorem contDiffOn_rawSphereCoords_joint (Y : ℝ → C(Square, Target)) {N : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × Point) IM ∞
      (fun p : ℝ × Point ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      fun d ↦ rawPt (stripMap (sphereCoordsC (Y p.1)) p.2 d)) (Ici N ×ˢ S₀) := by
  have hAmbient := ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn
    hY).contDiffOn
  apply contDiffOn_pi.2
  intro d
  exact ((sphereProj d).contDiff.comp_contDiffOn hAmbient).congr
    (fun p _ ↦ (sphereProj_incl (stripMap (Y p.1) p.2) d).symm)

/-- Negative moving raw preglue coordinates are jointly smooth. -/
theorem contDiffOn_negativeMovingRaw_joint
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    {N : ℝ} (B : NegativeBreakingPreglueAt C w u N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      fun d ↦ rawPt (stripMap (sphereCoordsC (negativeBreakingPreglue C w u p.1)) p.2 d))
      (Ici N ×ˢ S₀) :=
  contDiffOn_rawSphereCoords_joint _ (contMDiffOn_negativeBreakingPreglue_joint C w u B)

/-- Positive moving raw preglue coordinates are jointly smooth. -/
theorem contDiffOn_positiveMovingRaw_joint
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    {N : ℝ} (B : PositiveBreakingPreglueAt C w u N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      fun d ↦ rawPt (stripMap (sphereCoordsC (positiveBreakingPreglue C w u p.1)) p.2 d))
      (Ici N ×ˢ S₀) :=
  contDiffOn_rawSphereCoords_joint _ (contMDiffOn_positiveBreakingPreglue_joint C w u B)

/-- The same fixed physical planar pullback preserves joint smoothness in
neck length. Its clock depends on the physical strip point, so this statement
does not translate or otherwise change the original gauge. -/
theorem contMDiffOn_planarGaugePullbackCenter_joint {r : ℝ} {hr : 0 < r}
    (W : NativeCylindricalTestWindow hr) (forward : Bool)
    (Y : ℝ → C(Square, Target)) {N : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × Point) IM ∞
      (fun p : ℝ × Point ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀)) :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) IM ∞
      (fun p : ℝ × Point ↦ stripMap (planarGaugePullbackCenter W forward (Y p.1)) p.2)
      (Ici N ×ˢ S₀) := by
  have hτ : ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      taperedGaugeClock forward (stripParameter p.2.1, chordParameter p.2.2)) (Ici N ×ˢ S₀) :=
    (contDiffOn_taperedGaugeClock forward).comp contDiff_snd.contDiffOn (fun p hp ↦ hp.2)
  exact (contMDiff_planarGaugeMotion W).comp_contMDiffOn (hτ.neg.contMDiffOn.prodMk hY)

/-- The full ambient position of the moving tube's same pulled-back centre
is jointly smooth, including the planar component used by its true readout. -/
theorem contDiffOn_movingAmbientPullback_joint {r : ℝ} {hr : 0 < r}
    (W : NativeCylindricalTestWindow hr) (forward : Bool)
    (Y : ℝ → C(Square, Target)) {N : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × Point) IM ∞
      (fun p : ℝ × Point ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦ cobordismFixedBoundary_fullAmbientInclusion D
      (stripMap (planarGaugePullbackCenter W forward (Y p.1)) p.2)) (Ici N ×ˢ S₀) :=
  ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn
    (contMDiffOn_planarGaugePullbackCenter_joint W forward Y hY)).contDiffOn

end Moving

end JainFirst.Unconditional.ContinuationEquationContinuity
