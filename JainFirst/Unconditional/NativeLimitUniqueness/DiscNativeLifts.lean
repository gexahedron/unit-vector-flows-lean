module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscNative
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscSourceTranslation
public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslations

/-!
# Disc-face uniqueness for different lifts of one native moduli sequence

The quotient convergence relation can choose a different native configuration
lift for each of its two limits.  Equality of their original moduli points
provides actual longitudinal source translations.  We transport the second
supplied reading, preserving its scales and disc, and compare both readings
on the first original strip sequence.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2
  DiscFaceBuildings DiscNativeConvergence NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M O W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The designated disc face is independent of the two supplied native
configuration lifts of the same original full-chord moduli sequence. -/
theorem nativeFace_eq_of_fullConverges_lifts
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
    {a b : O} (hab : a ≠ b) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) {z : D.Generators a b}
    (f g : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (u v : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (hpoint : ∀ n, moduliPoint D ![a, b] (unaryInputs D a b z) z (u n) =
      moduliPoint D ![a, b] (unaryInputs D a b z) z (v n))
    (hf : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f))
    (hg : FullConverges D J ![a, b] (unaryInputs D a b z) z v (faceBuildingAt hI g))
    (hpos : 0 < (faceRepOut f).val.map.val.area form) :
    f = g := by
  obtain ⟨t, hmap⟩ := exists_source_shifts_of_moduliPoint_eq
    (hI.markedStripData a b) d hLa hLb u v hpoint
  let w := fun n ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u n)
  let w' := fun n ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (v n)
  exact nativeFace_eq_of_retained_readings hω he he' f g w
    (nativeDiscReading hTP hI hab f u hf)
    (stripDiscReading_source_translation w w' t hmap
      (nativeDiscReading hTP hI hab g v hg)) hpos

/-- Native monotonicity supplies the positive Maslov-two area in the
disc-face comparison for two different configuration lifts. -/
theorem nativeFace_eq_of_fullConverges_lifts_of_monotone
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
    (harea : ∀ (l : O) (d : Disc I (L l)), d.area form = Real.pi * (μ l d.relClass : ℝ))
    {a b : O} (hab : a ≠ b) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) {z : D.Generators a b}
    (f g : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (u v : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (hpoint : ∀ n, moduliPoint D ![a, b] (unaryInputs D a b z) z (u n) =
      moduliPoint D ![a, b] (unaryInputs D a b z) z (v n))
    (hf : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f))
    (hg : FullConverges D J ![a, b] (unaryInputs D a b z) z v (faceBuildingAt hI g)) :
    f = g := by
  exact nativeFace_eq_of_fullConverges_lifts hω he he' hTP hI hab d hLa hLb
    f g u v hpoint hf hg (nativeFace_area_pos_of_monotone harea f)

end JainFirst.Unconditional.NativeLimitUniqueness
