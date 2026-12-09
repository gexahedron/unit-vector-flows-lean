module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompare
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces
public import JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Floer.V2.Bubbling

/-!
# Uniqueness of the original designated disc face

The comparison uses the retained strip-level readings of the same original
configuration sequence.  Their physical compact cores determine the side
and a positive affine source change; the original marked disc quotient
then determines the face itself.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 Floer.UnaryStrip StripCompactness NativeDiscFacePreglue
  NativeInterface.V2 DiscFaceBuildings DiscNativeConvergence DiscCollarPreglueCloseness
  NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "HP" => boundaryHalfPlane

section NormalizedArea

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}
  {J : SmoothAlmostComplexStructure I M}
  {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}
  {a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The actual normalized representative, with its mark at one, has its
own full disc area in the half-plane chart used by native convergence. -/
theorem normalizedFibre_halfPlane_smooth_area (v : NormalizedRep a) :
    let read := fun z ↦ v.val.map.val (standardCayley z)
    ContMDiffOn 𝓘(ℝ,ℂ) I ∞ read HP ∧
    IntegrableOn (boundaryAreaDensity form read HP) HP ∧
    (∫ z in HP, boundaryAreaDensity form read HP z) = v.val.map.val.area form := by
  let d : AttachedDisc x upper :=
    { disc := v.val.map.val
      mark := oneBoundary
      at_node := normalizedRep_apply_one v }
  have hHP : NativeDiscFacePreglue.upperHalfPlane = boundaryHalfPlane := rfl
  simpa only [d, oneBoundary, one_mul, hHP] using
    actualMarkedDisc_halfPlane_smooth_area (form := form) d

end NormalizedArea

section Native

variable {E H M O W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
/-- The area and regularity of the exact designated face reading. -/
theorem faceDiscRead_smooth_area {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (faceDiscRead f) HP ∧
    IntegrableOn (boundaryAreaDensity form (faceDiscRead f) HP) HP ∧
    (∫ ζ in HP, boundaryAreaDensity form (faceDiscRead f) HP ζ) =
      (faceRepOut f).val.map.val.area form := by
  rcases f with ⟨v | v, h⟩
  · exact normalizedFibre_halfPlane_smooth_area (x := z) (upper := false) (normalizedOut v)
  · exact normalizedFibre_halfPlane_smooth_area (x := z) (upper := true) (normalizedOut v)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
/-- The standard native monotonicity identity gives positive area to the
original Maslov-two face; it is not an extra compactness assumption. -/
theorem nativeFace_area_pos_of_monotone
    (harea : ∀ (l : O) (d : Disc I (L l)), d.area form = Real.pi * (μ l d.relClass : ℝ))
    {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    0 < (faceRepOut f).val.map.val.area form := by
  rw [harea, normalizedRep_class (faceRepOut f), (faceFibre f).2.2.1.property]
  positivity

/-- Disc-disc uniqueness for the supplied retained readings themselves.
The sequence, full chord, representatives, nodes, and scales remain those
of the two input readings throughout the comparison. -/
theorem nativeFace_eq_of_retained_readings
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {a b : O} {z : D.Generators a b}
    (f g : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (w : ℕ → {v : Strip (D.pairData a b) z z // v.Nonstationary})
    (Rf : StripDiscReading I z (faceUpper f) (faceDiscRead f)
      ((faceRepOut f).val.map.val.area form) w)
    (Rg : StripDiscReading I z (faceUpper g) (faceDiscRead g)
      ((faceRepOut g).val.map.val.area form) w)
    (hpos : 0 < (faceRepOut f).val.map.val.area form) :
    f = g := by
  obtain ⟨hvf, hIf, haf⟩ := faceDiscRead_smooth_area f
  obtain ⟨hvg, hIg, hag⟩ := faceDiscRead_smooth_area g
  obtain ⟨hside, r, hr, d, hread⟩ := discReadings_positive_affine hω he he'
    Rf Rg hvf hvg hIf hIg haf hag hpos
  exact (face_eq_of_affine_read g f hside.symm ⟨r, hr, d⟩ hread).symm

/-- The original canonical face is unique for two native limits of the
same original unary configurations.  The native readings are the already
published named selections, rather than newly selected normalization data. -/
theorem nativeFace_eq_of_fullConverges
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
    {a b : O} (hab : a ≠ b) {z : D.Generators a b}
    (f g : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (hf : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f))
    (hg : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI g))
    (hpos : 0 < (faceRepOut f).val.map.val.area form) :
    f = g := by
  exact nativeFace_eq_of_retained_readings hω he he' f g
    (fun n ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u n))
    (nativeDiscReading hTP hI hab f u hf) (nativeDiscReading hTP hI hab g u hg) hpos

/-- The native monotonicity identity discharges the sole positive-area
input of designated disc-disc limit uniqueness. -/
theorem nativeFace_eq_of_fullConverges_of_monotone
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
    (harea : ∀ (l : O) (d : Disc I (L l)), d.area form = Real.pi * (μ l d.relClass : ℝ))
    {a b : O} (hab : a ≠ b) {z : D.Generators a b}
    (f g : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (hf : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f))
    (hg : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI g)) :
    f = g := by
  exact nativeFace_eq_of_fullConverges hω he he' hTP hI hab f g u hf hg
    (nativeFace_area_pos_of_monotone harea f)

end Native

end JainFirst.Unconditional.NativeLimitUniqueness
