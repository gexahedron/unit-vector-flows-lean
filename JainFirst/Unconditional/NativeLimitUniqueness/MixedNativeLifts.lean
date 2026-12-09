module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscNativeLifts
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscSourceTranslation
public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslations
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscStrip
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.FibreReadback
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.OneLevelReadback
public import JainFirst.Unconditional.NativeStripConvergence.FaceReading
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Floer.V2.Bubbling

/-! Mixed designated native limits are excluded by positive interior
strip mass and exhaustion by the original shrinking boundary disc core.
Different lifts are identified by their actual pointwise source translations;
no new analytic premise or new target representative is introduced. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology
namespace JainFirst.Unconditional.NativeLimitUniqueness
open Floer Floer.V4 Floer.UnaryStrip StripCompactness NativeInterface.V2
  Extraction DiscFaceBuildings DiscNativeConvergence NativeStripConvergence
  NativeInteriorLimitIdentity
set_option autoImplicit false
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
  {a b : O} {input output : D.Generators a b}

/-- An interior building and a designated disc face cannot both be limits
of two lifts of the same original native moduli sequence. -/
theorem not_interior_and_disc_fullConverges_lifts
    (hMass : CompactMassReadback (D.pairData a b) (L a) (L b))
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
    (hU : UnaryComponentStable D J) (hab : a ≠ b)
    (q : D.Moduli ![a,b] (unaryInputs D a b input) output)
    (f : Floer.V2.StationaryBubbleAt D J μ a b input output)
    (u u' : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
    (hpoint : ∀ n, moduliPoint D ![a,b] (unaryInputs D a b input) output (u n) =
      moduliPoint D ![a,b] (unaryInputs D a b input) output (u' n))
    (hq : FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (interiorBuilding D J hU Nat.one_pos q))
    (hf : FullConverges D J ![a,b] (unaryInputs D a b input) output u'
      (faceBuildingAt hI f)) : False := by
  have hend : input = output := (bubbleData f).property
  subst input
  rw [interiorBuilding_eq_singleLevel] at hq
  obtain ⟨c, hread, _henergy, _hclass⟩ :=
    oneLevelFullConverges_native_body_energy_class hTP hU (hI.markedStripData a b)
      u (orbitRep D q) (Or.inl hab) hq
  let v := unaryConfigurationStrip D a b output output (hI.markedStripData a b)
    (orbitRep D q)
  obtain ⟨t, ht⟩ := exists_source_shifts_of_moduliPoint_eq
    (hI.markedStripData a b) canonicalDomain (hI.closed a) (hI.closed b) u u' hpoint
  let R := nativeDiscReading hTP hI hab f u' hf
  let R' := stripDiscReading_source_translation
    (fun n ↦ unaryConfigurationStrip D a b output output (hI.markedStripData a b) (u n))
    (fun n ↦ unaryConfigurationStrip D a b output output (hI.markedStripData a b) (u' n)) t ht R
  obtain ⟨hd, hInt, harea⟩ := faceDiscRead_smooth_area f
  exact not_strip_reading_and_discReading hMass hω he he' v.val c v.property hread
    R' hd hInt harea

/-- A positive two-strip face and a designated disc face cannot both be
limits. The actual outer nonstationary strip supplies the positive mass. -/
theorem not_positive_and_disc_fullConverges_lifts
    (hMass : CompactMassReadback (D.pairData a b) (L a) (L b))
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
    (hU : UnaryComponentStable D J) (hab : a ≠ b)
    (f : Floer.V2.PositiveBroken D ![a,b] (unaryInputs D a b input) output)
    (g : Floer.V2.StationaryBubbleAt D J μ a b input output)
    (u u' : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
    (hpoint : ∀ n, moduliPoint D ![a,b] (unaryInputs D a b input) output (u n) =
      moduliPoint D ![a,b] (unaryInputs D a b input) output (u' n))
    (hf : FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (positiveFaceBuilding D J ![a,b] (unaryInputs D a b input) output hU f))
    (hg : FullConverges D J ![a,b] (unaryInputs D a b input) output u'
      (faceBuildingAt hI g)) : False := by
  have hend : input = output := (bubbleData g).property
  subst input
  obtain ⟨mid, p, q, rfl⟩ := exists_unaryFace f
  have hbroken := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep
    (hI.markedStripData a b) hTP hU mid p q u (Or.inl hab) hf
  obtain ⟨c, σ, _hσ, hread, _henergy⟩ := hbroken
  let v := unaryConfigurationStrip D a b mid output (hI.markedStripData a b)
    (orbitRep D (rigidPoint D _ _ _ q))
  obtain ⟨t, ht⟩ := exists_source_shifts_of_moduliPoint_eq
    (hI.markedStripData a b) canonicalDomain (hI.closed a) (hI.closed b) u u' hpoint
  let R := nativeDiscReading hTP hI hab g u' hg
  let R' := stripDiscReading_source_translation
    (fun n ↦ unaryConfigurationStrip D a b output output (hI.markedStripData a b) (u n))
    (fun n ↦ unaryConfigurationStrip D a b output output (hI.markedStripData a b) (u' n)) t ht R
  obtain ⟨hd, hInt, harea⟩ := faceDiscRead_smooth_area g
  exact not_strip_reading_and_discReading hMass hω he he' v.val
    (fun n ↦ c n - σ n) v.property (fun K hK hKS ↦ (hread K hK hKS).1)
    R' hd hInt harea

end JainFirst.Unconditional.NativeLimitUniqueness
