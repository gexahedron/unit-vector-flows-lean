module

public import JainFirst.Pairwise.NativeSelectedStageDiscBodyWitness
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain
public import JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
public import JainFirst.Pairwise.NativeGraphBreakRetracts
public import JainFirst.Floer.NativeStripBoundaryDiscMainComponent
public import JainFirst.Floer.NativeStripUpperDiscMainComponent
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Floer.NativeStripBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass

/-!
# Original integral class and coefficient conservation at a graph-stage disc

The actual first disc, full punctured compact-square body, and rectangular
neck give a labelled homotopy from the excision complement to the retained
principal. Thus the original unshifted source class is eventually the sum of
that principal class and this very disc's class. The principal is stationary,
so its full integral class vanishes. The existing native edge exponents and
Laurent coefficients follow by evaluation of this integral identity.

No class, body, node, or neck identity is assumed. The ordinary datum, original
full chords, first-disc subsequence, centres and scales are unchanged.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeInterface.V2 GraphCoefficients TrineAmbient
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

/-- The native integral label used by excision is exactly the label used
by the actual first disc's Maslov calibration. Both retain its orientation. -/
theorem firstDisc_labelled_class
    {V E : Type} [Fintype E]
    (G : Graph V E) {datum : StripData (sphereProductForm (Dart E))}
    (stage : Finset E) (upper : Bool)
    (d : HolomorphicDisc (sphereProductModel (Dart E))
      (if upper then edgeStage stage else G.vertexConstraint)
      (datum.complexStructure.freezeSmooth (if upper then 1 else 0))) :
    stageBoundaryDiscClass G stage upper d.val.relClass =
      PolygonClass.disc (X := TopCat.of (Ambient E))
        (stripLabels G.vertexConstraint (edgeStage stage)) upper
        (firstDiscClass G (datum := datum) stage upper d) := by
  cases upper <;> rfl

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
  {input output : mixedStageChord G (P.data stage) stage}
  {u : ℕ → Strip (P.data stage) input output}
  (C : CriticalBoundaryProfile G u)

local notation "I₃" => sphereProductModel (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Square" => ChordInterval × ChordInterval

/-- Exact integral splitting through the actual retained principal and
physical first disc, on the original unshifted source subsequence. -/
theorem physicalFirstDisc_source_class_split {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then edgeStage stage else G.vertexConstraint)
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∀ᶠ n in atTop, (u (C.subsequence (w.sub n))).polygonClass =
      C.principalStrip.polygonClass + stageBoundaryDiscClass G stage upper d.val.relClass := by
  let B₀ := capStageBrane G φ stage false
  let B₁ := capStageBrane G φ stage true
  obtain ⟨hV₀, hB₀, hK₀, hL₀⟩ := capStageBrane_geometry G φ stage false
  obtain ⟨hV₁, hB₁, hK₁, hL₁⟩ := capStageBrane_geometry G φ stage true
  let : B₀.model.Boundaryless := hB₀
  let : B₁.model.Boundaryless := hB₁
  let : CompactSpace B₀.carrier := hK₀
  let : CompactSpace B₁.carrier := hK₁
  let : IsManifold B₀.model ∞ B₀.carrier := hV₀.1
  let : IsManifold B₁.model ∞ B₁.carrier := hV₁.1
  have hC₀ : IsCompact G.vertexConstraint := by
    rw [show G.vertexConstraint = range B₀.embedding from hL₀]
    exact isCompact_range hV₀.2.1.isEmbedding.continuous
  have hC₁ : IsCompact (edgeStage stage) := by
    rw [show edgeStage stage = range B₁.embedding from hL₁]
    exact isCompact_range hV₁.2.1.isEmbedding.continuous
  obtain ⟨ret⟩ := exists_stageSquareNeighborhoodRetracts G φ stage
  have hNode := C.physicalFirstDisc_attachment (φ := φ) w d hd
  have hBody := physicalFirstBubble_compact_body G φ P C w
  have hNeck := C.physicalFirstDisc_neckControl (φ := φ) w d hd
  have hCentre := Complex.continuous_re.tendsto C.point |>.comp w.center_tendsto
  have hConv := w.disc_rescaling_convergence (sphereProductInclusion_isometry (Dart E)) d hd
  cases upper with
  | false =>
      have hIm : C.point.im = 0 := w.disc_point_im d hd
      have hClock : chordParameter C.point.im = (0 : ChordInterval) := by
        rw [hIm]
        exact projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)
      have h := eventually_actualStrip_lowerDisc_class_eq_main_add_disc
        (IN := B₀.model) (j := B₀.embedding) (P := P.data stage) ret hC₀ hC₁ hω
        hV₀.2.1 hL₀
        (fun n ↦ C.shiftedSource (w.sub n)) C.principalStrip d
        (fun n ↦ (w.center n).re) w.scale hCentre w.scale_pos w.scale_tendsto_zero
        hConv (by simpa only [hClock] using hNode) (by simpa only [hClock] using hBody)
        (by simpa only [PhysicalDiscNeckControl, trineCriticalDiscExterior,
          Bool.false_eq_true, ite_false, hClock] using hNeck)
      filter_upwards [h] with n hn
      have hRead : lowerNativeDiscLabelClass G.vertexConstraint (edgeStage stage) d.val.relClass =
          stageBoundaryDiscClass G stage false d.val.relClass := by
        unfold lowerNativeDiscLabelClass stageBoundaryDiscClass
        rfl
      rw [hRead] at hn
      exact (C.shiftedSource_polygonClass (w.sub n)).symm.trans hn
  | true =>
      have hIm : C.point.im = 1 := w.disc_point_im d hd
      have hClock : chordParameter C.point.im = (1 : ChordInterval) := by
        rw [hIm]
        exact projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)
      have h := eventually_actualStrip_upperDisc_class_eq_main_add_disc
        (IN := B₁.model) (j := B₁.embedding) (P := P.data stage) ret hC₀ hC₁ hω
        hV₁.2.1 hL₁
        (fun n ↦ C.shiftedSource (w.sub n)) C.principalStrip d
        (fun n ↦ (w.center n).re) w.scale hCentre w.scale_pos w.scale_tendsto_zero
        hConv (by simpa only [hClock] using hNode) (by simpa only [hClock] using hBody)
        (by simpa only [PhysicalDiscNeckControl, trineCriticalDiscExterior,
          ite_true, hClock] using hNeck)
      filter_upwards [h] with n hn
      have hRead : upperNativeDiscLabelClass G.vertexConstraint (edgeStage stage) d.val.relClass =
          stageBoundaryDiscClass G stage true d.val.relClass := by
        unfold upperNativeDiscLabelClass stageBoundaryDiscClass
        rfl
      rw [hRead] at hn
      exact (C.shiftedSource_polygonClass (w.sub n)).symm.trans hn

/-- The stationary principal contributes zero in the full native integral
labelled group, so the original source class equals the actual disc class. -/
theorem physicalFirstDisc_source_class {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then edgeStage stage else G.vertexConstraint)
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∀ᶠ n in atTop, (u (C.subsequence (w.sub n))).polygonClass =
      stageBoundaryDiscClass G stage upper d.val.relClass := by
  simpa only [C.principalStrip_polygonClass_zero, zero_add] using
    physicalFirstDisc_source_class_split G φ P C w d hd

/-- The unchanged original native exponent equals the exponent of the
actual boundary disc, with its original boundary label and orientation. -/
theorem physicalFirstDisc_source_exponent {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then edgeStage stage else G.vertexConstraint)
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∀ᶠ n in atTop, stageStripExponent G φ (u (C.subsequence (w.sub n))) =
      stageExponent G φ stage (stageBoundaryDiscClass G stage upper d.val.relClass) := by
  filter_upwards [physicalFirstDisc_source_class G φ P C w d hd] with n hn
  exact congrArg (stageExponent G φ stage) hn

/-- The original coefficient uses the existing graph character, without
a new disc-specific choice of exponent or coefficient system. -/
theorem physicalFirstDisc_source_nativeWeight {K : Type} [Field K] (f : E → Kˣ)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then edgeStage stage else G.vertexConstraint)
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∀ᶠ n in atTop, stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
      stripWeight f (stageExponent G φ stage (stageBoundaryDiscClass G stage upper d.val.relClass)) := by
  filter_upwards [physicalFirstDisc_source_exponent G φ P C w d hd] with n hn
  exact congrArg (stripWeight f) hn

/-- One coherent geometric and integral conservation theorem for the same
actual first-disc witness and the original ordinary stage. -/
theorem physicalFirstDisc_full_conservation {K : Type} [Field K] (f : E → Kˣ)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then edgeStage stage else G.vertexConstraint)
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    C.principalStrip.map (stripParameter C.point.re, chordParameter C.point.im) = d.val 1 ∧
    C.PhysicalDiscNeckControl w d ∧
    (∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter C.point.re, chordParameter C.point.im) →
        dist ((C.shiftedSource (w.sub n)).map z) (C.principalStrip.map z) < η) ∧
    ∀ᶠ n in atTop,
      (u (C.subsequence (w.sub n))).polygonClass =
        stageBoundaryDiscClass G stage upper d.val.relClass ∧
      stageStripExponent G φ (u (C.subsequence (w.sub n))) =
        stageExponent G φ stage (stageBoundaryDiscClass G stage upper d.val.relClass) ∧
      stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
        stripWeight f (stageExponent G φ stage (stageBoundaryDiscClass G stage upper d.val.relClass)) := by
  refine ⟨C.physicalFirstDisc_attachment (φ := φ) w d hd,
    C.physicalFirstDisc_neckControl (φ := φ) w d hd,
    physicalFirstBubble_compact_body G φ P C w, ?_⟩
  exact (physicalFirstDisc_source_class G φ P C w d hd).and
    ((physicalFirstDisc_source_exponent G φ P C w d hd).and
      (physicalFirstDisc_source_nativeWeight G φ P C f w d hd))

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
