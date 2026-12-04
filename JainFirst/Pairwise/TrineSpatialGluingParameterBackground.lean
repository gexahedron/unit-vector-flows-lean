module

public import JainFirst.Pairwise.TrineSpatialIndexTraceFeatureTails
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Native.BlockF2TraceBound

/-!
# Neck continuity of the actual finite gluing features

The compactified physical features give bounded continuous functions on
the infinite strip. Their longitudinal translates depend continuously on
the translation parameter in the supremum norm. The middle background
retains the complete first jet, including the transverse boundary values;
its dependence on neck length is continuous in the same norm.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- Read a compactified continuous field in the original infinite-strip
coordinates, with the canonical clipping in the transverse coordinate. -/
@[expose] def spatialGluingParameterCompactRead {E : Type} [MetricSpace E]
    (f : C(Square, E)) : Point →ᵇ E :=
  (BoundedContinuousFunction.mkOfCompact f).compContinuous
    ⟨fun z ↦ (stripParameter z.1, chordParameter z.2),
      (continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)⟩

@[simp] theorem spatialGluingParameterCompactRead_apply {E : Type} [MetricSpace E]
    (f : C(Square, E)) (z : Point) :
    spatialGluingParameterCompactRead f z = f (stripParameter z.1, chordParameter z.2) := rfl

/-- Compactification controls the supremum over the entire infinite strip. -/
theorem continuous_spatialGluingParameterCompactRead {E : Type} [MetricSpace E] :
    Continuous (spatialGluingParameterCompactRead (E := E)) := by
  exact (BoundedContinuousFunction.continuous_compContinuous _).comp
    (ContinuousMap.isometryEquivBoundedOfCompact Square E).continuous

/-- The literal translated compactified field, as a bounded function. -/
@[expose] def spatialGluingParameterTranslated {E : Type} [MetricSpace E]
    (f : C(Square, E)) (a : ℝ) : Point →ᵇ E :=
  spatialGluingParameterCompactRead (compactStripShift a f)

@[simp] theorem spatialGluingParameterTranslated_apply {E : Type} [MetricSpace E]
    (f : C(Square, E)) (a : ℝ) (z : Point) :
    spatialGluingParameterTranslated f a z = f (stripParameter (z.1 + a), chordParameter z.2) := by
  simp only [spatialGluingParameterTranslated, spatialGluingParameterCompactRead_apply,
    compactStripShift_finite]

/-- Neck length and the compactified field jointly determine the translated
background continuously in the supremum norm. -/
theorem continuous_spatialGluingParameterTranslated {E : Type} [MetricSpace E] :
    Continuous (fun p : ℝ × C(Square, E) ↦ spatialGluingParameterTranslated p.2 p.1) :=
  continuous_spatialGluingParameterCompactRead.comp continuous_compactStripShift

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The joint first jet of the actual translated middle feature is
continuous up to both boundary lines. -/
theorem continuousOn_spatialGluingParameterMiddleJet
    (L : Point → X) (R : Point → Y)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip) :
    ContinuousOn (fun p : ℝ × Point ↦
      (spatialSpliceMiddleFeature L R p.1 p.2,
        fderivWithin ℝ (spatialSpliceMiddleFeature L R p.1) closedStrip p.2))
      (univ ×ˢ closedStrip) := by
  let plus (p : ℝ × Point) : Point := p.2 + (p.1, 0)
  let minus (p : ℝ × Point) : Point := p.2 - (p.1, 0)
  have hp : Continuous plus := continuous_snd.add (continuous_fst.prodMk continuous_const)
  have hm : Continuous minus := continuous_snd.sub (continuous_fst.prodMk continuous_const)
  have hps : MapsTo plus (univ ×ˢ closedStrip) closedStrip := by
    intro p hp
    simpa [plus] using hp.2
  have hms : MapsTo minus (univ ×ˢ closedStrip) closedStrip := by
    intro p hp
    simpa [minus] using hp.2
  have hdL := (hL.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).comp hp.continuousOn hps
  have hdR := (hR.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).comp hm.continuousOn hms
  have hc : Continuous (fun p : ℝ × Point ↦ pregluingCutoff p.2.1) :=
    (contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).continuous.comp continuous_snd.fst
  have hdc : Continuous (fun p : ℝ × Point ↦ deriv pregluingCutoff p.2.1) :=
    ((contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).comp continuous_snd.fst
  have hval := (hL.continuousOn.comp hp.continuousOn hps).prodMk
    ((hR.continuousOn.comp hm.continuousOn hms).prodMk hc.continuousOn)
  have hjetR := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
    (hdR.prodMk (hdc.continuousOn.smul
      (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))))
  have hjet := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
    (hdL.prodMk hjetR)
  refine (hval.prodMk hjet).congr fun p hp ↦ ?_
  exact Prod.ext rfl (fderivWithin_spatialSpliceMiddleFeature L R p.1 hL hR hp.2)

/-- The actual clipped middle first-jet background varies continuously
with the neck length in the bounded-function norm. -/
theorem continuous_spatialGluingParameterMiddleBackground
    (L : Point → X) (R : Point → Y)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip) :
    Continuous (fun a : ℝ ↦ spatialSpliceMiddleBackground L R a hL hR) := by
  let K : Set Point := Icc (-4 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let jet (a : ℝ) (z : K) := (spatialSpliceMiddleFeature L R a z,
    fderivWithin ℝ (spatialSpliceMiddleFeature L R a) closedStrip z)
  have hj : Continuous (fun p : ℝ × K ↦ jet p.1 p.2) :=
    (continuousOn_spatialGluingParameterMiddleJet L R hL hR).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p ↦ ⟨mem_univ _, p.2.property.2⟩)
  let j (a : ℝ) : C(K, (X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ))) :=
    ⟨jet a, hj.comp (continuous_const.prodMk continuous_id)⟩
  have hj' : Continuous j := ContinuousMap.continuous_of_continuous_uncurry j hj
  let clip : C(Point, K) :=
    ⟨fun z ↦ ⟨spatialSpliceMiddleClip z, spatialSpliceMiddleClip_mem z⟩,
      continuous_spatialSpliceMiddleClip.subtype_mk _⟩
  have hb := ((BoundedContinuousFunction.continuous_compContinuous clip).comp
    (ContinuousMap.isometryEquivBoundedOfCompact K
      ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ)))).continuous).comp hj'
  apply hb.congr
  intro a
  apply BoundedContinuousFunction.ext
  intro z
  exact (spatialSpliceMiddleBackground_read L R a hL hR z).symm

end JainFirst.Floer.V4

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- The canonical bounded finite features of an actual trine strip after
longitudinal translation. -/
@[expose] def trineSpatialGluingParameterFeatures (f : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) (a : ℝ) :
    Point →ᵇ TrineSpatialFeatures :=
  spatialGluingParameterTranslated (trineSpatialFeatures f T) a

@[simp] theorem trineSpatialGluingParameterFeatures_apply (f : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) (a : ℝ) (z : Point) :
    trineSpatialGluingParameterFeatures f T a z =
      trineSpatialResidualFeatureMap f T (z + (a, 0)) := by
  change compactStripShift a (trineSpatialFeatures f T)
    (stripParameter z.1, chordParameter z.2) = _
  simpa only [trineSpatialResidualFeatureMap, Prod.fst_add, Prod.snd_add, add_zero]
    using compactStripShift_finite a (trineSpatialFeatures f T) z.1 (chordParameter z.2)

/-- Compactness of the actual original features provides neck continuity;
no parameter-regularity hypothesis is imposed. -/
theorem continuous_trineSpatialGluingParameterFeatures (f : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) :
    Continuous (trineSpatialGluingParameterFeatures f T) :=
  continuous_spatialGluingParameterTranslated.comp (continuous_id.prodMk continuous_const)

end JainFirst.Pairwise.TrineAmbient
