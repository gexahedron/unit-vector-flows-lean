module

public import JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceWholeBackground
import all JainFirst.Pairwise.TrineSpatialSectionBackground
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
import all JainFirst.Native.BlockF2TraceBound

/-! Smoothness on both actual strip edges of the retained splice background. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredGluing

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "Point" => ℝ × ℝ
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

theorem middleBackground_smooth
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L Floer.closedStrip) (hR : ContDiffOn ℝ ∞ R Floer.closedStrip) :
    ContDiffOn ℝ ∞ (spatialSpliceMiddleBackground L R ℓ hL hR) Floer.closedStrip := by
  let q := spatialSpliceMiddleFeature L R ℓ
  let clip (z : Point) := (spatialSpliceMiddlePosition z.1,z.2)
  have hc : ContDiff ℝ ∞ clip :=
    (contDiff_spatialSpliceMiddlePosition.comp contDiff_fst).prodMk contDiff_snd
  have hMaps : MapsTo clip Floer.closedStrip Floer.closedStrip := fun _ hz ↦ hz
  have hq := contDiffOn_spatialSpliceMiddleFeature L R ℓ hL hR
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ q Floer.closedStrip) Floer.closedStrip :=
    hq.fderivWithin uniqueDiffOn_closedStrip (by simp)
  refine ((hq.prodMk hd).comp hc.contDiffOn hMaps).congr fun z hz ↦ ?_
  rw [spatialSpliceMiddleBackground_read]
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have he : spatialSpliceMiddleClip z = clip z := Prod.ext rfl ht
  rw [he]
  rfl

/-- The same whole background used by the R50 original section is smooth
at both edges.  This is an extension of its exported open-strip theorem,
not an assumption on the unknown state. -/
theorem wholeBackground_smooth
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    (L : Point →ᵇ X) (R : Point →ᵇ Y) (m : Point →ᵇ Z) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L Floer.closedStrip) (hR : ContDiffOn ℝ ∞ R Floer.closedStrip)
    (hm : ContDiffOn ℝ ∞ m Floer.closedStrip) :
    ContDiffOn ℝ ∞ (spatialSpliceWholeBackground L R m ℓ) Floer.closedStrip := by
  have hLs : ContDiffOn ℝ ∞ (fun z : Point ↦ L (z+(ℓ,0))) Floer.closedStrip := by
    apply hL.comp (contDiff_id.add contDiff_const).contDiffOn
    intro z hz
    change (z + (ℓ, 0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hRs : ContDiffOn ℝ ∞ (fun z : Point ↦ R (z-(ℓ,0))) Floer.closedStrip := by
    apply hR.comp (contDiff_id.sub contDiff_const).contDiffOn
    intro z hz
    change (z - (ℓ, 0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_sub, sub_zero] using hz
  exact (hLs.prodMk (hRs.prodMk (hm.prodMk
    (((contDiff_spatialSpliceExteriorWeight false).comp contDiff_fst).contDiffOn.prodMk
      ((contDiff_spatialSpliceExteriorWeight true).comp contDiff_fst).contDiffOn)))).congr
        (fun z _ ↦ spatialSpliceWholeBackground_apply L R m ℓ z)

theorem retainedBackground_smooth
    {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D middle output) (v : Strip D input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map)) {δ : ℝ}
    (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ) (ℓ : ℝ) :
    ContDiffOn ℝ ∞
      (trineSpatialGluingWholeBackground u v T S L.background R.background ℓ :
        Point → TrineGluingWholeFeatures) Floer.closedStrip := by
  unfold trineSpatialGluingWholeBackground
  apply wholeBackground_smooth
  · exact contDiffOn_trineSpatialJetBackground u T L.background L.background_jet
  · exact contDiffOn_trineSpatialJetBackground v S R.background R.background_jet
  · exact middleBackground_smooth _ _ ℓ
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)

end JainFirst.Pairwise.NativeRestoredGluing
