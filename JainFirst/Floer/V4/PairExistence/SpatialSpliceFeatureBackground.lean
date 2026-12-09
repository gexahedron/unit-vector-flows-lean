module

public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCoefficientAssembly
public import JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Native.BlockF2TraceBound

/-! Actual translated first feature jets on the central compact band. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Floer.V4

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × ℝ)
local notation "S" => Floer.closedStrip
local notation "FeatureJet" => (Feature × (Point →L[ℝ] Feature))

/-- The middle chart reads the two unmodified translated features
and the actual pregluing cutoff. -/
@[expose] def spatialSpliceMiddleFeature (L : Point → X) (R : Point → Y) (ℓ : ℝ) (z : Point) :
    Feature :=
  (L (z+(ℓ,0)),R (z-(ℓ,0)),pregluingCutoff z.1)

private theorem translate_in_closedStrip (a : ℝ) : MapsTo (fun z : Point ↦ z+(a,0)) S S := by
  intro z hz
  change (z+(a,0)).2 ∈ Icc (0 : ℝ) 1
  rwa [Prod.snd_add,add_zero]

private theorem subtract_in_closedStrip (a : ℝ) : MapsTo (fun z : Point ↦ z-(a,0)) S S := by
  intro z hz
  change (z-(a,0)).2 ∈ Icc (0 : ℝ) 1
  rwa [Prod.snd_sub,sub_zero]

theorem contDiffOn_spatialSpliceMiddleFeature (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S) :
    ContDiffOn ℝ ∞ (spatialSpliceMiddleFeature L R ℓ) S := by
  exact (hL.comp (contDiff_id.add (contDiff_const : ContDiff ℝ ∞ (fun _ : Point ↦ ((ℓ,0) : Point)))).contDiffOn
    (translate_in_closedStrip ℓ)).prodMk
    ((hR.comp (contDiff_id.sub contDiff_const).contDiffOn (subtract_in_closedStrip ℓ)).prodMk
      ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn))

/-- All components of the first jet are exact, including both
transverse boundary lines. -/
theorem fderivWithin_spatialSpliceMiddleFeature (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S) {z : Point} (hz : z ∈ S) :
    fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z =
      (fderivWithin ℝ L S (z+(ℓ,0))).prod
        ((fderivWithin ℝ R S (z-(ℓ,0))).prod
          (deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  have h₀ := ((hL.differentiableOn (by simp)) _ (translate_in_closedStrip ℓ hz)).hasFDerivWithinAt
  have h₁ := ((hR.differentiableOn (by simp)) _ (subtract_in_closedStrip ℓ hz)).hasFDerivWithinAt
  have hLshift : HasFDerivAt (fun q : Point ↦ q+(ℓ,0)) (ContinuousLinearMap.id ℝ Point) z :=
    (hasFDerivAt_id z).add_const _
  have hRshift : HasFDerivAt (fun q : Point ↦ q-(ℓ,0)) (ContinuousLinearMap.id ℝ Point) z :=
    (hasFDerivAt_id z).sub_const _
  have hc := (contDiff_pregluingCutoff (n := 1)).differentiable (by norm_num) z.1
  have hs : HasFDerivAt (fun q : Point ↦ pregluingCutoff q.1)
      (deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hh := hc.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_fst : HasFDerivAt _ _ z)
    have hScale : (ContinuousLinearMap.toSpanSingleton ℝ (deriv pregluingCutoff z.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) = deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      change v.1 * deriv pregluingCutoff z.1 = deriv pregluingCutoff z.1 * v.1
      exact mul_comm _ _
    rw [hScale] at hh
    exact hh
  have hF := (h₀.comp z hLshift.hasFDerivWithinAt (translate_in_closedStrip ℓ)).prodMk
    ((h₁.comp z hRshift.hasFDerivWithinAt (subtract_in_closedStrip ℓ)).prodMk hs.hasFDerivWithinAt)
  apply (hF.fderivWithin (uniqueDiffOn_closedStrip z hz)).trans
  simp only [ContinuousLinearMap.comp_id]

/-- Compact clipping only extends the middle background outside the
active chart. On the active band every first jet is unchanged. -/
@[expose] def spatialSpliceMiddleClip (z : Point) : Point :=
  (spatialSpliceMiddlePosition z.1,chordParameter z.2)

theorem continuous_spatialSpliceMiddleClip : Continuous spatialSpliceMiddleClip :=
  (contDiff_spatialSpliceMiddlePosition.continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_snd))

theorem spatialSpliceMiddleClip_mem (z : Point) :
    spatialSpliceMiddleClip z ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨abs_le.mp (abs_spatialSpliceMiddlePosition_le_four z.1),(chordParameter z.2).property⟩

theorem spatialSpliceMiddleClip_eq {z : Point} (hz : z ∈ S) (hs : |z.1| ≤ 2) :
    spatialSpliceMiddleClip z = z :=
  Prod.ext (spatialSpliceMiddlePosition_eq_of_abs_le_two hs)
    (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

/-- The actual full first jet extends as a bounded continuous middle
feature on the whole strip. -/
def spatialSpliceMiddleBackground (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S) : Point →ᵇ FeatureJet := by
  let q := spatialSpliceMiddleFeature L R ℓ
  let J : Point → FeatureJet := fun z ↦ (q z,fderivWithin ℝ q S z)
  let K := Icc (-4 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKS : K ⊆ S := fun _ h ↦ h.2
  have hq := contDiffOn_spatialSpliceMiddleFeature L R ℓ hL hR
  have hJ : ContinuousOn J K :=
    (hq.continuousOn.prodMk (hq.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp))).mono hKS
  have hC : Continuous (J ∘ spatialSpliceMiddleClip) :=
    hJ.comp_continuous continuous_spatialSpliceMiddleClip spatialSpliceMiddleClip_mem
  have hBound := (hK.image_of_continuousOn hJ).isBounded.exists_norm_le
  exact BoundedContinuousFunction.ofNormedAddCommGroup (J ∘ spatialSpliceMiddleClip) hC
    (Classical.choose hBound)
    (fun z ↦ Classical.choose_spec hBound _ ⟨spatialSpliceMiddleClip z,spatialSpliceMiddleClip_mem z,rfl⟩)

theorem spatialSpliceMiddleBackground_read (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S) (z : Point) :
    spatialSpliceMiddleBackground L R ℓ hL hR z =
      (spatialSpliceMiddleFeature L R ℓ (spatialSpliceMiddleClip z),
        fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S (spatialSpliceMiddleClip z)) := by
  unfold spatialSpliceMiddleBackground
  rfl

theorem contDiffOn_spatialSpliceMiddleBackground (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S) :
    ContDiffOn ℝ ∞ (spatialSpliceMiddleBackground L R ℓ hL hR : Point → FeatureJet) openStrip := by
  let q := spatialSpliceMiddleFeature L R ℓ
  let clip (z : Point) := (spatialSpliceMiddlePosition z.1,z.2)
  have hc : ContDiff ℝ ∞ clip :=
    (contDiff_spatialSpliceMiddlePosition.comp contDiff_fst).prodMk contDiff_snd
  have hMaps : MapsTo clip openStrip S := fun _ h ↦ Ioo_subset_Icc_self h
  have h := contDiffOn_spatialSpliceMiddleFeature L R ℓ hL hR
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ q S) S := h.fderivWithin uniqueDiffOn_closedStrip (by simp)
  refine ((h.prodMk hd).comp hc.contDiffOn hMaps).congr fun z hz ↦ ?_
  have htime : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz))
  rw [spatialSpliceMiddleBackground_read]
  have hClip : spatialSpliceMiddleClip z = clip z := Prod.ext rfl htime
  rw [hClip]
  rfl

theorem spatialSpliceMiddleBackground_apply (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S) {z : Point} (hz : z ∈ S) (hs : |z.1| ≤ 2) :
    spatialSpliceMiddleBackground L R ℓ hL hR z =
      (spatialSpliceMiddleFeature L R ℓ z,fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z) := by
  rw [spatialSpliceMiddleBackground_read,spatialSpliceMiddleClip_eq hz hs]

end JainFirst.Floer.V4
