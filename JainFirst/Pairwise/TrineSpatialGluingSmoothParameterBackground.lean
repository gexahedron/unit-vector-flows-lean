module

public import JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact
public import JainFirst.Pairwise.TrineSpatialGluingParameterOffset
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
import all JainFirst.Native.BlockF2TraceBound

/-! Smooth actual first-jet backgrounds on the fixed unit neck. -/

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
local notation "K" => spatialGluingParameterOffsetWindow

instance spatialGluingSmoothParameterWindowCompact : CompactSpace K :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

/-- A fixed continuous retraction onto the original unit-neck window. -/
@[expose] def spatialGluingSmoothParameterWindowClip : C(Point,K) :=
  ⟨fun z ↦ ⟨((projIcc (-1 : ℝ) 1 (by norm_num) z.1 : ℝ),(chordParameter z.2 : ℝ)),
    ⟨(projIcc (-1 : ℝ) 1 (by norm_num) z.1).property,(chordParameter z.2).property⟩⟩,
    ((continuous_subtype_val.comp ((continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1))).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_snd))).subtype_mk _⟩

theorem spatialGluingSmoothParameterWindowClip_eq {z : Point} (hz : z ∈ K) :
    (spatialGluingSmoothParameterWindowClip z : Point) = z := by
  apply Prod.ext
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hz.1)
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz.2)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fixed compact-window extension as a bounded linear map. -/
@[expose] def spatialGluingSmoothParameterWindowExtend : C(K,F) →L[ℝ] (Point →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (BoundedContinuousFunction.mkOfCompact f).compContinuous
        spatialGluingSmoothParameterWindowClip
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
      intro z
      exact f.norm_coe_le_norm (spatialGluingSmoothParameterWindowClip z))

@[simp] theorem spatialGluingSmoothParameterWindowExtend_apply (f : C(K,F)) (z : Point) :
    spatialGluingSmoothParameterWindowExtend f z = f (spatialGluingSmoothParameterWindowClip z) := rfl

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual translated middle first jet is jointly smooth, including
both boundary lines of the strip. -/
theorem contDiffOn_spatialGluingSmoothParameterMiddleJet
    (L : Point → X) (R : Point → Y)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      (spatialSpliceMiddleFeature L R p.1 p.2,
        fderivWithin ℝ (spatialSpliceMiddleFeature L R p.1) closedStrip p.2))
      (univ ×ˢ closedStrip) := by
  let plus (p : ℝ × Point) : Point := p.2 + (p.1,0)
  let minus (p : ℝ × Point) : Point := p.2 - (p.1,0)
  have hp : ContDiff ℝ ∞ plus := contDiff_snd.add (contDiff_fst.prodMk contDiff_const)
  have hm : ContDiff ℝ ∞ minus := contDiff_snd.sub (contDiff_fst.prodMk contDiff_const)
  have hps : MapsTo plus (univ ×ˢ closedStrip) closedStrip := by
    intro p hp
    simpa [plus] using hp.2
  have hms : MapsTo minus (univ ×ˢ closedStrip) closedStrip := by
    intro p hp
    simpa [minus] using hp.2
  have hdL := (hL.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)).comp hp.contDiffOn hps
  have hdR := (hR.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)).comp hm.contDiffOn hms
  have hc : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ pregluingCutoff p.2.1) :=
    contDiff_pregluingCutoff.comp (contDiff_fst.comp contDiff_snd)
  have hdc : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ deriv pregluingCutoff p.2.1) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_pregluingCutoff (n := (⊤ : ℕ∞)))).2).comp
      (contDiff_fst.comp contDiff_snd)
  have hval := (hL.comp hp.contDiffOn hps).prodMk
    ((hR.comp hm.contDiffOn hms).prodMk hc.contDiffOn)
  have hjetR := (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.comp_contDiffOn
    (hdR.prodMk (hdc.contDiffOn.smul
      (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))))
  have hjet := (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.comp_contDiffOn (hdL.prodMk hjetR)
  refine (hval.prodMk hjet).congr fun p hp ↦ ?_
  exact Prod.ext rfl (fderivWithin_spatialSpliceMiddleFeature L R p.1 hL hR hp.2)

/-- The stored middle background is jointly smooth on the physical
closed strip; its transverse extension is irrelevant to this statement. -/
theorem contDiffOn_spatialGluingSmoothParameterMiddleBackground
    (L : Point → X) (R : Point → Y)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦ spatialSpliceMiddleBackground L R p.1 hL hR p.2)
      (univ ×ˢ closedStrip) := by
  let clip (p : ℝ × Point) : ℝ × Point := (p.1,spatialSpliceMiddlePosition p.2.1,p.2.2)
  have hc : ContDiff ℝ ∞ clip := contDiff_fst.prodMk
    ((contDiff_spatialSpliceMiddlePosition.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hm : MapsTo clip (univ ×ˢ closedStrip) (univ ×ˢ closedStrip) :=
    fun p hp ↦ ⟨mem_univ _,hp.2⟩
  refine ((contDiffOn_spatialGluingSmoothParameterMiddleJet L R hL hR).comp hc.contDiffOn hm).congr ?_
  intro p hp
  rw [spatialSpliceMiddleBackground_read]
  have htime : (chordParameter p.2.2 : ℝ) = p.2.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hp.2)
  simp only [spatialSpliceMiddleClip,htime]
  rfl

end JainFirst.Floer.V4

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "Whole" => TrineGluingWholeFeatures
local notation "K" => spatialGluingParameterOffsetWindow

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D middle output) (v : Strip D input middle)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  (left right : Point →ᵇ Jets)

/-- Joint smoothness of the original whole background on the physical
strip follows from the native smooth component maps and exact jet slots. -/
theorem contDiffOn_trineSpatialGluingSmoothParameterWholeBackground
    (hLeft : ∀ z ∈ Floer.closedStrip, left z = trineSpatialResidualJetAt u.map T z)
    (hRight : ∀ z ∈ Floer.closedStrip, right z = trineSpatialResidualJetAt v.map S z) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦
      trineSpatialGluingWholeBackground u v T S left right p.1 p.2) (univ ×ˢ Floer.closedStrip) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2 + (p.1,0)) :=
    contDiff_snd.add (contDiff_fst.prodMk contDiff_const)
  have hm : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2 - (p.1,0)) :=
    contDiff_snd.sub (contDiff_fst.prodMk contDiff_const)
  have hps : MapsTo (fun p : ℝ × Point ↦ p.2 + (p.1,0)) (univ ×ˢ Floer.closedStrip) Floer.closedStrip := by
    intro p hp
    simpa using hp.2
  have hms : MapsTo (fun p : ℝ × Point ↦ p.2 - (p.1,0)) (univ ×ˢ Floer.closedStrip) Floer.closedStrip := by
    intro p hp
    simpa using hp.2
  have hL := (contDiffOn_trineSpatialJetBackground u T left hLeft).comp hp.contDiffOn hps
  have hR := (contDiffOn_trineSpatialJetBackground v S right hRight).comp hm.contDiffOn hms
  have hM := contDiffOn_spatialGluingSmoothParameterMiddleBackground
    (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S)
    (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
    (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)
  have hwL := ((contDiff_spatialSpliceExteriorWeight false).comp
    (contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2.1))).contDiffOn
      (s := (univ : Set ℝ) ×ˢ Floer.closedStrip)
  have hwR := ((contDiff_spatialSpliceExteriorWeight true).comp
    (contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2.1))).contDiffOn
      (s := (univ : Set ℝ) ×ˢ Floer.closedStrip)
  exact (hL.prodMk (hR.prodMk (hM.prodMk (hwL.prodMk hwR)))).congr
    (fun p _ ↦ trineSpatialGluingWholeBackground_apply u v T S left right p.1 p.2)

/-- Restrict the original background to the same fixed unit neck. -/
@[expose] def trineSpatialGluingSmoothParameterCompactBackground (ℓ : ℝ) : C(K,Whole) :=
  ⟨fun z ↦ trineSpatialGluingWholeBackground u v T S left right ℓ z,
    (trineSpatialGluingWholeBackground u v T S left right ℓ).continuous.comp continuous_subtype_val⟩

/-- Actual compact-window backgrounds are smooth in neck length in the
uniform norm, without tail derivative assumptions. -/
theorem contDiff_trineSpatialGluingSmoothParameterCompactBackground
    (hLeft : ∀ z ∈ Floer.closedStrip, left z = trineSpatialResidualJetAt u.map T z)
    (hRight : ∀ z ∈ Floer.closedStrip, right z = trineSpatialResidualJetAt v.map S z) :
    ContDiff ℝ ∞ (trineSpatialGluingSmoothParameterCompactBackground u v T S left right) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_spatialGluingSmoothParameterCompact (S := Floer.closedStrip)
    isOpen_univ uniqueDiffOn_closedStrip (fun (z : Point) (hz : z ∈ K) ↦ hz.2)
    (fun p : ℝ × Point ↦ trineSpatialGluingWholeBackground u v T S left right p.1 p.2)
    (contDiffOn_trineSpatialGluingSmoothParameterWholeBackground u v T S left right hLeft hRight)
    (trineSpatialGluingSmoothParameterCompactBackground u v T S left right)
    (fun _ _ _ ↦ rfl)

end JainFirst.Pairwise.TrineAmbient
