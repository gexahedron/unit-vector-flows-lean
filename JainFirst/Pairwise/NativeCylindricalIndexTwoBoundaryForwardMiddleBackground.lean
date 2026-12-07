module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryMiddleCoefficientData
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the **actual** timed first-jet and the three original
coefficient slots. The middle background choice is pointwise forced by
the stored clipped evaluation, including both boundary values. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open TauCeti.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "Point" => (ℝ × ℝ)
local notation "Band" => (Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1))

section JointReadback
private theorem middleBackground_uniqueDiffOn_closedStrip : UniqueDiffOn ℝ closedStrip := by
  have he : closedStrip = Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) := Set.ext fun z ↦
    ⟨fun h ↦ ⟨mem_univ z.1,h⟩,fun h ↦ h.2⟩
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The joint first jet of the actual translated middle feature is
continuous up to both boundary lines. -/
private theorem cylindrical_continuousOn_middleJet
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
  have hdL := (hL.continuousOn_fderivWithin middleBackground_uniqueDiffOn_closedStrip (by simp)).comp hp.continuousOn hps
  have hdR := (hR.continuousOn_fderivWithin middleBackground_uniqueDiffOn_closedStrip (by simp)).comp hm.continuousOn hms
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

end JointReadback

section BoundedPairing
variable {A X Y Z : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- Pair the actual bounded background with a bounded fibre section. -/
private def cylindricalBoundedPair (f : A →ᵇ X) (g : A →ᵇ Y) : A →ᵇ (X × Y) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun a ↦ (f a, g a))
    (f.continuous.prodMk g.continuous) (max ‖f‖ ‖g‖)
    (fun a ↦ by simpa only [Prod.norm_def] using max_le_max (f.norm_coe_le_norm a) (g.norm_coe_le_norm a))

@[simp] private theorem cylindricalBoundedPair_apply (f : A →ᵇ X) (g : A →ᵇ Y) (a : A) :
    cylindricalBoundedPair f g a = (f a, g a) := rfl

private theorem continuous_cylindricalBoundedPair :
    Continuous (fun p : (A →ᵇ X) × (A →ᵇ Y) ↦ cylindricalBoundedPair p.1 p.2) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro a
  change max (dist (p.1 a) (q.1 a)) (dist (p.2 a) (q.2 a)) ≤ max (dist p.1 q.1) (dist p.2 q.2)
  exact max_le_max (BoundedContinuousFunction.dist_coe_le_dist a)
    (BoundedContinuousFunction.dist_coe_le_dist a)

end BoundedPairing

/-- The selected middle read is not a discontinuous existential choice:
each bounded function is completely specified by its read on one fixed
compact clipped band of the original closed strip. -/
theorem continuous_cylindrical_actualMiddleBackground
    {α X Y : Type} [TopologicalSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (len : α → ℝ) (hlen : Continuous len)
    (L : Point → X) (R : Point → Y)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip)
    (m : α → Point →ᵇ (ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ)))))
    (hRead : ∀ p z, m p z = GrowingJets.actualTimedJet L R (len p) (coefficientBandClip z)) :
    Continuous m := by
  let V := ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ)))
  let : CompactSpace Band := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous coefficientBandClip := by
    unfold coefficientBandClip
    exact (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  let clip : C(Point,Band) :=
    ⟨fun z ↦ ⟨coefficientBandClip z,coefficientBandClip_mem z⟩,hc.subtype_mk _⟩
  let read (p : α × Band) : V := GrowingJets.actualTimedJet L R (len p.1) p.2
  have hTo : Continuous (fun p : α × Band ↦ (len p.1,(p.2 : Point))) :=
    (hlen.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hJet := (cylindrical_continuousOn_middleJet L R hL hR).comp_continuous hTo
    (fun p ↦ ⟨mem_univ _,p.2.property.2⟩)
  have hTime : Continuous (fun p : α × Band ↦ (p.2 : Point).2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hRead' : Continuous read := hTime.prodMk hJet
  let readC (p : α) : C(Band,V) :=
    ⟨fun z ↦ read (p,z),hRead'.comp (continuous_const.prodMk continuous_id)⟩
  have hReadC : Continuous readC := ContinuousMap.continuous_of_continuous_uncurry readC hRead'
  have hBCF := ((BoundedContinuousFunction.continuous_compContinuous clip).comp
    (ContinuousMap.isometryEquivBoundedOfCompact Band V).continuous).comp hReadC
  apply hBCF.congr
  intro p
  apply BoundedContinuousFunction.ext
  intro z
  exact (hRead p z).symm

/-- The two fixed pregluing weights and the three actual bounded
coefficient fields give one continuous product-valued background. -/
theorem continuous_cylindrical_stitchedBackground
    {α X Y Z : Type} [TopologicalSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (l : α → Point →ᵇ X) (m : α → Point →ᵇ Z) (r : α → Point →ᵇ Y)
    (hl : Continuous l) (hm : Continuous m) (hr : Continuous r) :
    Continuous (fun p ↦ stitchedCoefficientBackground (l p) (m p) (r p)) := by
  let wt : Point →ᵇ (ℝ × ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ (leftCoefficientWeight z.1,rightCoefficientWeight z.1))
      ((contDiff_leftCoefficientWeight.continuous.comp continuous_fst).prodMk
        (contDiff_rightCoefficientWeight.continuous.comp continuous_fst)) 1
      (fun z ↦ by
        have hL : ‖leftCoefficientWeight z.1‖ ≤ 1 := by
          rw [leftCoefficientWeight,Real.norm_of_nonneg (pregluingCutoff_nonneg _)]
          exact pregluingCutoff_le_one _
        have hR : ‖rightCoefficientWeight z.1‖ ≤ 1 := by
          rw [rightCoefficientWeight,leftCoefficientWeight,Real.norm_of_nonneg (pregluingCutoff_nonneg _)]
          exact pregluingCutoff_le_one _
        exact max_le hL hR)
  have hMR := continuous_cylindricalBoundedPair.comp (hm.prodMk hr)
  have hLMR := continuous_cylindricalBoundedPair.comp (hl.prodMk hMR)
  have hAll := continuous_cylindricalBoundedPair.comp
    ((continuous_const (y := wt)).prodMk hLMR)
  apply hAll.congr
  intro p
  apply BoundedContinuousFunction.ext
  intro z
  rw [stitchedCoefficientBackground_apply]
  rfl

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_actualMiddleBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_actualMiddleBackground

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_stitchedBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_stitchedBackground
