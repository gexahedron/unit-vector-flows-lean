module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds
public import JainFirst.Native.StripAnalysis.StripRecoveryVelocityBounds
public import JainFirst.Native.StripAnalysis.StripJetParameter
public import JainFirst.Native.StripAnalysis.WeightedJetDerivative
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.Strip
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.V2.StripSpaces

/-! The derivative of the actual fixed-strip translation curve in the
original weighted coordinates. The finite coordinate inverse reads the
same actual centre frame, while genuine two-ended decay controls the
parameter derivative of every raw weighted slot. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 65000

local notation "Square" => ChordInterval × ChordInterval

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}


local notation "Point" => ℝ × ℝ
local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "feature" => (cobordismFixedBoundaryFeature i u.map F.matrix)
local notation "χ" => (cobordismFixedBoundary_physicalFeatures i u.map F.matrix)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance mixedStageCobordismRelativePhaseWeightedShiftDerivativeP4 :
    Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private theorem phaseWeightedShift_ambientLongitudinal_eq (z : Point) (hz : z ∈ openStrip) :
    let q := (stripParameter z.1,chordParameter z.2)
    stripLongitudinal (i ∘ stripMap u.map) z =
      F.matrix q ((F.frame q).symm (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) := by
  let q := (stripParameter z.1,chordParameter z.2)
  change fderivWithin ℝ (i ∘ stripMap u.map) closedStrip z ds =
    F.matrix q ((F.frame q).symm (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds))
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz),
    F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply]
  have h := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
    (((u.smooth z (Ioo_subset_Icc_self hz)).contMDiffAt (stripClosed_mem_nhds hz)).mdifferentiableAt (by simp)) ds
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- If a curve continuously reads the actual shifts through the same
original regional zero, its Banach derivative at zero is the already
represented genuine physical translation vector, with no supplied
differentiability or generic regularity. -/
theorem mixedStageCobordismRelativePhaseWeightedShift_hasDerivAt
    {δ rate : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hδ₀ : 0 ≤ δ) (hRate : δ < rate) (x : Bool → M)
    (hEnds : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x b) b rate)
    (f : ℝ → StripW1p δ planes 4) (hf₀ : f 0 = 0) (hF : ContinuousAt f 0)
    (hFamily : ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ C.S.region ∧ C.S.map (f a) = compactStripShift a u.map)
    (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1,chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds))) :
    HasDerivAt f orbit 0 := by
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace Features := FiniteDimensional.proper ℝ Features
  let : ProperSpace W := FiniteDimensional.proper ℝ W
  let c : Point → W := i ∘ stripMap u.map
  let ends (b : Bool) (_ : ℝ) : W := i (x b)
  have hc : ContDiffOn ℝ ∞ c closedStrip := (i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have he (b : Bool) : ContDiffOn ℝ ∞ (ends b) (Icc (0 : ℝ) 1) := contDiffOn_const
  have hEnd (b : Bool) (k : ℕ) : ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧
      ∀ z ∈ closedStrip, (if b then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (fun w : Point ↦ c w - ends b w.2) closedStrip z‖ ≤
          K * Real.exp (-(rate * |z.1|)) := by
    obtain ⟨K,R,hK,hR,hJ⟩ := mixedStageCobordismRelativePhase_readoutJets_cut i b (hEnds b) k
    refine ⟨K,R,hK,hR,?_⟩
    intro z hz hzr
    change ‖iteratedFDerivWithin ℝ k (fun w : Point ↦ i (stripMap u.map w) - i (x b))
      closedStrip z‖ ≤ K * Real.exp (-(rate * |z.1|))
    rw [← neg_mul]
    exact hJ z hz hzr
  have hr : 0 ≤ rate := hδ₀.trans hRate.le
  obtain ⟨A₀,hA₀,A₁,hA₁,hLong⟩ := exists_strip_longitudinal_bounds_of_chordJets c hc ends he hr hEnd
  let j : Point →ᵇ ((ℝ × (W × (E →L[ℝ] W))) × (Point →L[ℝ] (ℝ × (W × (E →L[ℝ] W))))) :=
    C.background
  let j₀ := BoundedContinuousFunction.const Point
    (0 : (ℝ × (W × (E →L[ℝ] W))) × (Point →L[ℝ] (ℝ × (W × (E →L[ℝ] W)))))
  let B := max (dist j j₀) A₀
  have hB : 0 ≤ B := (dist_nonneg : 0 ≤ dist j j₀).trans (le_max_left _ _)
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hFeatBound (z : Point) (hz : z ∈ closedStrip) : ‖fderivWithin ℝ χ closedStrip z‖ ≤ B := by
    have H := congrArg Prod.snd (C.background_exact z hz)
    change (j z).2 = fderivWithin ℝ χ closedStrip z at H
    rw [← H]
    have hDist := BoundedContinuousFunction.dist_coe_le_dist (f := j) (g := j₀) z
    change dist (j z) 0 ≤ dist j j₀ at hDist
    have hNorm : ‖j z‖ ≤ dist j j₀ := (dist_zero_right (j z)).symm.le.trans hDist
    exact ((norm_snd_le (j z)).trans hNorm).trans (le_max_left _ _)
  have hb (z : Point) (hz : z ∈ closedStrip) : ‖fderivWithin ℝ χ closedStrip z‖ ≤ B ∧
      ‖fderivWithin ℝ c closedStrip z‖ ≤ B ∧ ‖fderivWithin ℝ c closedStrip z‖ ≤ B :=
    ⟨hFeatBound z hz, (hLong z hz).1.trans (le_max_right _ _), (hLong z hz).1.trans (le_max_right _ _)⟩
  obtain ⟨ρ,σ,U,Q,hρ,hσ,_,hU,hFeat,hQ,_,hRecover,hQd⟩ :=
    exists_mixedStageCobordismRelativePhaseCoordinates F T
  have hVal0 : C.S.fullBoundedValue (f 0) = 0 := by rw [hf₀,map_zero]
  have hVal : ContinuousAt (fun a ↦ C.S.fullBoundedValue (f a)) 0 :=
    (C.S.fullBoundedValue.continuous.continuousAt.comp hF)
  have hSmall : ∀ᶠ a in 𝓝 (0 : ℝ), C.S.fullBoundedValue (f a) ∈ ball 0 σ :=
    hVal.eventually (by
      change ball 0 σ ∈ 𝓝 (C.S.fullBoundedValue (f 0))
      rw [hVal0]
      exact ball_mem_nhds 0 hσ)
  let admissible (a : ℝ) :=
    (f a ∈ C.S.region ∧ C.S.map (f a) = compactStripShift a u.map) ∧ C.S.fullBoundedValue (f a) ∈ ball 0 σ
  obtain ⟨R,hR,hProp⟩ := Metric.mem_nhds_iff.1
    (show {a : ℝ | admissible a} ∈ 𝓝 (0 : ℝ) from hFamily.and hSmall)
  let Φ (b : ℝ × Point) := Q (χ b.2,c (b.2 + (b.1,0)) - c b.2)
  let vel (a : ℝ) (z : Point) :=
    fderiv ℝ Q (χ z,c (z + (a,0)) - c z) (0, stripLongitudinal c (z + (a,0)))
  have hCoord (a : ℝ) (ha : a ∈ ball (0 : ℝ) R) (z : Point) (hz : z ∈ closedStrip) :
      ‖c (z + (a,0)) - c z‖ < ρ / 2 ∧ Φ (a,z) = C.S.fullBoundedValue (f a) z := by
    obtain ⟨⟨hReg,hMap⟩,hVal⟩ := hProp ha
    let q := (stripParameter z.1,chordParameter z.2)
    let w := C.S.fullBoundedValue (f a) z
    have hw : w ∈ ball (0 : E) σ := mem_ball_zero_iff.mpr
      (((C.S.fullBoundedValue (f a)).norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.mp hVal))
    have hTube : T.tube (q,w) = stripMap (compactStripShift a u.map) z := by
      change T.tube ((stripParameter z.1,chordParameter z.2),C.S.fullBoundedValue (f a) z) = _
      rw [← C.compactTube_eq, C.S.compactTube_pullback, C.S.fullBoundedValue_apply,
        show closedStripValuePoint z = ⟨z,hz⟩ from Subtype.ext (closedStripValuePoint_coe hz),
        ← C.S.stripMap_eq_tube hReg hz, hMap]
    obtain ⟨hNear,hRead⟩ := hRecover q w hw
    rw [hTube,stripMap_compactStripShift] at hNear hRead
    have heq : z + ((a,0) : Point) = (z.1+a,z.2) := Prod.ext rfl (by simp)
    change ‖c (z + (a,0)) - c z‖ < ρ / 2 ∧
      Q (χ z,c (z + (a,0)) - c z) = w
    rw [heq]
    exact ⟨hNear,hRead⟩
  let K := range feature ×ˢ closedBall (0 : W) (ρ / 2)
  have hK : IsCompact K := (isCompact_range (cobordismFixedBoundaryFeature i u.map F.matrix).continuous).prod
    (isCompact_closedBall _ _)
  have hKDom : K ⊆ U ×ˢ ball (0 : W) ρ := prod_mono hFeat (closedBall_subset_ball (half_lt_self hρ))
  have hRange (a : ℝ) (ha : a ∈ ball (0 : ℝ) R) (z : Point) (hz : z ∈ closedStrip) :
      (χ z,c (z + (a,0)) - c z) ∈ K :=
    ⟨mem_range_self (stripParameter z.1,chordParameter z.2),
      mem_closedBall_zero_iff.mpr (hCoord a ha z hz).1.le⟩
  obtain ⟨hΦ,C₁,hC₁,hVel⟩ := exists_stripRecovery_velocityJet_bound χ c c hχ hc hc hB hA₁ hr hb
    (fun z hz ↦ (hLong z hz).2) Q hK (hU.prod isOpen_ball) hKDom hQ hRange
  have hFJet : ∀ᶠ a in 𝓝 (0 : ℝ), ((f a).val : Point → E × E × E) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • stripJet 0 (fun y ↦ Φ (a,y)) z := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hR] with a ha
    have hs : ContDiffOn ℝ ∞ (fun z ↦ Φ (a,z)) closedStrip :=
      hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨ha,hz⟩)
    have hRead : EqOn (C.S.fullBoundedValue (f a) : Point → E) (fun z ↦ Φ (a,z)) closedStrip :=
      fun z hz ↦ (hCoord a ha z hz).2.symm
    have hRawA := C.S.fullBoundedValue_rawJet_of_contDiffOn hδ₀ (f a) (hs.congr hRead)
    filter_upwards [hRawA,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hJet hz
    have hClo : z ∈ closedStrip := Ioo_subset_Icc_self hz
    rw [hJet, ← stripJet_eq_smul_zero]
    simp only [stripJet,hRead hClo,fderivWithin_congr' hRead hClo]
  have hR₀ : (0 : ℝ) ∈ ball 0 R := mem_ball_self hR
  obtain ⟨w,hDeriv,hRawW⟩ :=
    exists_hasDerivAt_of_uniform_exp_stripJet_derivative (by norm_num) hRate hC₁ hR f
      (fun a ↦ stripJet 0 (fun z ↦ Φ (a,z))) (fun a ↦ stripJet 0 (vel a)) hFJet
      (fun z hz a ha ↦ hasDerivAt_stripJet_zero_parameter
        ((hΦ.contDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds ha) (stripClosed_mem_nhds hz))).of_le (by simp))
        hz (vel a) (hVel a ha).2.1)
      (continuousOn_stripJet_zero_of_contDiffOn_open (((hVel 0 hR₀).1.of_le (by simp)).mono
        (fun _ hz ↦ Ioo_subset_Icc_self hz)))
      (fun z hz a ha ↦ (hVel a ha).2.2 z (Ioo_subset_Icc_self hz))
  let ξ (z : Point) := (F.frame (stripParameter z.1,chordParameter z.2)).symm
    (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)
  have hPhys : EqOn (vel 0) ξ openStrip := by
    intro z hz
    let q := (stripParameter z.1,chordParameter z.2)
    have hShift : z + ((0,0) : Point) = z := by ext <;> simp
    have hQDiff : DifferentiableAt ℝ Q (feature q,(0 : W)) :=
      (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds
        ⟨hFeat (mem_range_self q),mem_ball_self hρ⟩)).differentiableAt (by simp)
    have hDer := (hasFDerivAt_fiberDerivative Q hQDiff).fderiv
    have hAmp : stripLongitudinal c z = F.matrix q (ξ z) := phaseWeightedShift_ambientLongitudinal_eq u F z hz
    change fderiv ℝ Q (χ z,c (z + (0,0)) - c z) (0,stripLongitudinal c (z + (0,0))) = ξ z
    rw [hShift,sub_self,hAmp]
    change fiberDerivative Q (feature q,(0 : W)) (F.matrix q (ξ z)) = ξ z
    rw [← hDer]
    exact hQd q (ξ z)
  have hJets : (w.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ := by
    have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
    filter_upwards [hRawW,ae_restrict_mem hopen.measurableSet] with z hW hz
    have hzNear : ∀ᶠ y in 𝓝 z, y ∈ openStrip := hopen.mem_nhds hz
    have heq : vel 0 =ᶠ[𝓝 z] ξ := hzNear.mono fun _ hy ↦ hPhys hy
    rw [hW, ← stripJet_eq_smul_zero]
    simp only [stripJet,heq.self_of_nhds,heq.fderivWithin_eq_of_nhds]
  have hw : w = orbit := Subtype.ext (Lp.ext (hJets.trans hRaw.symm))
  exact hw ▸ hDeriv

end JainFirst.Pairwise
