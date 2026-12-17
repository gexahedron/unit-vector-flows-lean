module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadback
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Analysis.CompactFiberFirstJetComposition
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2TraceBound
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Nearby true strips are read back in the unchanged completed physical
tube using the previously derived common true end rates. This module
asserts map recovery and smooth physical coordinates, not smoothness of
the quotient or the converse regularity of all weak zeros. -/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology JainFirst.NativeInterface.V2
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 190000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)

local notation "feature" => (cobordismFixedBoundaryFeature i u.map F.matrix)
local notation "centre" => (fun q : Square ↦ i (u.map q))

local notation "Point" => (ℝ × ℝ)
local notation "planes[" h₀ "," h₁ "]" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "χ" => cobordismFixedBoundary_physicalFeatures i u.map F.matrix

local instance mixedStageCobordismRelativePhaseWeightedRecoveryExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Every sufficiently close actual strip of the same original pair and
ends lifts into the very same completed weighted tube region. It uses
the already stored actual source first jet and independent true end readouts,
not an assumed weighted difference or a chart coverage premise. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedMapRecovery
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {δ rate : ℝ} (hδ : δ < rate)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes[h₀,h₁])
    (x : Bool → M)
    (hEnds : ∀ (v : Strip A input output) (b : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate) :
    ∃ ε > (0 : ℝ), ∀ v : Strip A input output,
      (∀ q : Square, ‖i (v.map q) - centre q‖ < ε) →
      ∃ b : StripW1p δ planes[h₀,h₁] 4, b ∈ C.S.region ∧ C.S.map b = v.map ∧
        ContDiffOn ℝ ∞ (C.S.fullBoundedValue b : Point → E) closedStrip ∧
        ∀ z ∈ closedStrip, C.S.fullBoundedValue b z ∈ ball (0 : E) T.radius ∧
          T.tube ((stripParameter z.1,chordParameter z.2),C.S.fullBoundedValue b z) = stripMap v.map z := by
  let : ProperSpace W := FiniteDimensional.proper ℝ W
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c : Point →ᵇ ((ℝ × (W × (E →L[ℝ] W))) × (Point →L[ℝ] (ℝ × (W × (E →L[ℝ] W))))) :=
    C.background
  let zeroJet := BoundedContinuousFunction.const Point
    (0 : (ℝ × (W × (E →L[ℝ] W))) × (Point →L[ℝ] (ℝ × (W × (E →L[ℝ] W)))))
  let B := dist c zeroJet
  have hB : 0 ≤ B := dist_nonneg
  have hFeature (z : Point) (hz : z ∈ closedStrip) : ‖fderivWithin ℝ χ closedStrip z‖ ≤ B := by
    have h := congrArg Prod.snd (C.background_exact z hz)
    change (c z).2 = fderivWithin ℝ χ closedStrip z at h
    rw [← h]
    apply (norm_snd_le (c z)).trans
    have hDst := BoundedContinuousFunction.dist_coe_le_dist (f := c) (g := zeroJet) z
    change dist (c z) 0 ≤ B at hDst
    exact (dist_zero_right (c z)).symm.le.trans hDst
  obtain ⟨ρ,σ,U,Q,hρ,hσ,hσT,hU,hFeat,hQ,hQ₀,hRead,hTrace⟩ :=
    exists_mixedStageCobordismRelativePhaseTargetCoordinates_readTrace F T h₀ h₁
  let K := range feature
  have hK : IsCompact K := isCompact_range (cobordismFixedBoundaryFeature i u.map F.matrix).continuous
  let R₀ := C.S.radius / 2
  have hR₀ : 0 < R₀ := half_pos C.S.radius_pos
  let V := (U ×ˢ ball (0 : W) ρ) ∩ Q ⁻¹' ball (0 : E) R₀
  have hV : IsOpen V := hQ.continuousOn.isOpen_inter_preimage (hU.prod isOpen_ball) isOpen_ball
  have hKV : K ×ˢ ({0} : Set W) ⊆ V := by
    rintro ⟨a,y⟩ ⟨⟨q,rfl⟩,hy⟩
    change y = (0 : W) at hy
    subst y
    refine ⟨⟨hFeat (mem_range_self q),mem_ball_self hρ⟩,?_⟩
    change Q (feature q,0) ∈ ball (0 : E) R₀
    rw [hQ₀]
    exact mem_ball_self hR₀
  obtain ⟨U',W',_,hW',hKU',hW₀,hUW⟩ := generalized_tube_lemma hK isCompact_singleton hV hKV
  obtain ⟨ε₀,hε₀,hεW⟩ := Metric.mem_nhds_iff.mp (hW'.mem_nhds (hW₀ rfl))
  let ε := min ε₀ (ρ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hρ)
  have hερ : ε < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  refine ⟨ε,hε,?_⟩
  intro v hv
  let p (z : Point) := (stripParameter z.1,chordParameter z.2)
  let e (z : Point) := i (stripMap v.map z) - i (stripMap u.map z)
  let ξ (z : Point) := Q (χ z,e z)
  have he : ContDiffOn ℝ ∞ e closedStrip :=
    ((i.contMDiff.comp_contMDiffOn v.smooth).contDiffOn).sub
      ((i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn)
  have hClose (z : Point) : ‖e z‖ < ε := hv (p z)
  have hSmall (z : Point) (_hz : z ∈ closedStrip) : ‖e z‖ ≤ ρ / 2 :=
    (hClose z).le.trans (min_le_right _ _)
  have hξ : ContDiffOn ℝ ∞ ξ closedStrip := hQ.comp (hχ.prodMk he) (fun z hz ↦
    ⟨hFeat (mem_range_self (p z)),mem_ball_zero_iff.mpr ((hClose z).trans hερ)⟩)
  have hξsmall (z : Point) (_hz : z ∈ closedStrip) : ‖ξ z‖ ≤ R₀ := by
    have hh := hUW (show (χ z,e z) ∈ U' ×ˢ W' from
      ⟨hKU' (mem_range_self (p z)),hεW (mem_ball_zero_iff.mpr ((hClose z).trans_le (min_le_left _ _)))⟩)
    exact (mem_ball_zero_iff.mp (show Q (χ z,e z) ∈ ball (0 : E) R₀ from hh.2)).le
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes (s : ℝ) : ξ (s,0) ∈ planes[h₀,h₁] false s ∧ ξ (s,1) ∈ planes[h₀,h₁] true s := by
    constructor
    · change Q (feature (stripParameter s,chordParameter 0),
        i (v.map (stripParameter s,chordParameter 0)) - centre (stripParameter s,chordParameter 0)) ∈ _
      rw [hp₀]
      have hside : v.map (stripParameter s,chordStart) ∈ range j₀ := by
        rw [hRange₀]
        exact v.atLower (stripParameter s)
      exact hTrace false s _ hside ((hv _).trans hερ)
    · change Q (feature (stripParameter s,chordParameter 1),
        i (v.map (stripParameter s,chordParameter 1)) - centre (stripParameter s,chordParameter 1)) ∈ _
      rw [hp₁]
      have hside : v.map (stripParameter s,chordFinish) ∈ range j₁ := by
        rw [hRange₁]
        exact v.atUpper (stripParameter s)
      exact hTrace true s _ hside ((hv _).trans hερ)
  obtain ⟨D,hD,hBound⟩ := exists_fiberDifference_comp_firstJet_bound
    Q U hU hρ hQ K hK hFeat (r := ρ / 2) (A := B) (half_pos hρ).le
    (half_lt_self hρ) hB closedStrip JainFirst.Native.Slice.Block.uniqueDiffOn_closedStrip χ e
    (hχ.of_le (by simp)) (he.of_le (by simp))
    (fun z _ ↦ mem_range_self (p z)) hSmall hFeature
  have heq : EqOn (fun z ↦ Q (χ z,e z) - Q (χ z,0)) ξ closedStrip := by
    intro z _
    change Q (χ z,e z) - Q (χ z,0) = Q (χ z,e z)
    rw [show Q (χ z,0) = 0 from hQ₀ (p z),sub_zero]
  have hJet (z : Point) (hz : z ∈ closedStrip) :
      ‖(ξ z,fderivWithin ℝ ξ closedStrip z (1,0),fderivWithin ℝ ξ closedStrip z (0,1))‖ ≤
        D * (‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖) := by
    have h₀' := hBound z hz (1,0) (by simp)
    have h₁' := hBound z hz (0,1) (by simp)
    rw [show Q (χ z,0) = 0 from hQ₀ (p z),sub_zero,fderivWithin_congr' heq hz] at h₀' h₁'
    simp only [Prod.norm_def,max_le_iff]
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h₀',
      (le_add_of_nonneg_left (norm_nonneg _)).trans h₀',
      (le_add_of_nonneg_left (norm_nonneg _)).trans h₁'⟩
  obtain ⟨K₀,L,_,_,hTail⟩ := exists_mixedStageCobordismRelativePhase_ambientDifference_firstJet
    i u.map v.map x u.smooth v.smooth (hEnds u) (hEnds v)
  have hDecay (z : Point) (hz : z ∈ closedStrip) (hL : L ≤ |z.1|) :
      ‖(ξ z,fderivWithin ℝ ξ closedStrip z (1,0),fderivWithin ℝ ξ closedStrip z (0,1))‖ ≤
        (D * K₀) * Real.exp (-(rate * |z.1|)) := by
    exact (hJet z hz).trans <| (mul_le_mul_of_nonneg_left (hTail z hz hL) hD.le).trans_eq
      (by rw [neg_mul,mul_assoc])
  obtain ⟨b,hb,hraw,hvalue⟩ := C.S.exists_regional_state_of_exp_decay hδ hR₀.le
    (half_lt_self C.S.radius_pos) ξ hξ hplanes hξsmall hDecay
  have hbmap : C.S.map b = v.map := C.S.map_eq_of_smooth_representative b hb ξ hξ hraw v.map (by
    intro z hz
    rw [← C.S.compactTube_pullback,C.compactTube_eq]
    exact (hRead (p z) (v.map (p z)) ((hClose z).trans hερ)).2)
  refine ⟨b,hb,hbmap,hξ.congr (fun z hz ↦ hvalue z hz),?_⟩
  intro z hz
  rw [hvalue z hz]
  have hh := hRead (p z) (v.map (p z)) ((hClose z).trans hερ)
  exact ⟨ball_subset_ball hσT hh.1,hh.2⟩

end JainFirst.Pairwise
