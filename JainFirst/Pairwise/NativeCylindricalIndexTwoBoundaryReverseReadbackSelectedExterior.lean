module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackMembership
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackExterior
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedPhysicalPatches
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# Reverse readback on the literal cylindrical splice

The finite feature ball is opened in its target, not merely proved
injective in its source. Reverse traces use an estimate on both actual
branches. Actual strip tails are only used to produce regional
Sobolev membership: the tail constants and thresholds may depend on
the given strip and on its translation. There is deliberately no assertion
of uniform convergence in the growing weighted norm and no phase choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Pointwise Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section SelectedExterior

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Sq,M)} {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  (h₀ : ∀ t, u₀ (t,chordStart) ∈ range j₀) (h₁ : ∀ t, u₀ (t,chordFinish) ∈ range j₁)
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁))
  (hu₀ : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
  (e : E ≃L[ℝ] E)

local notation "time" b => (if b then (1:ℝ) else 0)
set_option quotPrecheck false in
local notation "L" b => (if b then range j₁ else range j₀)
local notation "P" => (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁)
local notation "endFilter" out => ite (out = true) (atBot : Filter ℝ) atTop

include hu₀ in
/-- A genuine exterior reader of one of the ORIGINAL completed
component sections. The argument q is the translated native map;
the component is shifted by precisely the assigned ±length. Its
physical trace comes from the original compact tube iff, and its
decay comes from the unchanged, shared physical end of the actual maps. -/
theorem exists_selected_reverseExteriorPiece {rad : ℝ} (hrad : 0 < rad) :
    ∃ ε > (0:ℝ), ∀ (ℓ : ℝ) (q : C(Sq,M))
      (_hq : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap q) closedStrip)
      (Ω : Set Point) (_hΩ : IsOpen Ω),
      (∀ z ∈ closedStrip ∩ Ω,
        dist (stripMap q z) (stripMap u₀ (z+(ℓ,0))) < ε) →
      (∀ (d : Bool) s, stripMap q (s,time d) ∈ L d) →
      ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ (closedStrip ∩ Ω) ∧
        (∀ z ∈ closedStrip ∩ Ω, ‖ξ z‖ ≤ rad ∧
          C₀.S.tube (z+(ℓ,0),e (ξ z)) = stripMap q z) ∧
        (∀ d s, (s,time d) ∈ Ω → e (ξ (s,time d)) ∈ P d (s+ℓ)) ∧
        ∀ out (p : M) (rate : ℝ), 0 < rate →
          CobordismFixedBoundaryEndReadoutJets I (stripMap q) p out rate →
          CobordismFixedBoundaryEndReadoutJets I (stripMap u₀) p out rate →
          ∃ D > (0:ℝ), ∀ᶠ s in endFilter out, ∀ t,
            (s,t) ∈ closedStrip ∩ Ω →
            ‖reverseReadbackJet ξ (s,t)‖ ≤ D * Real.exp (-(rate * |s|)) := by
  let : ProperSpace W := FiniteDimensional.proper ℝ W
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨U,Q,ρ,ε₁,hU,hKU,hρ,hε₁,hQ,hQ₀,hRead⟩ :=
    exists_reverseExterior_sameTube_readout T₀ C₀.S C₀.compactTube_eq e hrad
  obtain ⟨σ,hσ,hTrace⟩ := exists_reverseExterior_sameTube_traceTolerance Fr₀ T₀ h₀ h₁
  obtain ⟨ε₂,hε₂,hTol⟩ := exists_reverseReadback_nativeTolerance
    (isCompact_range u₀.continuous) isOpen_univ (subset_univ _) i
    i.contMDiff.continuous.continuousOn hσ
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro ℓ q hq Ω hΩ hClose hSides
  let τ (z : Point) := z+(ℓ,0)
  let a := cobordismFixedBoundaryFeature i u₀ Fr₀.matrix
  let p (z : Point) := (stripParameter (τ z).1,chordParameter (τ z).2)
  let χ (z : Point) := a (p z)
  let d (z : Point) := i (stripMap q z) - i (stripMap u₀ (τ z))
  let ξ (z : Point) := Q (χ z,d z)
  have hτ : ContDiff ℝ ∞ τ := contDiff_id.add contDiff_const
  have hτmaps : MapsTo τ closedStrip closedStrip := by
    intro z hz
    change z.2 + 0 ∈ Icc (0:ℝ) 1
    change z.2 ∈ Icc (0:ℝ) 1 at hz
    simpa only [add_zero] using hz
  have hχ : ContDiffOn ℝ ∞ χ closedStrip :=
    (contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu₀).comp hτ.contDiffOn hτmaps
  have hd : ContDiffOn ℝ ∞ d closedStrip :=
    (i.contMDiff.comp_contMDiffOn hq).contDiffOn.sub
      (((i.contMDiff.comp_contMDiffOn hu₀).contDiffOn).comp hτ.contDiffOn hτmaps)
  have hv (z : Point) (hz : z ∈ closedStrip ∩ Ω) :=
    hRead (τ z) (stripMap q z) ((hClose z hz).trans_le (min_le_left _ _))
  obtain ⟨K,hK⟩ := Metric.isBounded_range_iff.mp C₀.background.isBounded_range
  let z₀ : Point := (0,0)
  let K' : ℝ := max K 0 + ‖(C₀.background z₀).2‖
  have hK' : 0 ≤ K' := add_nonneg (le_max_right _ _) (ContinuousLinearMap.opNorm_nonneg (C₀.background z₀).2)
  have hFeatureBound (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ χ closedStrip z‖ ≤ K' := by
    let χ₀ := cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix
    have hτEq : χ = fun w : Point ↦ χ₀ (w.1+ℓ,w.2) := by
      funext w
      have hτ' : τ w = (w.1+ℓ,w.2) := Prod.ext rfl (add_zero _)
      simp only [χ,p,a,χ₀,cobordismFixedBoundary_physicalFeatures,hτ']
    rw [hτEq,cylindricalReverse_fderivWithin_translate]
    have hExact := congrArg Prod.snd (C₀.background_exact (τ z) (hτmaps hz))
    change (C₀.background (τ z)).2 = fderivWithin ℝ χ₀ closedStrip (τ z) at hExact
    have hzτ : τ z = (z.1+ℓ,z.2) := Prod.ext rfl (add_zero _)
    rw [← hzτ]
    rw [← hExact]
    have hBG := hK (τ z) z₀
    rw [Prod.dist_eq] at hBG
    have hDs : dist (C₀.background (τ z)).2 (C₀.background z₀).2 ≤ K :=
      (le_max_right _ _).trans hBG
    have hDiff : ‖(C₀.background (τ z)).2 - (C₀.background z₀).2‖ ≤ K := by
      let F := Point →L[ℝ] CobordismFixedBoundaryFeatures E W
      let : SeminormedAddCommGroup F := ContinuousLinearMap.toSeminormedAddCommGroup
      let a : F := (C₀.background (τ z)).2
      let b : F := (C₀.background z₀).2
      have hN := dist_eq_norm a b
      exact hN ▸ hDs
    calc
      ‖(C₀.background (τ z)).2‖ =
          ‖((C₀.background (τ z)).2 - (C₀.background z₀).2) + (C₀.background z₀).2‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖(C₀.background (τ z)).2 - (C₀.background z₀).2‖ +
          ‖(C₀.background z₀).2‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ K' := add_le_add (hDiff.trans (le_max_left _ _)) le_rfl
  obtain ⟨hξ,B,hB,hFirst⟩ := exists_reverseExterior_readout_firstJetBound hU
    (isCompact_range a.continuous) hKU hρ hK' Q hQ χ d hχ hd
    (fun z _ ↦ mem_range_self (p z)) hFeatureBound (fun z _ ↦ hQ₀ (p z)) hΩ
    (fun z hz ↦ (hv z hz).1)
  refine ⟨ξ,hξ,?_,?_,?_⟩
  · intro z hz
    have h := hv z hz
    exact ⟨(mem_ball_zero_iff.mp h.2.1).le,h.2.2.2⟩
  · intro side s hs
    let z : Point := (s,(if side then (1 : ℝ) else 0))
    have hz : z ∈ closedStrip := by cases side <;> norm_num [z,closedStrip]
    have hw := hv z ⟨hz,hs⟩
    have hCut : p z = (stripParameter (s+ℓ), if side then chordFinish else chordStart) := by
      have h₀' : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
      have h₁' : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
      cases side
      · simp only [p,τ,z,Prod.fst_add,Prod.snd_add,add_zero,ite_eq_right Bool.false_ne_true,h₀']
      · simp only [p,τ,z,Prod.fst_add,Prod.snd_add,add_zero,↓reduceIte,h₁']
    have hExact : T₀.tube (p z,e (ξ z)) = stripMap q z := by
      rw [← C₀.compactTube_eq,C₀.S.compactTube_pullback]
      exact hw.2.2.2
    have hNear : ‖i (T₀.tube (p z,e (ξ z))) - i (u₀ (p z))‖ < σ := by
      rw [hExact]
      exact mem_ball_zero_iff.mp
        (hTol (u₀ (p z)) (mem_range_self _) (stripMap q z)
          ((hClose z ⟨hz,hs⟩).trans_le (min_le_right _ _))).2
    have hside : T₀.tube (p z,e (ξ z)) ∈ L side := by
      rw [hExact]
      exact hSides side s
    rw [hCut] at hside hNear
    exact hTrace side (s+ℓ) (e (ξ z)) hw.2.2.1 hside hNear
  · intro out anchor rate hRate hqEnd huEnd
    obtain ⟨D,hD,hDecay⟩ := exists_reverseExterior_ambientDifference_firstJetDecay i i.contMDiff
      (stripMap q) (stripMap u₀) hq hu₀ anchor out 0 ℓ hRate hqEnd huEnd
    refine ⟨B*D,mul_pos hB hD,?_⟩
    filter_upwards [hDecay] with s hDec t ht
    have h := hDec t ht.1
    simp only [add_zero] at h
    have hdEq : d = fun z : Point ↦
        i (stripMap q (z.1,z.2)) - i (stripMap u₀ (z.1+ℓ,z.2)) := by
      funext z
      have hzτ : τ z = (z.1+ℓ,z.2) := Prod.ext rfl (add_zero _)
      simp only [d,hzτ]
    change ‖(fun z : Point ↦ i (stripMap q (z.1,z.2)) -
        i (stripMap u₀ (z.1+ℓ,z.2))) (s,t)‖ +
      ‖fderivWithin ℝ (fun z : Point ↦ i (stripMap q (z.1,z.2)) -
        i (stripMap u₀ (z.1+ℓ,z.2))) closedStrip (s,t)‖ ≤ _ at h
    rw [← hdEq] at h
    exact (hFirst (s,t) ht).trans
      ((mul_le_mul_of_nonneg_left h hB.le).trans_eq (mul_assoc _ _ _).symm)

end SelectedExterior

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_reverseExteriorPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_reverseExteriorPiece
