module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSourceGauge
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardOriginalProjectors
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTracePlane

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Literal inputs to the continuous source gauge: the true selected
weighted sections, same original finite feature ball, actual curved
edge chambers, original profile/jet decay and computed moving frame. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open CoefficientAssembly
open TauCeti.Floer (pregluingCutoff)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "sideTime" b => (if b then (1 : ℝ) else 0)
set_option quotPrecheck false in
local notation "side" b:max => (if b = true then chordFinish else chordStart)
local notation "mid" => stripTransportMidpoint

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u v : C(Square,M)}
  {FL : CobordismFixedBoundaryAmbientFrame i u} {FR : CobordismFixedBoundaryAmbientFrame i v}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {TL : CobordismFixedBoundaryCompactTube i j₀ j₁ u FL.matrix}
  {TR : CobordismFixedBoundaryCompactTube i j₀ j₁ v FR.matrix}
  (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)
  (k₀ : ∀ s, v (s,chordStart) ∈ range j₀) (k₁ : ∀ s, v (s,chordFinish) ∈ range j₁)

local notation "PL" => (cobordismFixedBoundaryTracePlanes j₀ j₁ u FL.frame h₀ h₁)
local notation "PR" => (cobordismFixedBoundaryTracePlanes j₀ j₁ v FR.frame k₀ k₁)
local notation "featureL" => (cobordismFixedBoundaryFeature i u FL.matrix)
local notation "featureR" => (cobordismFixedBoundaryFeature i v FR.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u FL.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v FR.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)

/-- All input projection regularity is discharged on the same pair of
retained original weighted physical sections. The two exterior tails
provide their actual trace projectors; literal same-chart fibre
identities at both edges identify the compact middle and the two
overlaps. This proves an actual continuously varying source gauge,
not yet continuity of the nonlinear corrected strip. -/
theorem exists_retained_cylindrical_continuousPhysicalSourceGauge
    (C₀ : CobordismFixedBoundarySpatialSectionData A TL δ PL)
    (C₁ : CobordismFixedBoundarySpatialSectionData A TR δ PR)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall featureL featureR F₀ F₁ U₀ U₁ eL eR TL.radius TR.radius rChart)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v) closedStrip)
    {rL rR : ℝ} (hrL : 0 < rL) (hrR : 0 < rR)
    (huFace : ∀ (d : Bool) (t : ChordInterval), u (side d,t) = u (side d,mid))
    (hvFace : ∀ (d : Bool) (t : ChordInterval), v (side d,t) = v (side d,mid))
    (huTails : ∀ d, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side d,mid)) (!d) rL)
    (hvTails : ∀ d, CobordismFixedBoundaryEndReadoutJets I (stripMap v) (v (side d,mid)) (!d) rR)
    (huMatrix : ∀ d, CobordismFixedBoundaryMatrixProfile FL.matrix d (fun s ↦ Real.exp (-rL*|s|)))
    (hvMatrix : ∀ d, CobordismFixedBoundaryMatrixProfile FR.matrix d (fun s ↦ Real.exp (-rR*|s|)))
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : E) TL.radius → F₀ ((featureL) q,x) = ψ (TL.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : E) TR.radius → F₁ ((featureR) q,x) = ψ (TR.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : E) TL.radius → ((featureL) q,x) ∈ U₀ → TL.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : E) TR.radius → ((featureR) q,x) ∈ U₁ → TR.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target)
    (hFlat : ∀ d, ψ.toOpenPartialHomeomorph.IsImage (if d then range j₁ else range j₀) (B d)) :
    ∃ L : ℝ, Nonempty (∀ ℓ₀ : Ioi L,
      ContinuousWeightedSourceGaugeFamily
        (fun ℓ : Ioi L ↦ DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ.val) ℓ₀) := by
  obtain ⟨pL,pLlo,pLhi,hDiffL,hTailL,hPL⟩ :=
    exists_cylindrical_forward_originalProjectorLimits i j₀ j₁ u FL h₀ h₁ hu hrL huFace huTails huMatrix
  obtain ⟨pR,pRlo,pRhi,hDiffR,hTailR,hPR⟩ :=
    exists_cylindrical_forward_originalProjectorLimits i j₀ j₁ v FR k₀ k₁ hv hrR hvFace hvTails hvMatrix
  let S := C₀.S
  let T := C₁.S
  have htube₀ (w : Point) (v : E) :
      S.tube (w,v) = TL.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← S.compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (v : E) :
      T.tube (w,v) = TR.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← T.compactTube_pullback,C₁.compactTube_eq]
  have hReadL (w : Point) (v : E) (hw : v ∈ ball (0 : E) TL.radius) :
      F₀ (left w,v) = S.coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀]
    exact hRead₀ _ _ hw
  have hReadR (w : Point) (v : E) (hw : v ∈ ball (0 : E) TR.radius) :
      F₁ (right w,v) = T.coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁]
    exact hRead₁ _ _ hw
  have hSourceL (w : Point) (v : E) (hw : v ∈ ball (0 : E) TL.radius)
      (hm : (left w,v) ∈ U₀) : S.tube (w,v) ∈ ψ.source := by rw [htube₀]; exact hSource₀ _ _ hw hm
  have hSourceR (w : Point) (v : E) (hw : v ∈ ball (0 : E) TR.radius)
      (hm : (right w,v) ∈ U₁) : T.tube (w,v) ∈ ψ.source := by rw [htube₁]; exact hSource₁ _ _ hw hm
  have hLc := contDiffOn_cobordismFixedBoundary_physicalFeatures i u FL hu
  have hRc := contDiffOn_cobordismFixedBoundary_physicalFeatures i v FR hv
  obtain ⟨trim,_,hGeometry⟩ := CoefficientAssembly.exists_retained_neckTube_geometry ψ S T featureL featureR N
    hU₀ hU₁ hF₀ hF₁ hLc hRc TL.radius_pos TR.radius_pos hReadL hReadR hSourceL hSourceR hChart
  have hSide (j' : Bool) : (sideTime j') ∈ Icc (0 : ℝ) 1 := by cases j' <;> norm_num
  have hA (j' : Bool) : ContDiff ℝ ∞ (fun s : ℝ ↦ (featureL) (stripParameter s,chordParameter (sideTime j'))) := by
    rw [← contDiffOn_univ]
    exact hLc.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ ↦ hSide j')
  have hB (j' : Bool) : ContDiff ℝ ∞ (fun s : ℝ ↦ (featureR) (stripParameter s,chordParameter (sideTime j'))) := by
    rw [← contDiffOn_univ]
    exact hRc.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ ↦ hSide j')
  refine exists_cylindrical_forward_continuousSourceGauge S T ψ featureL featureR N B hA hB ?_
    pL pR pLlo pLhi pRlo pRhi hDiffL hDiffR hTailL hTailR hPL hPR
  intro j'
  filter_upwards [eventually_ge_atTop (trim+3)] with ℓ hℓ s hs
  let z : Point := (s,sideTime j')
  have hz : z ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1 := ⟨abs_le.mp hs,hSide j'⟩
  obtain ⟨hSrc,_,_,hΓ,_,_,_,_,_⟩ := hGeometry ℓ 3 hℓ
  have hSource := hSrc z hz
  have hFlat' (d : Bool) : ψ.toOpenPartialHomeomorph.IsImage
      (match d with | true => range j₁ | false => range j₀) (B d) := by
    cases d
    · simpa using hFlat false
    · simpa using hFlat true
  have hplus : z + (ℓ,0) = (s+ℓ,sideTime j') := by
    apply Prod.ext
    · rfl
    · exact add_zero _
  have hminus : z - (ℓ,0) = (s-ℓ,sideTime j') := by
    apply Prod.ext
    · rfl
    · exact sub_zero _
  have hL := original_weightedTube_chartFibre_mem_flat i j₀ j₁ u FL TL h₀ h₁ C₀
    ψ B hFlat' j' (s+ℓ) (by simpa only [hplus,S] using hSource.1)
  have hR := original_weightedTube_chartFibre_mem_flat i j₀ j₁ v FR TR k₀ k₁ C₁
    ψ B hFlat' j' (s-ℓ) (by simpa only [hminus,T] using hSource.2)
  have ht : (s,DirectSplice.traceSpliceTime j') = z := rfl
  have hL' (x : E) : (DirectSplice.fibreJacobian ψ S T ℓ (s,DirectSplice.traceSpliceTime j')).1 x
      ∈ B j' ↔ x ∈ PL j' (s+ℓ) := by
    rw [ht]
    simpa only [DirectSplice.fibreJacobian,hplus,S] using hL x
  have hR' (x : E) : (DirectSplice.fibreJacobian ψ S T ℓ (s,DirectSplice.traceSpliceTime j')).2 x
      ∈ B j' ↔ x ∈ PR j' (s-ℓ) := by
    rw [ht]
    simpa only [DirectSplice.fibreJacobian,hminus,T] using hR x
  have hTrace := DirectSplice.tracePlanes_eq_common_comap_of_same_chart ψ S T eL eR B ℓ j' s hL' hR'
  refine ⟨?_,hTrace⟩
  simpa only [z,spatialSpliceMiddleFeature,Prod.fst_add,Prod.snd_add,add_zero,
    Prod.fst_sub,Prod.snd_sub,sub_zero] using hΓ z hz

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_retained_cylindrical_continuousPhysicalSourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_retained_cylindrical_continuousPhysicalSourceGauge
