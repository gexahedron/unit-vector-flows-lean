module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhysicalReadout
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

/-! Recover smooth completed cylindrical coordinates from the actual
physical map using exactly its three original readouts, including the
common buffered chart at each seam. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance retainedLocalReadoutFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  (h₀ : ∀ t, u₀ (t,chordStart) ∈ range j₀) (h₁ : ∀ t, u₀ (t,chordFinish) ∈ range j₁)
  (k₀ : ∀ t, v₀ (t,chordStart) ∈ range j₀) (k₁ : ∀ t, v₀ (t,chordFinish) ∈ range j₁)
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁))
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ (cobordismFixedBoundaryTracePlanes j₀ j₁ v₀ Fr₁.frame k₀ k₁))
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "featureL" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "featureR" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ C₀.S C₁.S eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ C₀.S C₁.S eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)

local notation "Symbol" => (Lp (E × E × E →L[ℝ] E) ∞ ν)
local notation "patch" => (spatialSpliceFramePatch)
local notation "ζ" ℓ:max => (spatialSpliceMiddleFeature left right ℓ)

omit [I.Boundaryless] in
/-- The selected exact original three-region tube supplies all local
coordinate recovery maps needed by the closed-strip weak regularity
theorem. The middle compact neck is used at both seams; on the respective
strict exteriors the literal initial compact readouts are used. -/
theorem eventually_retained_neckTube_value_smooth_of_physical
    {F₀ F₁ : Feat × E → E} {U₀ : Set (Feat × E)} {U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall featureL featureR F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → F₀ (featureL q,x) = ψ (T₀.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → F₁ (featureR q,x) = ψ (T₁.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → (featureL q,x) ∈ U₀ → T₀.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → (featureR q,x) ∈ U₁ → T₁.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target) {ρ : ℝ} (hρN : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 T₁.radius)) :
    ∀ᶠ ℓ in atTop, ∀ (U : SpatialStripTube I (M := M) δ (P ℓ)) (x : Dom ℓ),
      x ∈ U.region → U.radius = ρ → U.tube = DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ →
      ∀ z ∈ closedStrip,
        ContMDiffWithinAt 𝓘(ℝ,Point) I ∞ (stripMap (U.map x)) closedStrip z →
        ContDiffWithinAt ℝ ∞ (U.fullBoundedValue x : Point → E) closedStrip z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : CompleteSpace Feat := FiniteDimensional.completeSpace ℝ Feat
  let : CompleteSpace PairFeature := FiniteDimensional.completeSpace ℝ PairFeature
  have htube₀ (w : Point) (v : E) :
      C₀.S.tube (w,v) = T₀.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₀.S).compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (v : E) :
      C₁.S.tube (w,v) = T₁.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₁.S).compactTube_pullback,C₁.compactTube_eq]
  have hReadL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius) :
      F₀ (left w,v) = (C₀.S).coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀]
    exact hRead₀ _ _ hw
  have hReadR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius) :
      F₁ (right w,v) = (C₁.S).coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁]
    exact hRead₁ _ _ hw
  have hSourceL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius)
      (hm : (left w,v) ∈ U₀) : C₀.S.tube (w,v) ∈ ψ.source := by rw [htube₀]; exact hSource₀ _ _ hw hm
  have hSourceR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius)
      (hm : (right w,v) ∈ U₁) : C₁.S.tube (w,v) ∈ ψ.source := by rw [htube₁]; exact hSource₁ _ _ hw hm
  have hLc := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu
  have hRc := contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv
  obtain ⟨G,_,hGeometry⟩ := exists_retained_neckTube_geometry ψ C₀.S C₁.S featureL featureR N hU₀ hU₁ hF₀ hF₁ hLc hRc
    T₀.radius_pos T₁.radius_pos hReadL hReadR hSourceL hSourceR hChart
  obtain ⟨G',_,hFeatures⟩ := N.tail_features
  filter_upwards [eventually_ge_atTop (G+2),eventually_ge_atTop (G'+2)]
    with ℓ hℓ hℓ' U x hx hρ hTube z hz hMap
  let ξ := U.fullBoundedValue x
  have hBall (w : Point) : ξ w ∈ ball (0 : E) ρ := by
    change U.fullBoundedValue x w ∈ ball 0 ρ
    rw [← hρ,U.fullBoundedValue_apply]
    exact U.value_ball hx _
  by_cases hL : z.1 < -1
  · let q (w : Point) := left (w+(ℓ,0))
    have hq : ContDiffOn ℝ ∞ q closedStrip := hLc.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun w hw ↦ by change (w+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1; simpa using hw)
    have hInj := T₀.readout_deriv_injective (stripParameter (z.1+ℓ),chordParameter z.2)
      (eL (ξ z)) (hRad₀ (hBall z))
    have hRead : i ∘ stripMap (U.map x) =ᶠ[𝓝[closedStrip] z] fun w ↦ T₀.smoothReadout (q w,eL (ξ w)) := by
      have hn := mem_nhdsWithin_of_mem_nhds (t := closedStrip) ((isOpen_Iio.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Iio (-1 : ℝ) from hL))
      filter_upwards [hn,self_mem_nhdsWithin] with w hw hc
      change w.1 < -1 at hw
      rw [Function.comp_apply,U.stripMap_eq_tube_fullBoundedValue hx hc,hTube,
        DirectSplice.tube_left ψ C₀.S C₁.S eL eR ℓ _ hw.le,htube₀]
      exact T₀.exact_readout _ _ (hRad₀ (hBall w))
    exact cylindricalExterior_value_smooth_of_originalReadout U x i T₀.smoothReadout T₀.readout_smooth q
      eL hz (hq z hz) (by
        have hPair : z+((ℓ,0) : Point) = (z.1+ℓ,z.2) :=
          Prod.ext rfl (by change z.2 + 0 = z.2; exact add_zero _)
        simpa only [q,ξ,cobordismFixedBoundary_physicalFeatures,hPair] using hInj) hRead hMap
  by_cases hR : 1 < z.1
  · let q (w : Point) := right (w-(ℓ,0))
    have hq : ContDiffOn ℝ ∞ q closedStrip := hRc.comp (contDiff_id.sub contDiff_const).contDiffOn
      (fun w hw ↦ by change (w-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1; simpa using hw)
    have hInj := T₁.readout_deriv_injective (stripParameter (z.1-ℓ),chordParameter z.2)
      (eR (ξ z)) (hRad₁ (hBall z))
    have hRead : i ∘ stripMap (U.map x) =ᶠ[𝓝[closedStrip] z] fun w ↦ T₁.smoothReadout (q w,eR (ξ w)) := by
      have hn := mem_nhdsWithin_of_mem_nhds (t := closedStrip) ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Ioi (1 : ℝ) from hR))
      filter_upwards [hn,self_mem_nhdsWithin] with w hw hc
      change 1 < w.1 at hw
      rw [Function.comp_apply,U.stripMap_eq_tube_fullBoundedValue hx hc,hTube,
        DirectSplice.tube_right ψ C₀.S C₁.S eL eR ℓ _ hw.le,htube₁]
      exact T₁.exact_readout _ _ (hRad₁ (hBall w))
    exact cylindricalExterior_value_smooth_of_originalReadout U x i T₁.smoothReadout T₁.readout_smooth q
      eR hz (hq z hz) (by
        have hPair : z-((ℓ,0) : Point) = (z.1-ℓ,z.2) :=
          Prod.ext rfl (by change z.2 - 0 = z.2; exact sub_zero _)
        simpa only [q,ξ,cobordismFixedBoundary_physicalFeatures,hPair] using hInj) hRead hMap
  have hzFin : z.1 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [le_of_not_gt hL],by linarith [le_of_not_gt hR]⟩
  let q := ζ ℓ
  let Λ := compactChordSplice F₀ F₁ eL eR
  have hq := contDiffOn_spatialSpliceMiddleFeature left right ℓ hLc hRc z hz
  have hFeature : q z ∈ N.features := by
    have hL₂ : (z+((ℓ,0) : Point)).2 = z.2 := by change z.2 + 0 = z.2; exact add_zero _
    have hR₂ : (z-((ℓ,0) : Point)).2 = z.2 := by change z.2 - 0 = z.2; exact sub_zero _
    change (featureL (stripParameter ((z+(ℓ,0)).1),chordParameter ((z+(ℓ,0)).2)),
      featureR (stripParameter ((z-(ℓ,0)).1),chordParameter ((z-(ℓ,0)).2)),pregluingCutoff z.1) ∈ N.features
    rw [hL₂,hR₂]
    exact hFeatures ℓ z.1 (chordParameter z.2) (by linarith [(abs_lt.mpr hzFin : |z.1| < 2)])
  have hξ : ξ z ∈ ball (0 : E) N.radius := ball_subset_ball hρN (hBall z)
  have hFibre : (q z,ξ z) ∈ N.features ×ˢ ball (0 : E) N.radius := ⟨hFeature,hξ⟩
  have hΛ := (N.smooth _ hFibre).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hFibre)
  have hInv := (N.displaced (q z) hFeature (ξ z) hξ).2.2.2.2.2
  obtain ⟨_,_,_,_,hCoord,hTarget,_,hLeft,hRight⟩ := hGeometry ℓ 2 hℓ
  have hn := mem_nhdsWithin_of_mem_nhds (t := closedStrip) ((isOpen_Ioo.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Ioo (-2 : ℝ) 2 from hzFin))
  refine cylindricalMiddle_value_smooth_of_bufferedReadout C₀.S C₁.S U x hx ψ eL eR ℓ hTube Λ q hz
    hq hΛ hInv ?_ hMap
  filter_upwards [hn,self_mem_nhdsWithin] with w hw hc y hy
  change w.1 ∈ Ioo (-2 : ℝ) 2 at hw
  have hw' : w ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 := ⟨Ioo_subset_Icc_self hw,hc⟩
  have hy' : y ∈ ball (0 : E) N.radius := ball_subset_ball hρN (by simpa only [hρ] using hy)
  have ha : DirectSplice.coordinate ψ C₀.S C₁.S eL eR ℓ w y = Λ (q w,y) := hCoord w hw' y hy'
  have htarget : Λ (q w,y) ∈ ψ.target := by rw [← ha]; exact (hTarget w hw' y hy').1
  exact ⟨ha,htarget,hLeft w hw' y hy',hRight w hw' y hy'⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_neckTube_value_smooth_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_neckTube_value_smooth_of_physical
