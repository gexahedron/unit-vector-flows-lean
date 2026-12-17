module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The exact selected original component readouts give the literal
closed-band geometry required to identify actual forward gluing classes. -/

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
local instance forwardReadoutFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "a" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "b" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)


omit [I.Boundaryless] in
/-- Export the exact narrow physical readout of the existing retained
buffered geometry in the actual finite feature variables. The same
C₀, C₁, Darboux chart, feature ball, and alignment maps are used, so
this interface neither chooses a new radius nor changes any profile. -/
theorem eventually_retained_forward_band_readout
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → F₀ (a q,x) = ψ (T₀.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → F₁ (b q,x) = ψ (T₁.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → (a q,x) ∈ U₀ → T₀.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → (b q,x) ∈ U₁ → T₁.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ y ∈ ball (0 : E) N.radius,
      DirectSplice.coordinate ψ S T eL eR ℓ z y =
        compactChordSplice F₀ F₁ eL eR (spatialSpliceMiddleFeature left right ℓ z, y) ∧
      (z.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T ℓ z).1.IsInvertible ∧
        C₀.S.tube (z+(ℓ,0),eL y) ∈ ψ.source) ∧
      (1 ≤ z.1 → (DirectSplice.fibreJacobian ψ S T ℓ z).2.IsInvertible ∧
        C₁.S.tube (z-(ℓ,0),eR y) ∈ ψ.source) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : CompleteSpace Feat := FiniteDimensional.completeSpace ℝ Feat
  have htube₀ (w : Point) (v : E) :
      C₀.S.tube (w,v) = T₀.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← C₀.S.compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (v : E) :
      C₁.S.tube (w,v) = T₁.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← C₁.S.compactTube_pullback,C₁.compactTube_eq]
  have hReadL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius) :
      F₀ (left w,v) = C₀.S.coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀]
    exact hRead₀ _ _ hw
  have hReadR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius) :
      F₁ (right w,v) = C₁.S.coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁]
    exact hRead₁ _ _ hw
  have hSourceL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius)
      (hm : (left w,v) ∈ U₀) : C₀.S.tube (w,v) ∈ ψ.source := by rw [htube₀]; exact hSource₀ _ _ hw hm
  have hSourceR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius)
      (hm : (right w,v) ∈ U₁) : C₁.S.tube (w,v) ∈ ψ.source := by rw [htube₁]; exact hSource₁ _ _ hw hm
  have hLc := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu
  have hRc := contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv
  obtain ⟨trim,_,hGeometry⟩ := exists_retained_neckTube_geometry ψ S T a b N
    hU₀ hU₁ hF₀ hF₁ hLc hRc T₀.radius_pos T₁.radius_pos hReadL hReadR hSourceL hSourceR hChart
  filter_upwards [eventually_ge_atTop (trim+1)] with ℓ hℓ z hz hs y hy
  obtain ⟨_,_,_,_,hCoord,_,_,hLeft,hRight⟩ := hGeometry ℓ 1 hℓ
  have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨abs_le.mp hs,hz⟩
  exact ⟨hCoord z hz' y hy,hLeft z hz' y hy,hRight z hz' y hy⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_forward_band_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_forward_band_readout
