module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! One fixed retained tube radius, actual middle finite coefficients and
the true shrinking weighted offset give the original completed equation.
The component geometric sections and the full trace Sobolev carrier are
both kept literal. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Wide" => Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1)
local notation "Band" => Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local instance selectedSectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "a" => cobordismFixedBoundaryFeature i u₀ Fr₀.matrix
local notation "b" => cobordismFixedBoundaryFeature i v₀ Fr₁.matrix
local notation "left" => cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix
local notation "right" => cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix
local notation "Feat" => CobordismFixedBoundaryFeatures E W
local notation "PairFeature" => Feat × Feat × ℝ
local notation "TimedJet" => ℝ × (PairFeature × (Point →L[ℝ] PairFeature))
local notation "Target" => StripLp (E := E) 4
local notation "ClosedBuffer" => Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1)
local notation "Middle" => Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1)
local notation "Window" => Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1)

/-- The exact original completed equation, original raw derivative and
original weighted offset at one retained length. This named packet lets
the eventual family choose one witness at each length before any
subsequent accuracy bound is imposed. -/
@[expose] def RetainedNeckEquationAt
    (F₀ F₁ : Feat × E → E) (ℓ ρ : ℝ)
    (U : SpatialStripTube I (M := M) δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ)) (m : Point →ᵇ TimedJet)
    (offset : Target) (E₀ : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) → Target) (D : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) →L[ℝ] Target)
    (M₀ : Lp (E × E × E →L[ℝ] E) ∞ ν) : Prop :=
  let Jc := cobordismFixedBoundary_endComplex A ψ
  let Λ := compactChordSplice F₀ F₁ eL eR
  let J := literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background ℓ) m
    (shiftedCoefficientBackground C₁.background (-ℓ)) (exteriorPrincipal eL C₀.principal)
    (TimedCoefficients.principal Λ Jc) (exteriorPrincipal eR C₁.principal)
  let Z := literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background ℓ) m
    (shiftedCoefficientBackground C₁.background (-ℓ)) (exteriorZeroth eL C₀.zerothResidual)
    (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
  U.radius = ρ ∧ U.tube = DirectSplice.tube ψ (C₀.S) (C₁.S) eL eR ℓ ∧
  EqOn m (GrowingJets.actualTimedJet left right ℓ) Band ∧
  (∀ z, m z = GrowingJets.actualTimedJet left right ℓ (coefficientBandClip z)) ∧
  E₀ 0 = offset ∧
  ((offset : Point → E) =ᵐ[ν]
    DirectResidual.movingWeightedOffset A ψ (fun z ↦ DirectSplice.coordinate ψ (C₀.S) (C₁.S) eL eR ℓ z 0) (DirectSplice.movingFrame ψ (C₀.S) (C₁.S) eL eR ℓ) δ) ∧
  ContDiffOn ℝ ∞ E₀ U.region ∧ HasFDerivAt E₀ D 0 ∧
  (∀ x : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4), D x =ᵐ[ν] fun z ↦ (x.val z).2.1 + J z 0 (x.val z).2.2 +
    fderiv ℝ (Z z) 0 (x.val z).1) ∧
  (∀ x ∈ U.region, E₀ x =ᵐ[ν] fun z ↦ (x.val z).2.1 +
    J z (U.fullBoundedValue x z) (x.val z).2.2 +
    Real.exp (δ*|z.1|) • Z z (U.fullBoundedValue x z)) ∧
  D = stripJetOperator δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4 M₀ ∧
  (∀ᵐ z ∂ν, ∀ j : E × E × E,
    M₀ z j = j.2.1 + J z 0 j.2.2 + fderiv ℝ (Z z) 0 j.1) ∧
  ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) U.radius,
    let β := stitchedCoefficientBackground (shiftedCoefficientBackground C₀.background ℓ) m
      (shiftedCoefficientBackground C₁.background (-ℓ))
    stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
      (exteriorPrincipal eR C₁.principal) (β z,v) = J z v ∧
    stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
      (exteriorZeroth eR C₁.zerothResidual) (β z,v) = Z z v

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The corrected state solves the genuine unweighted weak equation in
the completed tube's actual coordinate representative. Both coefficients
are the original three displaced readouts, and the derivatives are the
unweighted derivative slots of the same selected Sobolev element. -/
theorem retainedEquationAt_zero_weakEquation
    (F₀ F₁ : Feat × E → E) (ℓ ρ : ℝ)
    (U : SpatialStripTube I (M := M) δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ)) (m : Point →ᵇ TimedJet)
    (offset : Target) (E₀ : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) → Target) (D : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) →L[ℝ] Target)
    (M₀ : Lp (E × E × E →L[ℝ] E) ∞ ν)
    (hPack : RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m offset E₀ D M₀)
    (x : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4)) (hx : x ∈ U.region) (hzero : E₀ x = 0) :
    let Jc := cobordismFixedBoundary_endComplex A ψ
    let Λ := compactChordSplice F₀ F₁ eL eR
    let J := literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background ℓ) m
      (shiftedCoefficientBackground C₁.background (-ℓ)) (exteriorPrincipal eL C₀.principal)
      (TimedCoefficients.principal Λ Jc) (exteriorPrincipal eR C₁.principal)
    let Z := literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background ℓ) m
      (shiftedCoefficientBackground C₁.background (-ℓ)) (exteriorZeroth eL C₀.zerothResidual)
      (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
    ∀ᵐ z ∂ν, SpatialStripTube.coordinateWeakDerivative x z ds +
      J z (U.fullBoundedValue x z) (SpatialStripTube.coordinateWeakDerivative x z dt) +
      Z z (U.fullBoundedValue x z) = 0 := by
  intro Jc Λ J Z
  obtain ⟨_,_,_,_,_,_,_,_,_,hRead,_,_,_⟩ := hPack
  have ha := hRead x hx
  rw [hzero] at ha
  filter_upwards [ha,Lp.coeFn_zero E 4 ν] with z hz h₀
  rw [h₀,Pi.zero_apply] at hz
  have hMul : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add,show -δ * |z.1| + δ * |z.1| = 0 by ring,Real.exp_zero]
  have hs := congrArg (fun (val : E) ↦ Real.exp (-δ * |z.1|) • val) hz
  simpa only [SpatialStripTube.coordinateWeakDerivative,smul_apply,
    StripGluing.Sobolev.jetDerivativeL_apply,one_smul,zero_smul,add_zero,zero_add,
    smul_add,map_smul,smul_smul,hMul,smul_zero] using hs.symm

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- This is the exact complex weak-Cauchy–Riemann interface needed by the
native completed-zero regularity engine. The stitched physical coefficients
are used here, so one smooth pair can be used across both neck seams. -/
theorem retainedEquationAt_zero_isWeakCauchyRiemannOn
    (F₀ F₁ : Feat × E → E) (ℓ ρ : ℝ)
    (U : SpatialStripTube I (M := M) δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ)) (m : Point →ᵇ TimedJet)
    (offset : Target) (E₀ : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) → Target) (D : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) →L[ℝ] Target)
    (M₀ : Lp (E × E × E →L[ℝ] E) ∞ ν)
    (hPack : RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m offset E₀ D M₀)
    (hδ : 0 ≤ δ) (x : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4)) (hx : x ∈ U.region) (hzero : E₀ x = 0) :
    let Jc := cobordismFixedBoundary_endComplex A ψ
    let Λ := compactChordSplice F₀ F₁ eL eR
    let β := stitchedCoefficientBackground (shiftedCoefficientBackground C₀.background ℓ) m
      (shiftedCoefficientBackground C₁.background (-ℓ))
    let J := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
      (exteriorPrincipal eR C₁.principal)
    let Z := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
      (exteriorZeroth eR C₁.zerothResidual)
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ J (β (z.re,z.im),v)) (fun z v ↦ -Z (β (z.re,z.im),v))
      (fun z ↦ U.fullBoundedValue x (z.re,z.im)) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  intro Jc Λ β J Z
  apply isWeakCauchyRiemannOn_complexClosedStrip (U.fullBoundedValue x)
    (SpatialStripTube.coordinateWeakDerivative x) (fun z v ↦ J (β z,v)) (fun z v ↦ -Z (β z,v))
    (U.fullBoundedValue x).continuous.continuousOn (U.fullBoundedValue_memLp hδ x)
    (SpatialStripTube.coordinateWeakDerivative_memLp hδ x) (U.fullBoundedValue_hasWeakFDeriv hδ x)
  have hPack' := hPack
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hMatch⟩ := hPack'
  filter_upwards [retainedEquationAt_zero_weakEquation C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m offset E₀ D M₀
    hPack x hx hzero,openStrip_ae] with z hz ho
  have hxz : U.fullBoundedValue x z ∈ ball (0 : E) U.radius := by
    rw [U.fullBoundedValue_apply]
    exact U.value_ball hx _
  obtain ⟨hJ,hZ⟩ := hMatch z ho _ hxz
  change _ + J (β z,U.fullBoundedValue x z) _ = -Z (β z,U.fullBoundedValue x z)
  dsimp only [J,Z,β,Jc,Λ]
  rw [hJ,hZ]
  exact eq_neg_of_add_eq_zero_left hz

/-- A fixed radius and a uniform bound for the actual shrinking
weighted offset, with all original geometric and raw-symbol data. -/
@[expose] def RetainedNeckCompletedEquation
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart) : Prop :=
    ∃ (ρ C : ℝ), 0 < ρ ∧ 0 < C ∧ ρ ≤ N.radius ∧
      MapsTo eL (ball (0 : E) ρ) (ball 0 (C₀.S).radius ∩ ball 0 T₀.radius) ∧
      MapsTo eR (ball (0 : E) ρ) (ball 0 (C₁.S).radius ∩ ball 0 T₁.radius) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
        ∃ (U : SpatialStripTube I (M := M) δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ))
          (m : Point →ᵇ TimedJet) (offset : Target) (E₀ : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) → Target)
          (D : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B ℓ) 4) →L[ℝ] Target) (M₀ : Lp (E × E × E →L[ℝ] E) ∞ ν),
          RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m offset E₀ D M₀ ∧
          ‖offset‖ ≤ C*ε*(2 : ℝ)^(1/4 : ℝ)

/-- The selected finite geometric witnesses, the two original completed
component sections, and the original source decay together construct
the exact completed pregluing equation at all sufficiently long lengths.
The bounded middle background is retained in the output, including its
literal timed jet on the physical band. The operator and nonlinear
coefficients therefore refer to the same chart, not an independently
defined bounded approximation. -/
theorem exists_retained_neck_completedEquation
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
    (hChart : ball (0 : E) rChart ⊆ ψ.target) (hδ : 0 ≤ δ)
    (K : Set TimedJet) (trim : ℝ) (hK : IsCompact K)
    (hKF : ∀ y ∈ K, y.2.1 ∈ N.features)
    (hKmem : ∀ ℓ z, z ∈ closedStrip → |z.1| ≤ ℓ-trim →
      GrowingJets.actualTimedJet left right ℓ z ∈ K)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop, ∀ z ∈ Window,
      Real.exp (δ*ℓ) * ‖DirectResidual.coordinateSource A ψ
        (TauCeti.Floer.preglue (fun _ ↦ 0) (ψ ∘ stripMap u₀) (ψ ∘ stripMap v₀) ℓ) z‖ < ε) :
    RetainedNeckCompletedEquation C₀ C₁ ψ eL eR B N := by
  unfold RetainedNeckCompletedEquation
  let _ : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let _ : ProperSpace TimedJet := FiniteDimensional.proper ℝ TimedJet
  let Λ := compactChordSplice F₀ F₁ eL eR
  have htube₀ (w : Point) (v : E) :
      (C₀.S).tube (w,v) = T₀.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₀.S).compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (v : E) :
      (C₁.S).tube (w,v) = T₁.tube ((stripParameter w.1,chordParameter w.2),v) := by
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
      (hm : (left w,v) ∈ U₀) : (C₀.S).tube (w,v) ∈ ψ.source := by
    rw [htube₀]
    exact hSource₀ _ _ hw hm
  have hSourceR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius)
      (hm : (right w,v) ∈ U₁) : (C₁.S).tube (w,v) ∈ ψ.source := by
    rw [htube₁]
    exact hSource₁ _ _ hw hm
  have hLc := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu
  have hRc := contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv
  obtain ⟨ρ,hρ,hρN,hρL,hρR⟩ := exists_fixed_splice_radius (C₀.S) (C₁.S) a b N T₀.radius_pos T₁.radius_pos
  obtain ⟨Lg,_,hL⟩ := exists_retained_neckTube_geometry ψ (C₀.S) (C₁.S) a b N hU₀ hU₁ hF₀ hF₁
    hLc hRc T₀.radius_pos T₁.radius_pos hReadL hReadR hSourceL hSourceR hChart
  let L := Lg+2
  obtain ⟨L',hL'⟩ := exists_retainedMiddleCoefficientData A ψ (C₀.S) (C₁.S) a b N hU₀ hU₁ hF₀ hF₁
    hLc hRc T₀.radius_pos T₁.radius_pos hReadL hReadR hChart
  let G := fun y : TimedJet ↦ (fiberDerivative Λ (y.2.1,0)).inverse
  have hG : ContinuousOn G K := by
    intro y hy
    have h := hKF y hy
    have h0 : (0 : E) ∈ ball 0 N.radius := mem_ball_self N.radius_pos
    have hp : (y.2.1,(0 : E)) ∈ N.features ×ˢ ball (0 : E) N.radius := ⟨h,h0⟩
    have hD := (N.smooth _ hp).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hp)
    have hC : ContDiffAt ℝ ∞ (fiberDerivative Λ) (y.2.1,0) := by
      unfold fiberDerivative
      exact (hD.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
    have hInv := (N.displaced y.2.1 h 0 h0).2.2.2.2.2
    have hMap : Continuous (fun w : TimedJet ↦ (w.2.1,(0 : E))) :=
      (continuous_fst.comp continuous_snd).prodMk continuous_const
    have hc' : ContinuousAt (fun p : PairFeature × E ↦ (fiberDerivative Λ p).inverse) (y.2.1,0) :=
      (hC.clm_inverse hInv).continuousAt
    have hAt : ContinuousAt G y :=
      ContinuousAt.comp (f := fun w : TimedJet ↦ (w.2.1,(0 : E)))
        (g := fun p : PairFeature × E ↦ (fiberDerivative Λ p).inverse) (x := y)
        hc' (hMap.continuousAt (x := y))
    exact hAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hG.norm
  let C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hWideMid : Wide ⊆ Middle := fun _ hz ↦ ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
  have hMidClosed : Middle ⊆ ClosedBuffer := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hWinWide : Window ⊆ Wide := fun _ hz ↦ ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  refine ⟨ρ,C',hρ,hC',hρN,hρL,hρR,fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max L (max L' (trim+2)))),hSmall ε hε] with ℓ hℓ hs
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ₂ := (le_max_right (1 : ℝ) _).trans hℓ
  have hℓ₃ := (le_max_right L _).trans hℓ₂
  have hℓL : L ≤ ℓ := (le_max_left _ _).trans hℓ₂
  have hℓL' : L' ≤ ℓ := (le_max_left _ _).trans hℓ₃
  have htrim : trim+2 ≤ ℓ := (le_max_right _ _).trans hℓ₃
  obtain ⟨hZero,hΦ,hΓ,hFrame,_,hTarget,hInj,hLeft,hRight⟩ := hL ℓ 2 hℓL
  obtain ⟨V,m,hV,hm,hJ,hZ,hmExact,hmClip,hM⟩ := hL' ℓ hℓL'
  have hSub : ball (0 : E) ρ ⊆ ball 0 N.radius := ball_subset_ball hρN
  obtain ⟨U,hUR,hUC,hUT⟩ := DirectSplice.exists_spatialStripTube_directCylindricalSplice
    ψ (C₀.S) (C₁.S) eL eR ℓ B hδ hρ (fun _ hz ↦ (hρL hz).1) (fun _ hz ↦ (hρR hz).1)
    (fun z hz x hx ↦ hLeft z (hMidClosed hz) x (hSub hx))
    (fun z hz x hx ↦ hRight z (hMidClosed hz) x (hSub hx))
    (hΦ.mono (prod_mono_right hSub))
    (fun z hz x hx ↦ (hTarget z (hMidClosed hz) x (hSub hx)).1)
    (fun z hz x hx ↦ (hTarget z (hMidClosed hz) x (hSub hx)).2)
    (fun z hz ↦ (hInj z (hMidClosed hz)).mono hSub)
  have hCentre : (fun z ↦ DirectSplice.coordinate ψ (C₀.S) (C₁.S) eL eR ℓ z (0 : E)) =
      TauCeti.Floer.preglue (fun _ ↦ 0) (ψ ∘ stripMap u₀) (ψ ∘ stripMap v₀) ℓ := by
    have eqL : (fun w : Point ↦ (C₀.S).coordinateTube ψ (w,0)) = ψ ∘ stripMap u₀ := by
      funext w
      rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀,T₀.center_eq]
      rfl
    have eqR : (fun w : Point ↦ (C₁.S).coordinateTube ψ (w,0)) = ψ ∘ stripMap v₀ := by
      funext w
      rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁,T₁.center_eq]
      rfl
    funext z
    rw [DirectSplice.coordinate_zero,eqL,eqR]
  have hq : ContDiffOn ℝ ∞ (fun z ↦ DirectSplice.coordinate ψ (C₀.S) (C₁.S) eL eR ℓ z (0 : E)) Wide := by
    exact hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ ⟨hWideMid hz,mem_ball_self N.radius_pos⟩)
  have hΓinv (z : Point) (hz : z ∈ Window) : (DirectSplice.movingFrame ψ (C₀.S) (C₁.S) eL eR ℓ z).IsInvertible := by
    have hw := hMidClosed (hWideMid (hWinWide hz))
    rw [← (DirectSplice.hasFDerivAt_coordinate_zero ψ (C₀.S) (C₁.S) eL eR ℓ hw.2
      (hZero _ hw).1 (hZero _ hw).2).fderiv]
    exact (hTarget z hw 0 (mem_ball_self N.radius_pos)).2
  have hΓbound (z : Point) (hz : z ∈ Window) : ‖(DirectSplice.movingFrame ψ (C₀.S) (C₁.S) eL eR ℓ z).inverse‖ ≤ C' := by
    have hw := hMidClosed (hWideMid (hWinWide hz))
    let y := GrowingJets.actualTimedJet left right ℓ z
    have hy : y ∈ K := hKmem ℓ z hw.2 (by linarith [(abs_le.mpr hz.1 : |z.1| ≤ 1)])
    rw [hFrame z hw]
    exact (hC (mem_image_of_mem (fun v ↦ ‖G v‖) hy)).trans (le_max_left _ _)
  have hs' (z : Point) (hz : z ∈ Window) :
      Real.exp (δ*ℓ) * ‖DirectResidual.coordinateSource A ψ (fun z ↦ DirectSplice.coordinate ψ (C₀.S) (C₁.S) eL eR ℓ z 0) z‖ ≤ ε := by
    rw [hCentre]
    exact (hs z hz).le
  obtain ⟨offset,hOffset,hOffsetBound⟩ := DirectResidual.exists_movingWeightedOffset_target A ψ
    (fun z ↦ DirectSplice.coordinate ψ (C₀.S) (C₁.S) eL eR ℓ z 0) (DirectSplice.movingFrame ψ (C₀.S) (C₁.S) eL eR ℓ) hδ hℓ1 hC'.le hε.le hq (hΓ.mono hWideMid)
    hΓinv hΓbound (fun z hz ↦ (hTarget z (hMidClosed (hWideMid (hWinWide hz))) 0
      (mem_ball_self N.radius_pos)).1) hs'
  have hUSub : ball (0 : E) U.radius ⊆ ball 0 N.radius := by rw [hUR]; exact hSub
  have hUρ (x : E) (hx : x ∈ ball (0 : E) U.radius) : x ∈ ball 0 ρ := by
    rwa [hUR] at hx
  obtain ⟨E₀,D,_,hOffsetZero,hSmooth,hDeriv,hJet,hEq,hSymbol⟩ :=
    exists_retainedCylindricalSplice_completedEquation C₀ C₁ ψ eL eR ℓ B U hUT hu hv
      (fun x hx ↦ hρL (hUρ x hx)) (fun x hx ↦ hρR (hUρ x hx))
      (fun z hz x hx ↦ hLeft z (hMidClosed (hWideMid hz)) x (hUSub hx))
      (fun z hz x hx ↦ hRight z (hMidClosed (hWideMid hz)) x (hUSub hx))
      (fun z hz hs ↦ hZero z ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,Ioo_subset_Icc_self hz⟩)
      (hΦ.mono (prod_mono hWideMid hUSub)) m hV hm _ _
      (hJ.mono (prod_mono_right hUSub)) (hZ.mono (prod_mono_right hUSub))
      (fun z hz hs x hx ↦ hM z hz hs x (hUSub hx)) offset hOffset
  obtain ⟨M₀,hOp,hSym,hStitch⟩ := hSymbol
  exact ⟨U,m,offset,E₀,D,M₀,
    ⟨hUR,hUT,hmExact,hmClip,hOffsetZero,hOffset,hSmooth,hDeriv,hJet,hEq,hOp,hSym,hStitch⟩,hOffsetBound⟩


omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Choose one actual radius/section/offset/symbol family on the
sufficiently long cylindrical necks. The same chosen family continues
to have vanishing offset: each tighter bound applies to the identical
physical weighted L4 element by a.e. uniqueness, not by choosing
another family of sections after the accuracy is fixed. The dummy
short-length entries are only used to totalize the function required
by the asymptotic splice theorem. -/
theorem exists_retained_neck_equationFamily
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hPack : RetainedNeckCompletedEquation C₀ C₁ ψ eL eR B N) :
    ∃ (ρ : ℝ) (middle : ℝ → Point →ᵇ TimedJet) (offset : ℝ → Target)
      (coeff : ℝ → Lp (E × E × E →L[ℝ] E) ∞ ν),
      0 < ρ ∧ ρ ≤ N.radius ∧
      MapsTo eL (ball (0 : E) ρ) (ball 0 (C₀.S).radius ∩ ball 0 T₀.radius) ∧
      MapsTo eR (ball (0 : E) ρ) (ball 0 (C₁.S).radius ∩ ball 0 T₁.radius) ∧
      Tendsto offset atTop (𝓝 0) ∧
      (∀ R, ∀ᵐ z ∂ν, ∀ x : E, coeff R z (0,x,0) = x) ∧
      ∀ᶠ R in atTop, ∃ (U : SpatialStripTube I (M := M) δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B R))
          (E₀ : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B R) 4) → Target) (D : (StripW1p δ (DirectSplice.tracePlanes ψ (C₀.S) (C₁.S) eL eR B R) 4) →L[ℝ] Target),
        RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ R ρ U (middle R) (offset R) E₀ D (coeff R) := by
  classical
  obtain ⟨ρ,C,hρ,hC,hρN,hρL,hρR,hAll⟩ := hPack
  obtain ⟨R₀,hStart⟩ := eventually_atTop.1 (hAll 1 zero_lt_one)
  choose U m off E₀ D M hF hBound using hStart
  let middle (R : ℝ) : Point →ᵇ TimedJet := if h : R₀ ≤ R then m R h else
    BoundedContinuousFunction.const Point 0
  let offset (R : ℝ) : Target := if h : R₀ ≤ R then off R h else 0
  let coeff (R : ℝ) : Lp (E × E × E →L[ℝ] E) ∞ ν :=
    if h : R₀ ≤ R then M R h else constantStripJetSymbol 0
  refine ⟨ρ,middle,offset,coeff,hρ,hρN,hρL,hρR,?_,?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let x := (2 : ℝ)^(1/4 : ℝ)
    have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
    let η := ε/(2*(C*x))
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [eventually_ge_atTop R₀,hAll η hη] with R hR hShort
    obtain ⟨U',m',off',E₀',D',M',hF',hBound'⟩ := hShort
    obtain ⟨_,_,_,_,_,ha,_,_,_,_,_,_⟩ := hF R hR
    obtain ⟨_,_,_,_,_,ha',_,_,_,_,_,_⟩ := hF'
    have hEq : off R hR = off' := by
      apply Lp.ext
      exact ha.trans ha'.symm
    rw [dist_zero_right]
    change ‖if h : R₀ ≤ R then off R h else 0‖ < ε
    rw [dite_eq_left hR,hEq]
    have hB : C*η*x = ε/2 := by
      dsimp only [η]
      field_simp [hx.ne',hC.ne']
    exact hBound'.trans_lt (by change C*η*x < ε; rw [hB]; linarith)
  · intro R
    by_cases hR : R₀ ≤ R
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hS,_⟩ := hF R hR
      change ∀ᵐ z ∂ν, ∀ x : E, (if h : R₀ ≤ R then M R h else constantStripJetSymbol 0) z (0,x,0) = x
      rw [dite_eq_left hR]
      filter_upwards [hS] with z hz x
      simp only [hz,map_zero,add_zero]
    · change ∀ᵐ z ∂ν, ∀ x : E, (if h : R₀ ≤ R then M R h else constantStripJetSymbol 0) z (0,x,0) = x
      rw [dite_eq_right hR]
      filter_upwards [constantStripJetSymbol_ae (0 : E →L[ℝ] E)] with z hz x
      simp only [hz,zero_apply,add_zero]
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    exact ⟨U R hR,E₀ R hR,D R hR, by
      simpa only [middle,offset,coeff,dite_eq_left hR] using hF R hR⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retainedEquationAt_zero_weakEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retainedEquationAt_zero_weakEquation

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retainedEquationAt_zero_isWeakCauchyRiemannOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retainedEquationAt_zero_isWeakCauchyRiemannOn

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_completedEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_completedEquation

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_equationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_equationFamily
