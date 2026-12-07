module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets

/-! The retained family has unique corrected weak solutions in its true
two-phase slice at sufficiently long necks. The same chosen offset,
weighted Sobolev trace carrier and original derivative persist through
Newton. A weak zero is not yet asserted to be a smooth native strip. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.StripGluing
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance correctedFamilyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Solve one exact, previously chosen retained family, obtaining a
literal small state at every sufficiently large neck and uniqueness only
in its actual zero-phase slice. The conclusion preserves that packet's
raw symbol and original weighted offset for reverse recovery. -/
theorem eventually_retainedNeck_physicalSlice_correction
    (F₀ F₁ : Feat × E → E) (ρ : ℝ)
    (middle : ℝ → Point →ᵇ TimedJet) (offset : ℝ → Target)
    (coeff : ℝ → Lp (E × E × E →L[ℝ] E) ∞ ν)
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (Mnorm C r Kvalue : ℝ) (hM : 0 ≤ Mnorm) (hC : 0 ≤ C) (hr : 0 < r)
    (hSmall : 4*Mnorm*C*r ≤ 1) (hOffset : Tendsto offset atTop (𝓝 0))
    (hPack : ∀ᶠ ℓ in atTop, ∃ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target),
      RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (middle ℓ) (offset ℓ) E₀ D (coeff ℓ))
    (hInverse : ∀ᶠ ℓ in atTop,
      let D := stripJetOperator δ (P ℓ) 4 (coeff ℓ)
      let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
      ∃ Sq : Target →L[ℝ] Dom ℓ, D.comp Sq = ContinuousLinearMap.id ℝ Target ∧
        Sq.range = Λ.ker ∧ ‖Sq‖ ≤ Mnorm)
    (hQuad : ∀ᶠ ℓ in atTop, ∀ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (m : Point →ᵇ TimedJet) (off : Target)
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target)
        (A₀ : Lp (E × E × E →L[ℝ] E) ∞ ν),
      RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m off E₀ D A₀ →
      closedBall 0 r ⊆ U.region ∧
      (∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r,
        ‖remainder E₀ D x - remainder E₀ D y‖ ≤ C*(‖x‖+‖y‖)*‖x-y‖) ∧
      (∀ y ∈ U.region, ‖U.fullBoundedValue y‖ < ρ/2 →
        ‖remainder E₀ D y‖ ≤ (2*Kvalue)*‖U.fullBoundedValue y‖*‖y‖)) :
    ∀ᶠ ℓ in atTop,
      let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
      ∃ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target)
        (Sq : Target →L[ℝ] Dom ℓ) (x : Dom ℓ),
        RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (middle ℓ) (offset ℓ) E₀ D (coeff ℓ) ∧
        x ∈ U.region ∧ x ∈ closedBall 0 r ∧ Λ x = 0 ∧ E₀ x = 0 ∧ ‖x‖ ≤ 2*Mnorm*‖offset ℓ‖ ∧
        D.comp Sq = ContinuousLinearMap.id ℝ Target ∧ Sq.range = Λ.ker ∧ ‖Sq‖ ≤ Mnorm ∧
        (∀ y ∈ U.region, ‖U.fullBoundedValue y‖ < ρ/2 →
          ‖remainder E₀ D y‖ ≤ (2*Kvalue)*‖U.fullBoundedValue y‖*‖y‖) ∧
        ∀ y ∈ closedBall 0 r, Λ y = 0 → E₀ y = 0 → y = x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ht : Tendsto (fun ℓ ↦ Mnorm*‖offset ℓ‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero] using hOffset.norm.const_mul Mnorm
  have hs : ∀ᶠ ℓ in atTop, Mnorm * ‖offset ℓ‖ ≤ r/2 :=
    (ht.eventually_lt_const (by positivity : 0 < r/2)).mono (fun _ hx ↦ hx.le)
  filter_upwards [hPack,hInverse,hQuad,hs] with ℓ hℓ hI hQ hSize
  obtain ⟨U,E₀,D,hEq⟩ := hℓ
  obtain ⟨Sq,hSq,hRange,hNorm⟩ := hI
  obtain ⟨hRegion,hEst,hValueRem⟩ := hQ U (middle ℓ) (offset ℓ) E₀ D (coeff ℓ) hEq
  have hEq' := hEq
  obtain ⟨_,_,_,_,hZero,_,_,_,_,_,hD,_,_⟩ := hEq'
  have hSq' : D.comp Sq = ContinuousLinearMap.id ℝ Target := by rwa [hD]
  have hDefect : Mnorm*‖E₀ 0‖ ≤ r/2 := by rwa [hZero]
  obtain ⟨x,hx,hPhase,hSolution,hBound,hUnique,_⟩ :=
    exists_cylindrical_zero_on_physicalSlice L R hδ ℓ eL eR E₀ D Sq hSq' hRange hr.le hC hM
      hNorm hEst hSmall hDefect
  exact ⟨U,E₀,D,Sq,x,hEq,hRegion hx,hx,hPhase,hSolution,by simpa only [hZero] using hBound,
    hSq',hRange,hNorm,hValueRem,hUnique⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retainedNeck_physicalSlice_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retainedNeck_physicalSlice_correction
