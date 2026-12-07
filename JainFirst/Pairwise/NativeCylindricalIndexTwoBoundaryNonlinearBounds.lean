module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNonlinearFibreBound
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryQuadraticActual
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySection
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Compact finite parameter capture for the nonlinear correction of
the actual original cylindrical splice on its unchanged weighted domain.
The middle background is globally a clipped read of the original
physical jet, not an arbitrary extension depending on neck length. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Unconditional.StageGluing.Nonlinear.Estimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local notation "Wide" => (Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1))
local notation "Band" => (Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1))
local notation "ds" => (((1,0) : Point))
local notation "dt" => (((0,1) : Point))
local instance nonlinearEstimateFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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



open TauCeti.Floer
open JainFirst.Unconditional.StageGluing.Nonlinear.Estimate JainFirst.StripGluing

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)

omit [BoundarylessManifold I M] in
/-- The selected original cylinder has one fixed Newton ball and one
physical quadratic constant in its original weight. The estimates hold
for the exact already-chosen equation at every sufficiently large
length, including the original offset and derivative. -/
theorem exists_retained_neck_uniform_quadratic
    (B : Bool → Submodule ℝ E)
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
      (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix) F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hChart : ball (0 : E) rChart ⊆ ψ.target) (hδ : 0 ≤ δ)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius))
    (K : Set TimedJet) (trim : ℝ) (hK : IsCompact K) (hKF : ∀ q ∈ K, q.2.1 ∈ N.features)
    (hKmem : ∀ ℓ z, z ∈ closedStrip → |z.1| ≤ ℓ-trim →
      GrowingJets.actualTimedJet (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
        (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix) ℓ z ∈ K)
    (Mnorm : ℝ) (hM : 0 ≤ Mnorm) :
    ∃ (C r Kvalue : ℝ), 0 ≤ C ∧ 0 < r ∧ 0 ≤ Kvalue ∧ 4*Mnorm*C*r ≤ 1 ∧
      ∀ᶠ ℓ in atTop,
        let P := DirectSplice.tracePlanes ψ S T eL eR B ℓ
        let Dom := StripW1p δ P 4
        let Target := StripLp (E := E) 4
        ∀ (Tsp : SpatialStripTube I (M := M) δ P) (m : Point →ᵇ TimedJet)
          (e : Target) (E₀ : Dom → Target) (D : Dom →L[ℝ] Target)
          (M₀ : Lp (E × E × E →L[ℝ] E) ∞ ν),
          RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ Tsp m e E₀ D M₀ →
          CylindricalQuadraticEstimate (X := Dom) (Y := Target) (E' := E)
            Tsp.region Tsp.fullBoundedValue E₀ D r C (2*Kvalue) (ρ/2) := by
  obtain ⟨hU,hG,hF,K',hK',hLip⟩ :=
    exists_retained_stitched_uniformFibreLipschitz C₀ C₁ ψ eL eR N hChart hρ hr hRad₀ hRad₁ K trim hK hKF hKmem
  obtain ⟨V,hV,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := I) (M := M) δ hδ
  let C := 2*K'*V
  let n := 4*Mnorm*C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  let r := min (ρ/(4*V)) (1/(1+n))
  have hr' : 0 < r := lt_min (div_pos hρ (by positivity)) (div_pos zero_lt_one (by positivity))
  have hSmall : n*r ≤ 1 := by
    calc
      n*r ≤ n*(1/(1+n)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hn
      _ = n/(1+n) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hV' : V*r < ρ/2 := by
    calc
      V*r ≤ V*(ρ/(4*V)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hV.le
      _ = ρ/4 := by field_simp
      _ < ρ/2 := by linarith
  refine ⟨C,r,K',hC,hr',hK',hSmall,?_⟩
  filter_upwards [eventually_ge_atTop (trim+2)] with ℓ hℓ
  dsimp only
  intro Tsp m e E₀ D M₀ hEq
  obtain ⟨hρT,_,_,hm,hZero,_,_,hDeriv,_,hState,_,_,hStitch⟩ := hEq
  obtain ⟨hβ,hB⟩ := hLip ℓ hℓ m hm
  have hG' := hρT.symm ▸ hG
  have hF' := hρT.symm ▸ hF
  have hRad : ρ/2 ≤ Tsp.radius := by rw [hρT]; exact half_le_self hρ.le
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  exact quadratic_of_actualCoefficients (Z := Whole) Tsp _ _ hU _ _ hG' hF' hβ _ _ E₀ D e hZero
    hDeriv hState hStitch hr' hK' (hVal _ Tsp) hV' hRad hB

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly





/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_uniform_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_uniform_quadratic
