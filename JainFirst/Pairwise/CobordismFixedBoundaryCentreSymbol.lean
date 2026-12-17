module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# The exact completed centre coefficient of a native fixed-boundary section

The literal three linearized slots do not require a separate replacement chart.
-/
@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer
open NativeInterface.V2
open Native.StripAnalysis
open Analysis (boundedOpenComposition boundedOpenComposition_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Jet" => (E × E × E)

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local instance : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace E := FiniteDimensional.proper ℝ E
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

def centreRaw (b : Jets) : Jet →L[ℝ] E :=
  stripCRJetCoefficient (C.principal (b,0)) (fderiv ℝ (fun x : E ↦ C.zerothResidual (b,x)) 0)

theorem centreRaw_continuous : ContinuousOn (centreRaw C) C.U := by
  have h := (contDiffOn_cobordismFixedBoundary_linearCoefficients C).continuousOn
  exact (continuousOn_const.add (h.fst.clm_comp continuousOn_const)).add (h.snd.clm_comp continuousOn_const)

def centreBounded : Point →ᵇ (Jet →L[ℝ] E) :=
  boundedOpenComposition (centreRaw C) C.U (centreRaw_continuous C) C.background

/-- The selected nonlinear section's exact centre symbol, not a respecified
operator on an isomorphic domain. -/
def centreSymbol : Lp (Jet →L[ℝ] E) ∞ ν :=
  BoundedContinuousFunction.toLpTop ν ℝ (centreBounded C)

/-- Each slot uses the actual nonlinear section at its actual centre. -/
theorem centreSymbol_ae : ∀ᵐ z ∂ν, ∀ q : Jet,
    C.centreSymbol z q = q.2.1 + C.principal (C.background z, 0) q.2.2 +
      fderiv ℝ (fun v : E ↦ C.zerothResidual (C.background z, v)) 0 q.1 := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) (centreBounded C)] with z hz
  intro q
  change (centreSymbol C : Point → (Jet →L[ℝ] E)) z = centreBounded C z at hz
  rw [hz, centreBounded, boundedOpenComposition_apply _ _ _ C.background_mem z,
    centreRaw, stripCRJetCoefficient_apply]

/-- The realized derivative uses exactly that symbol. -/
theorem linearization_eq_centreSymbol : C.linearization = stripJetOperator δ planes 4 C.centreSymbol := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  have hLin := C.S.spatialLinearization_ae C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth C.background_mem x
  filter_upwards [hLin, stripJetOperator_ae δ planes 4 C.centreSymbol x, C.centreSymbol_ae] with z h₀ h₁ h₂
  change C.linearization x z = _ at h₀
  rw [h₀, h₁, h₂]

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
