module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Pairwise.CobordismFixedBoundaryEndWeightTransport
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights
import all JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights
import all JainFirst.Native.BlockF2WeightGauge

/-! Transport the retained physical middle inverse to the same Darboux
chart, trace carrier, and smooth weight used by the splice. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance cylindricalSpliceFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


section DarbouxMiddle

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M}

private theorem smoothSplice_isInvertible_of_weighted
    (P : Bool → ℝ → Submodule ℝ V) (N : Lp (Symbol V) ∞ ν) (δ : ℝ)
    (hLong : ∀ᵐ z ∂ν, ∀ v : V, N z (0, v, 0) = v)
    (hInv : (stripJetOperator δ P 4 N).IsInvertible) :
    (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible := by
  let G := stripWeightGauge δ 0 P 4
  let T := stripWeightTargetGauge (V := V) δ 4
  have hG := stripJetOperator_smoothWeightSplice_gauge P 4 N δ hLong
  obtain ⟨D, hD⟩ := hInv
  refine ⟨G.symm.trans (D.trans T), ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  have h := DFunLike.congr_fun hG (G.symm y)
  have he := DFunLike.congr_fun hD (G.symm y)
  change stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ) (G (G.symm y)) =
    T (stripJetOperator δ P 4 N (G.symm y)) at h
  change T (D (G.symm y)) = stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ) y
  rw [G.apply_symm_apply] at h
  exact (congrArg T he).trans h.symm

omit [FiniteDimensional ℝ E] in
private theorem darbouxEndComplex_apply_partialChartFrame (A : StripData form)
    (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hx : x ∈ ψ.source) (hOrigin : ψ x = 0) (t : ℝ) (v : E) :
    let e : E ≃L[ℝ] V := partialChartFrame ψ x hx
    cobordismFixedBoundary_endComplex A ψ (t, 0) (e v) =
      e (cobordismFixedBoundary_physicalEndpointComplex A x t v) := by
  let e : E ≃L[ℝ] V := partialChartFrame ψ x hx
  have he (ξ : TangentSpace I x) : e ξ = mfderiv I 𝓘(ℝ, V) ψ x ξ :=
    DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx) ξ
  have hJ : cobordismFixedBoundary_physicalEndpointComplex A x t v = A.complexStructure.tangentEndomorphism (t, x) v :=
    fixedBoundaryPhysicalEnd_complex_apply A x t v
  change cobordismFixedBoundary_endComplex A ψ (t, 0) (e v) = e (cobordismFixedBoundary_physicalEndpointComplex A x t v)
  simp only [hJ, he]
  simpa only [hOrigin] using cobordismFixedBoundary_endComplex_derivative (A := A) ψ t hx v

omit [FiniteDimensional ℝ E] in
/-- Apply the inverse retained by the original joint cap at its already
selected weight. The conclusion is on the *supplied* middle splice symbol
and boundary planes (not on a different choice of coefficients or traces).
The only fibre change is the derivative of the actual Darboux chart. -/
theorem exists_cylindricalSpliceMiddleRightInverse_physical (A : StripData form)
    (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hx : x ∈ ψ.source) (hOrigin : ψ x = 0)
    (P : Bool → Submodule ℝ E) (B : Bool → Submodule ℝ V)
    (hTrace : ∀ b, B b = (P b).map (partialChartFrame ψ x hx).toLinearMap)
    (δ : ℝ) (S : Lp (Symbol E) ∞ ν)
    (hS : ∀ᵐ z ∂ν, ∀ v : Jet E, S z v = v.2.1 + cobordismFixedBoundary_physicalEndpointComplex A x z.2 v.2.2)
    (hInv : (stripJetOperator δ (fun b _ ↦ P b) 4 S).IsInvertible)
    (middle : Lp (Symbol V) ∞ ν)
    (hMiddle : ∀ᵐ z ∂ν, ∀ v : Jet V, middle z v =
      v.2.1 + cobordismFixedBoundary_endComplex A ψ (z.2, 0) v.2.2 -
        stripWeightLogDerivative δ z.1 • v.1) :
    ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p 0 (fun b _ ↦ B b) 4,
      (stripJetOperator 0 (fun b _ ↦ B b) 4 middle).comp Q = ContinuousLinearMap.id ℝ _ := by
  let e : E ≃L[ℝ] V := partialChartFrame ψ x hx
  let N := cobordismFixedBoundary_endWeightSymbolTransport e S
  let Qb : Bool → ℝ → Submodule ℝ V := fun b _ ↦ B b
  have hN : ∀ᵐ z ∂ν, ∀ v : Jet V,
      N z v = v.2.1 + cobordismFixedBoundary_endComplex A ψ (z.2, 0) v.2.2 := by
    filter_upwards [hS, cobordismFixedBoundary_endWeightSymbolTransport_ae e S] with z hPhys hMap
    intro v
    have h := hMap (e.symm v.1, e.symm v.2.1, e.symm v.2.2)
    change N z (e (e.symm v.1), e (e.symm v.2.1), e (e.symm v.2.2)) =
      e (S z (e.symm v.1, e.symm v.2.1, e.symm v.2.2)) at h
    simp only [e.apply_symm_apply] at h
    have hJ := darbouxEndComplex_apply_partialChartFrame A x ψ hx hOrigin z.2 (e.symm v.2.2)
    change cobordismFixedBoundary_endComplex A ψ (z.2, 0) (e (e.symm v.2.2)) =
      e (cobordismFixedBoundary_physicalEndpointComplex A x z.2 (e.symm v.2.2)) at hJ
    rw [e.apply_symm_apply] at hJ
    rw [h, hPhys, map_add, e.apply_symm_apply, ← hJ]
  have hQ : (fun b (_ : ℝ) ↦ (P b).map e.toLinearMap) = Qb := by
    funext b s
    exact (hTrace b).symm
  have hNInv : (stripJetOperator δ Qb 4 N).IsInvertible := by
    rw [← hQ]
    exact (cobordismFixedBoundary_endWeightTransport_isInvertible e (fun b _ ↦ P b) S δ).2 hInv
  have hLong : ∀ᵐ z ∂ν, ∀ v : V, N z (0, v, 0) = v := by
    filter_upwards [hN] with z hz v
    simp only [hz, map_zero, add_zero]
  have hMiddleEq : middle = stripSmoothWeightSpliceSymbol N δ := by
    apply Lp.ext
    filter_upwards [hMiddle, stripSmoothWeightSpliceSymbol_ae N δ, hN] with z hm hs hn
    exact ContinuousLinearMap.ext fun v ↦ by rw [hm, hs, hn]
  have hMiddleInv : (stripJetOperator 0 Qb 4 middle).IsInvertible := by
    rw [hMiddleEq]
    exact smoothSplice_isInvertible_of_weighted Qb N δ hLong hNInv
  obtain ⟨D, hD⟩ := hMiddleInv
  refine ⟨D.symm.toContinuousLinearMap, ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  change stripJetOperator 0 Qb 4 middle (D.symm y) = y
  rw [← hD]
  exact D.apply_symm_apply y

end DarbouxMiddle

end JainFirst.Pairwise


/-- info: 'JainFirst.Pairwise.exists_cylindricalSpliceMiddleRightInverse_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_cylindricalSpliceMiddleRightInverse_physical
