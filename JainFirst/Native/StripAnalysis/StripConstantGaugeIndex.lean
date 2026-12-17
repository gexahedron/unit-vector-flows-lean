module

public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
public import JainFirst.Native.StripAnalysis.TransverseModel
public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.StripAnalysis.FibreDefect

/-!
# Constant-principal index invariance under a decaying frame change

The whole frame acts on both the source and target completed carriers. With
zero zeroth order at both sides, decay of its first derivative alone gives the
compact CR defect.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae stripPrincipalJet
  stripOpen_ae memLp_top_stripFibreJetField_of_bound)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Coefficient" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def constantPrincipalSymbol (J : Endomorphism) : Lp Coefficient ∞ μStrip :=
  (memLp_top_const (stripPrincipalJet J)).toLp (fun _ ↦ stripPrincipalJet J)

omit [FiniteDimensional ℝ V] in
private theorem constantPrincipalSymbol_ae (J : Endomorphism) :
    ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      constantPrincipalSymbol J z q = q.2.1 + J q.2.2 + (0 : Point → Endomorphism) z q.1 := by
  filter_upwards [(memLp_top_const (μ := μStrip) (stripPrincipalJet J)).coeFn_toLp] with z hz
  intro q
  change constantPrincipalSymbol J z = _ at hz
  rw [hz]
  simp only [Pi.zero_apply, zero_apply, add_zero]
  rfl

omit [FiniteDimensional ℝ V] in
private theorem stripConstantPrincipal_eq_jetOperator (J : Endomorphism) (δ : ℝ) (P : Planes) :
    stripConstantPrincipal J δ P 4 = stripJetOperator δ P 4 (constantPrincipalSymbol J) := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripConstantPrincipal_ae J δ P 4 x,
    stripJetOperator_ae δ P 4 (constantPrincipalSymbol J) x, constantPrincipalSymbol_ae J]
    with z hA hB hC
  rw [hA, hB, hC]
  simp

private def stripFibreMap_of_bound (P Q : Planes)
    (A : Point → Endomorphism) (hA : ContDiff ℝ ∞ A) (M : ℝ)
    (hM : ∀ z ∈ Floer.openStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M)
    (hMap : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s)) : StripFibreMap P Q where
  toFun := A
  smooth := hA.contDiffOn
  jetBound := memLp_top_stripFibreJetField_of_bound A
    (hA.of_le (by simp)).contDiffOn M hM
  valueBound := memLp_top_of_bound hA.continuous.aestronglyMeasurable M <| by
    filter_upwards [stripOpen_ae] with z hz
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A z))).trans (hM z hz)
  mapsPlanes := hMap

/-- The native constant-principal index is unchanged by an exact complex-linear
gauge with bounded value and first jet and exponentially decaying derivative. -/
theorem fredholm_index_stripConstantPrincipal_of_decayingGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Planes) (J : Endomorphism)
    (A B : Point → Endomorphism) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAB : ∀ z ∈ Floer.openStrip, ∀ x, A z (B z x) = x)
    (hBA : ∀ z ∈ Floer.openStrip, ∀ x, B z (A z x) = x)
    (hJ : ∀ z ∈ Floer.openStrip, ∀ v, J (A z v) = A z (J v))
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (hQ : ∀ s, MapsTo (B (s, 0)) (Q false s) (P false s) ∧
      MapsTo (B (s, 1)) (Q true s) (P true s))
    (M N : ℝ)
    (hM : ∀ z ∈ Floer.openStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M)
    (hN : ∀ z ∈ Floer.openStrip, ‖B z‖ + ‖fderiv ℝ B z‖ ≤ N)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hTail : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hFred : (stripConstantPrincipal J δ P 4).IsFredholm) :
    (stripConstantPrincipal J δ Q 4).IsFredholm ∧
      (stripConstantPrincipal J δ Q 4).index = (stripConstantPrincipal J δ P 4).index := by
  let A₀ := stripFibreMap_of_bound P Q A hA M hM hP
  let B₀ := stripFibreMap_of_bound Q P B hB N hN hQ
  let R := stripFibreCRCorrection A (fun _ ↦ J) 0 0
  have hR : R = fun z ↦ fderiv ℝ A z (1, 0) + J.comp (fderiv ℝ A z (0, 1)) := by
    funext z
    simp only [R, stripFibreCRCorrection, Pi.zero_apply, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, sub_self, zero_add]
  have hL (z : Point) : ‖R z‖ ≤ (1 + ‖J‖) * ‖fderiv ℝ A z‖ := by
    rw [hR]
    let D := fderiv ℝ A z
    have hs := D.le_opNorm (1, 0)
    have ht := D.le_opNorm (0, 1)
    rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by norm_num [Prod.norm_def], mul_one] at hs
    rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by norm_num [Prod.norm_def], mul_one] at ht
    refine (norm_add_le _ _).trans ?_
    have hDt := (J.opNorm_comp_le (D (0, 1))).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg J))
    simpa only [add_mul, one_mul] using add_le_add hs hDt
  have hRb : MemLp R ∞ μStrip := by
    have hRd : Continuous R := by
      rw [hR]
      have hD := hA.continuous_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)
      exact (hD.clm_apply continuous_const).add (continuous_const.clm_comp (hD.clm_apply continuous_const))
    refine memLp_top_of_bound hRd.aestronglyMeasurable ((1 + ‖J‖) * M) ?_
    filter_upwards [stripOpen_ae] with z hz
    exact (hL z).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hM z hz)) (by positivity))
  have hDecay : ∀ᵐ z ∂μStrip, ‖R z‖ ≤ ((1 + ‖J‖) * C) * Real.exp (-κ * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    exact (hL z).trans (by rw [mul_assoc]; gcongr; exact hTail z hz)
  rw [stripConstantPrincipal_eq_jetOperator] at hFred ⊢
  rw [stripConstantPrincipal_eq_jetOperator]
  exact fredholm_index_stripJetOperator_of_fibreGauge
    δ hδ P Q (p := (4 : ℝ≥0)) (by norm_num) A₀ B₀
    (stripOpen_ae.mono hBA) (stripOpen_ae.mono hAB)
    (fun _ ↦ J) (fun _ ↦ J) 0 0 (constantPrincipalSymbol J) (constantPrincipalSymbol J)
    (constantPrincipalSymbol_ae J) (constantPrincipalSymbol_ae J) (stripOpen_ae.mono hJ)
    hRb (by positivity) hκ hDecay hFred

end JainFirst.Native.StripAnalysis

