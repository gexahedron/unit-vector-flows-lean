module

public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
public import JainFirst.Unconditional.Polygon.Close.SliceValueClose
import all Mathlib.MeasureTheory.Function.LpSpace.Basic

public noncomputable section
open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology
namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.StripGluing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Reverse of the retained preglue residual readout. The actual offset need not vanish. -/
theorem retainedEquation_eq_zero_of_actualStrip
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
    {P : Bool → ℝ → Submodule ℝ E} (U : SpatialStripTube I (M := M) δ P)
    (E₀ : StripW1p δ P 4 → StripLp (E := E) 4)
    (J : Point → E → E →L[ℝ] E) (Z : Point → E → E)
    (hEq : ∀ x ∈ U.region, E₀ x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + J z (U.fullBoundedValue x z) (x.val z).2.2 +
      Real.exp (δ*|z.1|) • Z z (U.fullBoundedValue x z))
    (hGeo : ∀ z ∈ openStrip, ∀ v ∈ ball (0:E) U.radius,
      J z v = U.pairPrincipalInFrame A z v ∧ Z z v = U.pairZerothResidualInFrame A z v)
    (hδ : 0 ≤ δ) {L₀ L₁ : Set M} {a b : HamiltonianChord A L₀ L₁}
    (w : Strip A a b) (x : StripW1p δ P 4) (hx : x ∈ U.region)
    (hMap : U.map x = w.map)
    (hξ : ContDiffOn ℝ ∞ (U.fullBoundedValue x : Point → E) closedStrip) : E₀ x = 0 := by
  let ξ : Point → E := U.fullBoundedValue x
  have hCore := U.mem_core_of_fullBoundedValue_contDiffOn hδ hx hξ
  have hRaw := U.fullBoundedValue_rawJet_of_contDiffOn hδ x hξ
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hEq x hx,hRaw,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hE hRawz hz
  have hv : ξ z ∈ ball (0:E) U.radius := by
    change U.fullBoundedValue x z ∈ _
    rw [U.fullBoundedValue_apply]
    exact U.value_ball hx _
  have he : stripResidual A (U.map x) z = 0 := by
    rw [hMap]
    exact w.equation z hz
  have hp := U.frame_stripResidual_eq_pairCoefficients A hCore ξ hξ hRaw hz
  rw [he,_root_.map_zero,← (hGeo z hz _ hv).1,← (hGeo z hz _ hv).2] at hp
  rw [hRawz] at hE
  simp only [stripJet,Prod.smul_mk] at hE
  rw [map_smul,← smul_add,← smul_add,← hp,smul_zero] at hE
  exact hE

/-- The forward weighted-ball uniqueness also applies to every regional phase-zero raw zero with sufficiently small physical values. -/
theorem retainedEquation_identifies_valueSmall_sliceZero
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E} (U : SpatialStripTube I (M := M) δ P)
    (f : StripW1p δ P 4 → StripLp (E := E) 4)
    (D : StripW1p δ P 4 →L[ℝ] StripLp (E := E) 4)
    (Λ : StripW1p δ P 4 →L[ℝ] (ℝ × ℝ))
    (Q : StripLp (E := E) 4 →L[ℝ] StripW1p δ P 4)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ _) (hRange : Q.range = Λ.ker)
    {Mnorm K rad r : ℝ} (hM : 0 ≤ Mnorm) (hK : 0 ≤ K) (hQnorm : ‖Q‖ ≤ Mnorm)
    (off : StripLp (E := E) 4) (hf₀ : f 0 = off)
    (hDefect : 2*Mnorm*‖off‖ ≤ rad)
    {x : StripW1p δ P 4}
    (hUnique : ∀ y ∈ closedBall 0 rad, Λ y = 0 → f y = 0 → y = x)
    (hRem : ∀ y ∈ U.region, ‖U.fullBoundedValue y‖ ≤ r →
      ‖remainder f D y‖ ≤ (2*K)*‖U.fullBoundedValue y‖*‖y‖)
    (hSmall : 4*Mnorm*K*r ≤ 1) (y : StripW1p δ P 4) (hy : y ∈ U.region)
    (hyPhase : Λ y = 0) (hyZero : f y = 0) (hyVal : ‖U.fullBoundedValue y‖ ≤ r) :
    ‖y‖ ≤ 2*Mnorm*‖off‖ ∧ y = x := by
  have hQy : y ∈ Q.range := by
    rw [hRange]
    exact hyPhase
  have hAbs : 2*Mnorm*(2*K)*‖U.fullBoundedValue y‖ ≤ 1 := by
    have hb := mul_le_mul_of_nonneg_left hyVal (show 0 ≤ 4*Mnorm*K by positivity)
    calc
      _ = (4*Mnorm*K)*‖U.fullBoundedValue y‖ := by ring
      _ ≤ (4*Mnorm*K)*r := hb
      _ ≤ 1 := hSmall
  have hn := JainFirst.Unconditional.Polygon.Close.norm_le_of_zero_mem_range f D Q hQ hM hQnorm
    hQy hyZero (hRem y hy hyVal) hAbs
  rw [hf₀] at hn
  exact ⟨hn,hUnique y (mem_closedBall_zero_iff.mpr (hn.trans hDefect)) hyPhase hyZero⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retainedEquation_eq_zero_of_actualStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retainedEquation_eq_zero_of_actualStrip

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retainedEquation_identifies_valueSmall_sliceZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retainedEquation_identifies_valueSmall_sliceZero
