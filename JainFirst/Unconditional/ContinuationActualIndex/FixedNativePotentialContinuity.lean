module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeFrozenDisplacementSlot
public import JainFirst.Analysis.RelativeCoefficientSubtract
public import JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Analysis.LocalHadamardFactor

/-! Continuity of the actual physical displacement coefficient, using the
same bounded first-jet background as the frozen native symbol. -/

@[expose] public noncomputable section

open Function Metric Set
open scoped BoundedContinuousFunction ContDiff

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {E X A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Point" => ℝ × ℝ
local notation "Jet" => X × (Point →L[ℝ] X)
local notation "Endo" => E →L[ℝ] E

/-- Evaluate the actual Hadamard factor at the same fixed background and zero
displacement. It is a continuous representative and agrees pointwise on the
closed strip with the exact frozen displacement slot of the native pair. -/
theorem nativeContinuationJetCoefficientPair_fixedPotential_readback
    (q : X × E → A) (clock : X → Point)
    (hq : ContDiff ℝ ∞ q) (hCl : ContDiff ℝ ∞ clock)
    {O : Set A} (hO : IsOpen O)
    (J : Point × A → A →L[ℝ] A) (V : (HilbertParameters × Point) × A → A)
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O)) (hV : ContDiffOn ℝ ∞ V (univ ×ˢ O))
    (tag : HilbertParameters) (χ : Point → X) (bg : Point →ᵇ Jet)
    {U : Set Jet} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hBg : bg ∈ boundedCompositionDomain U)
    (hBgJet : ∀ z ∈ Floer.closedStrip, bg z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (hDom : U ×ˢ ball (0 : E) r ⊆ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q O) :
    let F (p : Jet × E) := zeroth q clock J V (tag, p)
    let B (z : Point) := fiberHadamardFactor F (bg z, (0 : E))
    let N (z : Point) := nativeContinuationJetCoefficientPair q clock J V
      (tag, (χ z, fderivWithin ℝ χ Floer.closedStrip z), (0 : E))
    Continuous B ∧ EqOn (fun z ↦ (N z).2) B Floer.closedStrip ∧
      ContinuousOn (fun z ↦ (N z).2) Floer.closedStrip := by
  dsimp only
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let F (p : Jet × E) := zeroth q clock J V (tag, p)
  let β (z : Point) : Jet := (χ z, fderivWithin ℝ χ Floer.closedStrip z)
  let N (z : Point) := nativeContinuationJetCoefficientPair q clock J V (tag, β z, (0 : E))
  let B (z : Point) : Endo := fiberHadamardFactor F (bg z, (0 : E))
  have hZ : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) r) :=
    (contDiffOn_coeff_freeze tag (contDiffOn_coefficients q clock hq hCl hJ hV).2).mono hDom
  have hAtZero (z : Point) : (bg z, (0 : E)) ∈ U ×ˢ ball (0 : E) r :=
    ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self hr⟩
  have hFactor := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : E) r)
    (mem_ball_self hr) hZ
  have hB : Continuous B :=
    hFactor.continuousOn.comp_continuous (bg.continuous.prodMk continuous_const) hAtZero
  have hPair : EqOn (fun z ↦ (N z).2) B Floer.closedStrip := by
    intro z hz
    have hβ : (β z, (0 : E)) ∈ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q O := by
      rw [← show bg z = β z from hBgJet z hz]
      exact hDom (hAtZero z)
    change (nativeContinuationJetCoefficientPair q clock J V (tag, β z, (0 : E))).2 = B z
    rw [nativeContinuationJetCoefficientPair_frozenDisplacementDerivative
      q clock hq hCl hO J V hJ hV tag (β z) hβ]
    change fderiv ℝ (fun x : E ↦ zeroth q clock J V (tag, β z, x)) 0 =
      fiberHadamardFactor F (bg z, 0)
    rw [fiberHadamardFactor_zero, show bg z = β z from hBgJet z hz]
  exact ⟨hB, hPair, hB.continuousOn.congr (fun z hz ↦ hPair hz)⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.nativeContinuationJetCoefficientPair_fixedPotential_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeContinuationJetCoefficientPair_fixedPotential_readback

end JainFirst.Unconditional.ContinuationActualIndex
