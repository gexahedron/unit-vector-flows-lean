module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEndInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol

/-!
# Uniform bounds on the exact nonlinear-section coefficients

The literal coefficient readout has bounded compact background closure.
Together with the measured two end rates, this gives global exponential
control of the value coefficient and uniform boundedness of the principal.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2
open Floer.V4 (stripTransportMidpoint)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "mid" => stripTransportMidpoint
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot

private theorem fixedBoundary_uniform_exp_of_twoEnds {V : Type} [NormedAddCommGroup V]
    (S : Point → V) {r : ℝ} (hr : 0 ≤ r) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ z ∈ openStrip, ‖S z‖ ≤ B)
    (hEnd : ∀ b : Bool, ∃ D > (0 : ℝ), ∀ᶠ s in tail b, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖S (s,t)‖ ≤ D * Real.exp (-r * |s|)) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ C * Real.exp (-r * |z.1|) := by
  obtain ⟨C₀, hC₀, h₀⟩ := hEnd false
  obtain ⟨C₁, hC₁, h₁⟩ := hEnd true
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 h₀
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 h₁
  let R := max |s₀| |s₁|
  let C := max (max C₀ C₁) (B * Real.exp (r * R))
  refine ⟨C, hC₀.le.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro z hz
  by_cases hl : z.1 ≤ s₀
  · exact (hs₀ z.1 hl z.2 hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))
  by_cases hh : s₁ ≤ z.1
  · exact (hs₁ z.1 hh z.2 hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_nonneg _))
  have hs : |z.1| ≤ R := by
    apply abs_le.mpr
    constructor
    · have h₀R : -R ≤ s₀ := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
      exact h₀R.trans (le_of_lt (lt_of_not_ge hl))
    · have h₁R : s₁ ≤ R := (le_abs_self _).trans (le_max_right _ _)
      exact (le_of_lt (lt_of_not_ge hh)).trans h₁R
  refine (hBound z hz).trans ?_
  calc
    B = B * Real.exp 0 := by rw [Real.exp_zero, mul_one]
    _ ≤ B * Real.exp (r * R + -r * |z.1|) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hs hr])) hB
    _ = (B * Real.exp (r * R)) * Real.exp (-r * |z.1|) := by rw [Real.exp_add, mul_assoc]
    _ ≤ C * Real.exp (-r * |z.1|) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Endo" => (E →L[ℝ] E)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local instance : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

/-- Uniform and global estimates for the actual native coefficient slots,
not replacements defined on another strip domain. -/
theorem exists_cobordismFixedBoundary_globalCoefficientBounds
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) {r : ℝ} (hr : 0 < r)
    (hFace : ∀ b t, u (side b,t) = u (side b,mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|))) :
    let J (z : Point) := C.principal (C.background z, 0)
    let S (z : Point) := fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background z, x)) 0
    (∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J z‖ ≤ L) ∧
      ContinuousOn S openStrip ∧ (∃ B ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ B * Real.exp (-r * |z.1|)) := by
  let K := closure (range C.background)
  let G (q : Jets) : Endo × Endo :=
    (C.principal (q, 0), fderiv ℝ (fun x : E ↦ C.zerothResidual (q, x)) 0)
  have hK : IsCompact K := C.background.isBounded_range.isCompact_closure
  have hKU : K ⊆ C.U := C.background_mem
  have hG : ContDiffOn ℝ ∞ G C.U := contDiffOn_cobordismFixedBoundary_linearCoefficients C
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKU)
  have hBound (z : Point) : ‖G (C.background z)‖ ≤ max L 0 :=
    (hL _ (subset_closure (mem_range_self z))).trans (le_max_left _ _)
  have hS : ContinuousOn (fun z ↦ (G (C.background z)).2) openStrip :=
    (hG.continuousOn.comp C.background.continuous.continuousOn
      (fun z _ ↦ hKU (subset_closure (mem_range_self z)))).snd
  refine ⟨⟨max L 0, le_max_right _ _, fun z _ ↦ (norm_prod_le_iff.1 (hBound z)).1⟩, hS, ?_⟩
  apply fixedBoundary_uniform_exp_of_twoEnds _ hr.le (le_max_right L 0)
    (fun z _ ↦ (norm_prod_le_iff.1 (hBound z)).2)
  intro b
  obtain ⟨D, hD, hEnd⟩ := exists_cobordismFixedBoundary_actualCoefficients_exp_limit C hu b hr
    (hFace b) (hRead b) (hF b)
  exact ⟨D, hD, hEnd.mono (fun _ hz t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hz t ht))⟩

/-- The measured true limiting time path is uniformly bounded in the original
frame. This is the upper-level coefficient required by the literal model. -/
theorem cobordismFixedBoundary_endPrincipal_continuous_bounded
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (positive : Bool)
    (hFace : ∀ t, u (side positive,t) = u (side positive,mid))
    (hF : ∀ t, F.matrix (side positive,t) = F.matrix (side positive,mid)) :
    let J (z : Point) := C.principal (cobordismFixedBoundary_limitBackground i u F positive z.2, 0)
    ContinuousOn J openStrip ∧ ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J z‖ ≤ L := by
  let J := fun t ↦ (cobordismFixedBoundary_timeEndComplex A F positive t).toLinearMap.toContinuousLinearMap
  let J' := fun t ↦ C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0)
  have hEq : EqOn J J' Width := fun t ht ↦
    cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal C positive hFace hF t ht
  have hCJ : ContinuousOn J' Width := (contDiffOn_cobordismFixedBoundary_timeEndComplex C positive hFace hF).continuousOn.congr hEq.symm
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hCJ
  refine ⟨hCJ.comp continuous_snd.continuousOn (fun _ hz ↦ Ioo_subset_Icc_self hz),
    max L 0, le_max_right _ _, fun z hz ↦ (hL z.2 (Ioo_subset_Icc_self hz)).trans (le_max_left _ _)⟩

end JainFirst.Pairwise
