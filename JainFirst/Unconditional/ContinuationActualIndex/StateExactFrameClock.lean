module
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData

/-! Recover the held-parameter principal from the original inverse tube
frame and the genuine compact source clock. No concrete product of
feature types is needed to use the original section's native law. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2700000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Endo" => E →L[ℝ] E

/-- The exact same selected C uses the native held interior coefficients.
Equality with a continuous closed-width model then includes the original
boundary by the actual dense interior, not a new boundary chart. -/
theorem ContinuationSectionCoefficients.statePrincipal_eq_exactFrameAndClock
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (J : Point → Endo) (hJ : ContinuousOn J closedStrip)
    (x : Point → M) (e : Point → E ≃L[ℝ] E) (τ : Point → Point)
    (hx : ∀ z ∈ openStrip, S.tube (z,0) = x z)
    (he : ∀ z ∈ openStrip,
      (show E ≃L[ℝ] E from (S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm) = e z)
    (hτ : ∀ z ∈ openStrip,
      D₀.complexStructure.tangentEndomorphism (τ z,x z) =
        (family.data a₀).complexStructure.tangentEndomorphism (z,x z))
    (hFrame : ∀ z ∈ openStrip, ∀ w, J z w =
      (e z).symm (D₀.complexStructure.tangentEndomorphism (τ z,x z) (e z w))) :
    EqOn C.statePrincipal J closedStrip := by
  have hO : EqOn C.statePrincipal J openStrip := by
    intro z hz
    let h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    have hNative := C.principal_native a₀ z hz 0 h₀
    change C.principal (a₀,C.background z,0) = J z
    rw [hNative]
    apply ContinuousLinearMap.ext
    intro w
    simp only [SpatialStripTube.continuationPrincipalInFrame,dite_eq_left h₀]
    let m : E ≃L[ℝ] E := S.tube_frame z 0 h₀
    have hm : m.symm = e z := he z hz
    have hm' : m = (e z).symm := by rw [← hm,ContinuousLinearEquiv.symm_symm]
    change m ((family.data a₀).complexStructure.tangentEndomorphism
      (z,S.tube (z,0)) (m.symm w)) = J z w
    rw [hm,hx z hz,← hτ z hz,hm',hFrame z hz]
  have hd : closedStrip ⊆ closure openStrip := by
    have h₀ : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
    have h₁ : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [closedStrip]
    rw [h₀,closure_prod_eq,closure_univ,closure_Ioo zero_ne_one,h₁]
  exact hO.of_subset_closure C.statePrincipal_smooth.continuousOn hJ
    (fun _ h ↦ Ioo_subset_Icc_self h) hd

/-- The same actual zeroth residual on the original displacement
ball identifies the original state potential, even when the physical
coefficient atlas is packaged in a different background type. -/
theorem ContinuationSectionCoefficients.statePotential_eq_derivative_of_sameOriginalNative
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (F : Point → E → E)
    (hF : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      F z x = S.continuationZerothResidualInFrame (family.data a₀) z x)
    (hFs : ContinuousOn (fun z ↦ fderiv ℝ (F z) 0) closedStrip) :
    EqOn C.statePotential (fun z ↦ fderiv ℝ (F z) 0) closedStrip := by
  have hO : EqOn C.statePotential (fun z ↦ fderiv ℝ (F z) 0) openStrip := by
    intro z hz
    change fderiv ℝ (fun x ↦ C.zeroth (a₀,C.background z,x)) 0 = _
    apply Filter.EventuallyEq.fderiv_eq
    have h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    filter_upwards [isOpen_ball.mem_nhds h₀] with x hx
    exact (C.zeroth_native a₀ z hz x hx).trans (hF z hz x hx).symm
  have hd : closedStrip ⊆ closure openStrip := by
    have h₀ : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
    have h₁ : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [closedStrip]
    rw [h₀,closure_prod_eq,closure_univ,closure_Ioo zero_ne_one,h₁]
  exact hO.of_subset_closure C.statePotential_smooth.continuousOn hFs
    (fun _ h ↦ Ioo_subset_Icc_self h) hd

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.statePotential_eq_derivative_of_sameOriginalNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.statePotential_eq_derivative_of_sameOriginalNative

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.statePrincipal_eq_exactFrameAndClock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.statePrincipal_eq_exactFrameAndClock

end JainFirst.Pairwise.NativeSelectedContinuationFredholm

