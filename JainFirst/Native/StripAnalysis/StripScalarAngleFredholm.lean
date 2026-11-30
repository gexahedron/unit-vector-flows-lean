module

public import JainFirst.Native.StripAnalysis.StripRealBoundaryModes
public import JainFirst.Native.StripAnalysis.ConstantPrincipalFredholm
import all JainFirst.Native.BlockF2FibreTransport

/-! Fredholmness for an actual rotating scalar boundary condition with transverse fixed ends. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae stripPrincipalJet)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (ℂ →L[ℝ] ℂ)
local notation "J" => scalarStripComplexStructure
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The generator of the upper trace line at angle parameter `θ`. -/
@[expose] def scalarStripAngleVector (θ : ℝ) : ℂ := Complex.exp ((-θ : ℝ) * Complex.I)

theorem contDiff_scalarStripAngleVector : ContDiff ℝ ∞ scalarStripAngleVector :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_neg).mul contDiff_const)

/-- The lower trace is real and the upper trace rotates by `-q(s)`. -/
@[expose] def scalarStripAngledPlanes (q : ℝ → ℝ) (side : Bool) (s : ℝ) : Submodule ℝ ℂ :=
  if side then Submodule.span ℝ {scalarStripAngleVector (q s)} else scalarStripRealLine

@[simp] theorem scalarStripAngledPlanes_false (q : ℝ → ℝ) (s : ℝ) :
    scalarStripAngledPlanes q false s = scalarStripRealLine := rfl

@[simp] theorem scalarStripAngledPlanes_true (q : ℝ → ℝ) (s : ℝ) :
    scalarStripAngledPlanes q true s = Submodule.span ℝ {scalarStripAngleVector (q s)} := rfl

theorem isLagrangian_scalarStripAngledPlanes (q : ℝ → ℝ) (side : Bool) (s : ℝ) :
    stdComplexSymplecticForm.IsLagrangian (scalarStripAngledPlanes q side s) := by
  apply isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one
  cases side
  · exact finrank_span_singleton (one_ne_zero : (1 : ℂ) ≠ 0)
  · exact finrank_span_singleton (Complex.exp_ne_zero _)

theorem disjoint_scalarStripAngleLine {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Disjoint scalarStripRealLine (Submodule.span ℝ {scalarStripAngleVector θ}) := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
  have hii := mem_scalarStripRealLine.mp hv
  rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    scalarStripAngleVector, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at hii
  have hzero : a = 0 := (mul_eq_zero.mp hii).resolve_right (neg_ne_zero.mpr hθ)
  simp [hzero]

/-- The compatible model on a transverse constant angled end. -/
@[expose] def scalarStripAngleModel (θ : ℝ) (hθ : Real.sin θ ≠ 0) : StripTransverseModel ℂ where
  form := stdComplexSymplecticForm
  complexStructure := AlmostComplexStructure.ofComplexModule ℂ
  lowerPlane := scalarStripRealLine
  upperPlane := Submodule.span ℝ {scalarStripAngleVector θ}
  compatible := stdComplexSymplecticForm_compatible
  lowerLagrangian := isLagrangian_scalarStripAngledPlanes (fun _ ↦ θ) false 0
  upperLagrangian := isLagrangian_scalarStripAngledPlanes (fun _ ↦ θ) true 0
  transverse := disjoint_scalarStripAngleLine hθ

private def scalarStripAngleConstantFrame (q : ℝ → ℝ) (θ : ℝ) (hθ : Real.sin θ ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hq : ∀ s ∈ I, q s = θ) :
    StripTransverseLocalFrame (scalarStripAngledPlanes q) (fun _ ↦ J) 1 where
  model := scalarStripAngleModel θ hθ
  region := Prod.fst ⁻¹' I
  regionOpen := hI.preimage continuous_fst
  intoModel := fun _ ↦ ContinuousLinearMap.id ℝ ℂ
  outOfModel := fun _ ↦ ContinuousLinearMap.id ℝ ℂ
  intoSmooth := contDiffOn_const
  outSmooth := contDiffOn_const
  inverse := fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  principal := fun _ _ _ ↦ rfl
  intoPlanes := by
    intro s
    constructor
    · intro _ v hv
      exact hv
    · intro hs v hv
      change s ∈ I at hs
      change v ∈ Submodule.span ℝ {scalarStripAngleVector θ}
      change v ∈ scalarStripAngledPlanes q true s at hv
      rwa [scalarStripAngledPlanes_true, hq s hs] at hv
  outPlanes := by
    intro s
    constructor
    · intro _ v hv
      exact hv
    · intro hs v hv
      change s ∈ I at hs
      change v ∈ scalarStripAngledPlanes q true s
      rw [scalarStripAngledPlanes_true, hq s hs]
      exact hv
  bounded := ⟨‖ContinuousLinearMap.id ℝ ℂ‖, norm_nonneg _, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  jetDecay := ⟨0, le_rfl, by
    intro z hz
    simp only [fderiv_const_apply, zero_mul]
    have hzero : ‖(0 : Point →L[ℝ] Endomorphism)‖ = 0 := ContinuousLinearMap.opNorm_zero
    exact ⟨hzero.le, hzero.le⟩⟩

/-- The constant principal symbol as a multiplier on the literal weighted raw jets. -/
def scalarStripPrincipalSymbol : Lp (ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ ν :=
  (memLp_top_const (stripPrincipalJet J)).toLp (fun _ ↦ stripPrincipalJet J)

theorem scalarStripPrincipalSymbol_ae : ∀ᵐ z ∂ν, ∀ q : ℂ × ℂ × ℂ,
    scalarStripPrincipalSymbol z q = q.2.1 + J q.2.2 := by
  filter_upwards [(memLp_top_const (μ := ν) (stripPrincipalJet J)).coeFn_toLp] with z hz
  intro q
  rw [scalarStripPrincipalSymbol, hz]
  rfl

theorem stripConstantPrincipal_scalar_eq_jetOperator (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ) :
    stripConstantPrincipal J δ P 4 = stripJetOperator δ P 4 scalarStripPrincipalSymbol := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripConstantPrincipal_ae J δ P 4 x,
    stripJetOperator_ae δ P 4 scalarStripPrincipalSymbol x, scalarStripPrincipalSymbol_ae]
    with z hl hr hm
  exact hl.trans ((hm (x.val z)).symm.trans hr.symm)

/-- If the angle is smooth and exactly constant on each end, and both limiting
lines are transverse to the real line, the physical native strip operator is
Fredholm throughout a nontrivial interval of nonnegative weights. -/
theorem exists_smallWeight_isFredholm_scalarStripAngled
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (left right R : ℝ) (hR : 0 ≤ R)
    (hleft : Real.sin left ≠ 0) (hright : Real.sin right ≠ 0)
    (hql : ∀ s < -R, q s = left) (hqr : ∀ s > R, q s = right) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).IsFredholm := by
  simp_rw [stripConstantPrincipal_scalar_eq_jetOperator]
  let c := scalarStripAngleModel left hleft
  let L := scalarStripAngleConstantFrame q left hleft (Iio (-R)) isOpen_Iio hql
  let H := scalarStripAngleConstantFrame q right hright (Ioi R) isOpen_Ioi hqr
  have hM : ∀ᵐ z ∂ν, ∀ u : ℂ × ℂ × ℂ,
      scalarStripPrincipalSymbol z u = u.2.1 + c.principal z u.2.2 +
        (0 : Point → Endomorphism) z u.1 := by
    filter_upwards [scalarStripPrincipalSymbol_ae] with z hz
    intro u
    change scalarStripPrincipalSymbol z u = u.2.1 + J u.2.2 + (0 : Point → Endomorphism) z u.1
    simpa only [Pi.zero_apply, zero_apply, add_zero] using hz u
  apply exists_smallWeight_isFredholm_stripJetOperator_of_constPrincipal c (scalarStripAngledPlanes q)
    0 scalarStripPrincipalSymbol hM continuousOn_const (by norm_num : (0 : ℝ) < 1)
    ⟨0, le_rfl, by intro z hz; simp⟩ R hR L H (fun _ hz ↦ hz) (fun _ hz ↦ hz)
  intro side s _
  let Q (t : ℝ) (_ : Unit) :=
    if side then scalarStripAngleVector (q t) else (1 : ℂ)
  refine ⟨Unit, inferInstance, univ, isOpen_univ, mem_univ _, Q, ?_, ?_, ?_⟩
  · intro i
    cases side
    · exact contDiffOn_const
    · exact (contDiff_scalarStripAngleVector.comp hq).contDiffOn
  · intro t _
    exact isLagrangian_scalarStripAngledPlanes q side t
  · intro t _
    cases side <;> simp [Q, range_const]

end JainFirst.Native.StripAnalysis

