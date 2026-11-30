module

public import JainFirst.Native.StripAnalysis.CRCoefficient
public import JainFirst.Native.StripAnalysis.DecayingMembership
public import TauCeti.Geometry.Symplectic.Complex.Line
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Integer transverse modes in the literal growing strip completion. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
/-- Multiplication by the imaginary unit in the real normed complex fibre. -/
abbrev scalarStripComplexStructure : ℂ →L[ℝ] ℂ :=
  (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap.toContinuousLinearMap

local notation "J" => scalarStripComplexStructure

/-- The real line in the standard complex fibre. -/
abbrev scalarStripRealLine : Submodule ℝ ℂ := Submodule.span ℝ {(1 : ℂ)}

/-- The same real trace is imposed on both sides after unwinding the upper rotation. -/
abbrev scalarStripRealPlanes : Bool → ℝ → Submodule ℝ ℂ := fun _ _ ↦ scalarStripRealLine

theorem mem_scalarStripRealLine {v : ℂ} : v ∈ scalarStripRealLine ↔ v.im = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Complex.real_smul]
  · intro hv
    refine ⟨v.re, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul, hv]

/-- Eigenvalues of (i\partial_t) on the real-boundary strip. -/
def scalarStripModeRate (k : ℤ) : ℝ := Real.pi * (k : ℝ)

/-- The normalized eigenfunction on the transverse interval. -/
def scalarStripMode (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((-(scalarStripModeRate k * t) : ℝ) * Complex.I)

theorem scalarStripMode_zero (k : ℤ) : scalarStripMode k 0 = 1 := by
  simp [scalarStripMode]

theorem scalarStripMode_one (k : ℤ) : scalarStripMode k 1 = Complex.ofReal ((-1 : ℝ) ^ (-k)) := by
  have he : (((-(scalarStripModeRate k * 1) : ℝ) : ℂ) * Complex.I) =
      ((-k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    simp only [scalarStripModeRate, mul_one, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_intCast, Int.cast_neg]
    ring
  rw [scalarStripMode, he, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  simp

theorem norm_scalarStripMode (k : ℤ) (t : ℝ) : ‖scalarStripMode k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem contDiff_scalarStripMode (k : ℤ) : ContDiff ℝ ∞ (scalarStripMode k) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).neg)).mul contDiff_const)

theorem hasDerivAt_scalarStripMode (k : ℤ) (t : ℝ) :
    HasDerivAt (scalarStripMode k)
      (scalarStripMode k t * ((-(scalarStripModeRate k) : ℝ) * Complex.I)) t := by
  have h := ((((hasDerivAt_id t).const_mul (scalarStripModeRate k)).neg.ofReal_comp).mul_const
    Complex.I).cexp
  change HasDerivAt (fun y : ℝ ↦ Complex.exp ((-(scalarStripModeRate k * y) : ℝ) * Complex.I))
    (Complex.exp ((-(scalarStripModeRate k * t) : ℝ) * Complex.I) *
      ((-(scalarStripModeRate k) : ℝ) * Complex.I)) t
  simpa only [Pi.neg_apply, id_eq, mul_one] using h

private def scalarStripPotential (c : ℝ →ᵇ ℝ) (z : Point) : ℂ →L[ℝ] ℂ :=
  c z.1 • ContinuousLinearMap.id ℝ ℂ

private theorem exists_scalarStripCoefficient (c : ℝ →ᵇ ℝ) :
    ∃ M : Lp (ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ ν, ∀ᵐ z ∂ν, ∀ q : ℂ × ℂ × ℂ,
      M z q = q.2.1 + J q.2.2 + c z.1 • q.1 := by
  apply exists_stripCRJetCoefficient_lp (fun _ ↦ J) (scalarStripPotential c)
    continuousOn_const ((c.continuous.comp continuous_fst).smul continuous_const).continuousOn
    (B := ‖J‖) (C := ‖c‖) (fun _ _ ↦ le_rfl)
  intro z _
  rw [scalarStripPotential, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  exact c.norm_coe_le_norm z.1

/-- The exact weighted operator (\partial_s+i\partial_t+c(s)) on the completed real trace carrier. -/
def scalarStripOperator (c : ℝ →ᵇ ℝ) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ scalarStripRealPlanes p →L[ℝ] StripLp (E := ℂ) p :=
  stripJetOperator δ scalarStripRealPlanes p (exists_scalarStripCoefficient c).choose

theorem scalarStripOperator_ae (c : ℝ →ᵇ ℝ) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p δ scalarStripRealPlanes p) :
    scalarStripOperator c δ p x =ᵐ[ν] fun z ↦ (x.val z).2.1 + Complex.I * (x.val z).2.2 +
      c z.1 • (x.val z).1 := by
  filter_upwards [stripJetOperator_ae δ scalarStripRealPlanes p
    (exists_scalarStripCoefficient c).choose x, (exists_scalarStripCoefficient c).choose_spec] with z hz hM
  refine hz.trans ((hM (x.val z)).trans ?_)
  rw [show J (x.val z).2.2 = Complex.I * (x.val z).2.2 from
    AlmostComplexStructure.ofComplexModule_apply (x.val z).2.2]

/-- A longitudinal real profile in one exact transverse mode. -/
def scalarStripModeField (k : ℤ) (u : ℝ → ℝ) (z : Point) : ℂ :=
  (u z.1 : ℂ) * scalarStripMode k z.2

theorem contDiff_scalarStripModeField (k : ℤ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (scalarStripModeField k u) :=
  (Complex.ofRealCLM.contDiff.comp (hu.comp contDiff_fst)).mul
    ((contDiff_scalarStripMode k).comp contDiff_snd)

theorem scalarStripModeField_boundary (k : ℤ) (u : ℝ → ℝ) (s : ℝ) :
    scalarStripModeField k u (s, 0) ∈ scalarStripRealPlanes false s ∧
      scalarStripModeField k u (s, 1) ∈ scalarStripRealPlanes true s := by
  constructor
  · rw [scalarStripModeField, mem_scalarStripRealLine, scalarStripMode_zero, mul_one, Complex.ofReal_im]
  · rw [scalarStripModeField, mem_scalarStripRealLine, scalarStripMode_one, ← Complex.ofReal_mul,
      Complex.ofReal_im]

theorem scalarStripModeField_partials (k : ℤ) {u : ℝ → ℝ} {z : Point}
    (hu : DifferentiableAt ℝ u z.1) (hz : z ∈ Floer.closedStrip) :
    fderivWithin ℝ (scalarStripModeField k u) Floer.closedStrip z (1, 0) =
        ((deriv u z.1 : ℝ) : ℂ) * scalarStripMode k z.2 ∧
      fderivWithin ℝ (scalarStripModeField k u) Floer.closedStrip z (0, 1) =
        (u z.1 : ℂ) * (scalarStripMode k z.2 * ((-(scalarStripModeRate k) : ℝ) * Complex.I)) := by
  have hs := ((hu.hasDerivAt.ofReal_comp).hasFDerivAt.comp z hasFDerivAt_fst)
  have ht := (hasDerivAt_scalarStripMode k z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h := (hs.mul ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip z hz)
  have he : fderivWithin ℝ (scalarStripModeField k u) Floer.closedStrip z = _ := h
  rw [he]
  simp [ContinuousLinearMap.comp_apply, mul_comm]

/-- A smooth decaying real mode belongs to the literal growing completion. The operator on it
is the actual one-dimensional trajectory operator with the shifted potential. -/
theorem exists_scalarStripMode_of_exp_decay {δ rate C R : ℝ} (hrate : δ < rate) (hC : 0 ≤ C)
    (k : ℤ) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hDecay : ∀ s, R ≤ |s| → ‖u s‖ + ‖deriv u s‖ ≤ C * Real.exp (-(rate * |s|)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ x : StripW1p δ scalarStripRealPlanes p,
      (x.val : Point → ℂ × ℂ × ℂ) =ᵐ[ν] stripJet δ (scalarStripModeField k u) ∧
      ∀ c : ℝ →ᵇ ℝ, scalarStripOperator c δ p x =ᵐ[ν] fun z ↦
        Real.exp (δ * |z.1|) •
          (((deriv u z.1 + (scalarStripModeRate k + c z.1) * u z.1 : ℝ) : ℂ) * scalarStripMode k z.2) := by
  let freq :=  scalarStripModeRate k
  let U := scalarStripModeField k u
  have hU : ContDiff ℝ ∞ U := contDiff_scalarStripModeField k hu
  have huDiff := hu.differentiable (by simp)
  have hBound (z : Point) (hz : z ∈ Floer.closedStrip) (hR : R ≤ |z.1|) :
      ‖(U z, fderivWithin ℝ U Floer.closedStrip z (1, 0),
        fderivWithin ℝ U Floer.closedStrip z (0, 1))‖ ≤
          (C * (1 + ‖freq‖)) * Real.exp (-(rate * |z.1|)) := by
    obtain ⟨hs, ht⟩ := scalarStripModeField_partials k (huDiff z.1) hz
    have hsum := hDecay z.1 hR
    have hB₀ : ‖u z.1‖ ≤ C * Real.exp (-(rate * |z.1|)) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hsum
    have hB₁ : ‖deriv u z.1‖ ≤ C * Real.exp (-(rate * |z.1|)) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans hsum
    change ‖(scalarStripModeField k u z, fderivWithin ℝ (scalarStripModeField k u) Floer.closedStrip z (1, 0),
      fderivWithin ℝ (scalarStripModeField k u) Floer.closedStrip z (0, 1))‖ ≤ _
    rw [hs, ht]
    simp only [scalarStripModeField, Prod.norm_def, norm_mul, Complex.norm_real,
      norm_scalarStripMode, Complex.norm_I, norm_neg, mul_one, one_mul]
    refine max_le (hB₀.trans ?_) (max_le (hB₁.trans ?_) ?_)
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [norm_nonneg freq]
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [norm_nonneg freq]
    · calc
        ‖u z.1‖ * ‖freq‖ ≤ (C * Real.exp (-(rate * |z.1|))) * ‖freq‖ :=
          mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _)
        _ = (C * ‖freq‖) * Real.exp (-(rate * |z.1|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ := exists_stripW1p_of_exp_decay hrate scalarStripRealPlanes p hp U hU.contDiffOn
    (scalarStripModeField_boundary k u) hBound
  refine ⟨x, hx, fun c ↦ ?_⟩
  filter_upwards [scalarStripOperator_ae c δ p x, hx,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z ho hz hOpen
  have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hOpen
  obtain ⟨hs, ht⟩ := scalarStripModeField_partials k (huDiff z.1) hc
  change (x.val : Point → ℂ × ℂ × ℂ) z = stripJet δ (scalarStripModeField k u) z at hz
  rw [ho, hz]
  simp only [stripJet, Prod.smul_mk, hs, ht, scalarStripModeField, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  have hi := Complex.I_mul_I
  linear_combination (-(Real.exp (δ * |z.1|) : ℂ) * (u z.1 : ℂ) *
    (scalarStripModeRate k : ℂ) * scalarStripMode k z.2) * hi

end JainFirst.Native.StripAnalysis

