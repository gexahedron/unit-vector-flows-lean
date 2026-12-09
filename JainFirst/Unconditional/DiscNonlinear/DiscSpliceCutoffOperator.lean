module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffBounds
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-! The actual target is the prescribed conformal L⁴ space. Multiplication
by the same physical scalar and subtraction define the commutator as a
bounded linear map on the same retained row. Its operator bound uses only
the scaled scalar gradient and the existing principal bound on the true
transition. Neither of those bounds is asserted to tend to zero. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "Y" => Lp E 4 μa
local notation "a" => faceSourceFactor side node ε

theorem measuredCutoffTargetSymbol_memLp (hε : 0 < ε) (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ ≤ C) :
    MemLp (DiscSpliceCutoff.scalarFibre (E := E) χ) ∞ μa := by
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node hε]
    exact withDensity_absolutelyContinuous _ _
  apply memLp_top_of_bound (DiscSpliceCutoff.scalarFibre_contDiff hχ).continuous.aestronglyMeasurable C
  filter_upwards [openStrip_ae.filter_mono hAC.ae_le] with z hz
  change ‖χ z • ContinuousLinearMap.id ℝ E‖ ≤ C
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC z hz)

/-- Multiplication in the literal target measure, not by transport to
a target whose norm changes with the scale. -/
def measuredCutoffTarget (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ ≤ C) : Y →L[ℝ] Y :=
  Lp.operatorMultiplication 4
    ((measuredCutoffTargetSymbol_memLp (E := E) (side := side) (node := node) Q.scale_pos χ hχ hC).toLp (DiscSpliceCutoff.scalarFibre χ))

theorem measuredCutoffTarget_ae (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ ≤ C) (f : Y) :
    (Q.measuredCutoffTarget χ hχ hC f : Point → E) =ᵐ[μa] fun z ↦ χ z • f z := by
  let hA := measuredCutoffTargetSymbol_memLp (E := E) (side := side) (node := node) Q.scale_pos χ hχ hC
  let Aχ := hA.toLp (DiscSpliceCutoff.scalarFibre (E := E) χ)
  filter_upwards [Lp.operatorMultiplication_ae Aχ f,hA.coeFn_toLp] with z hz hAz
  change Lp.operatorMultiplication 4 Aχ f z = _
  change Aχ z = _ at hAz
  rw [hz,hAz]
  simp [DiscSpliceCutoff.scalarFibre]

theorem norm_measuredCutoffTarget_le (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ ≤ C) :
    ‖Q.measuredCutoffTarget χ hχ hC‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC₀
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [Q.measuredCutoffTarget_ae χ hχ hC f, openStrip_ae.filter_mono hAC.ae_le]
    with z hz hStrip
  rw [hz,norm_smul]
  exact mul_le_mul_of_nonneg_right (hC z hStrip) (norm_nonneg _)

theorem discCutoff_value_le_of_sum {χ : Point → ℝ} {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) :
    ∀ z ∈ Floer.openStrip, ‖χ z‖ ≤ C :=
  fun _ hz ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hC _ hz)

def measuredCutoffCommutator (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) : X →L[ℝ] Y :=
  Q.derivative.comp (Q.measuredCutoffSource χ hχ hC) -
    (Q.measuredCutoffTarget χ hχ (discCutoff_value_le_of_sum hC)).comp Q.derivative

theorem measuredCutoffCommutator_ae
    (J₀ S₀ : Point → E →L[ℝ] E)
    (hSlots : ∀ b : X, (Q.derivative b : Point → E) =ᵐ[μa] fun z ↦
      ((Q.measuredJets b) z).2.1 + J₀ z (((Q.measuredJets b) z).2.2) +
        S₀ z (((Q.measuredJets b) z).1))
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) (b : X) :
    (Q.measuredCutoffCommutator χ hχ hC b : Point → E) =ᵐ[μa] fun z ↦
      (a z * fderiv ℝ χ z (1,0)) • ((Q.measuredJets b) z).1 +
        (a z * fderiv ℝ χ z (0,1)) • J₀ z (((Q.measuredJets b) z).1) := by
  let f := Q.derivative (Q.measuredCutoffSource χ hχ hC b)
  let g := Q.measuredCutoffTarget χ hχ (discCutoff_value_le_of_sum hC) (Q.derivative b)
  change ((f - g : Y) : Point → E) =ᵐ[μa] _
  filter_upwards [Lp.coeFn_sub f g,
    Q.measuredCutoffTarget_ae χ hχ (discCutoff_value_le_of_sum hC) (Q.derivative b),
    Q.derivative_cutoff_commutator_of_ae_slots J₀ S₀ hSlots χ hχ hC b] with z hz hg hc
  change (f - g : Y) z = f z - g z at hz
  change g z = χ z • Q.derivative b z at hg
  rw [hz,hg]
  exact hc

theorem norm_scaled_actual_cutoff_commutator_symbol_le {α : ℝ} (hα : 0 ≤ α)
    (Dχ : Point →L[ℝ] ℝ) (J₀ : E →L[ℝ] E) (v : E) :
    ‖(α * Dχ (1,0)) • v + (α * Dχ (0,1)) • J₀ v‖ ≤
      (α * ‖Dχ‖ * (1 + ‖J₀‖)) * ‖v‖ := by
  have hb : ‖Dχ (1,0) • v + Dχ (0,1) • J₀ v‖ ≤
      (‖Dχ‖ * (1 + ‖J₀‖)) * ‖v‖ := by
    simpa only [one_mul] using
      norm_scaled_cutoff_commutator_symbol_le (α := 1) zero_le_one le_rfl Dχ J₀ v
  rw [← smul_smul,← smul_smul,← smul_add,norm_smul,Real.norm_of_nonneg hα]
  exact (mul_le_mul_of_nonneg_left hb hα).trans_eq (by ring)

/-- The genuine measured commutator has a norm estimate using only the
existing principal bound on the actual physical transition. In particular
the conformal factor is kept on the gradient; it is not replaced by a
generic norm-equivalence constant or used to claim decay. -/
theorem norm_physicalCutoffCommutator_le
    (J₀ S₀ : Point → E →L[ℝ] E)
    (hSlots : ∀ b : X, (Q.derivative b : Point → E) =ᵐ[μa] fun z ↦
      ((Q.measuredJets b) z).2.1 + J₀ z (((Q.measuredJets b) z).2.2) +
        S₀ z (((Q.measuredJets b) z).1))
    {C D B : ℝ} (hD₀ : 0 ≤ D) (hB₀ : 0 ≤ B)
    (hC : ∀ z ∈ Floer.openStrip, ‖DiscSpliceCutoff.physicalCutoff side node z‖ +
      ‖fderiv ℝ (DiscSpliceCutoff.physicalCutoff side node) z‖ ≤ C)
    (hD : ∀ᵐ z ∂μa, z ∈ DiscSpliceCutoff.physicalTransition side node →
      a z * ‖fderiv ℝ (DiscSpliceCutoff.physicalCutoff side node) z‖ ≤ D)
    (hB : ∀ᵐ z ∂μa, z ∈ DiscSpliceCutoff.physicalTransition side node → ‖J₀ z‖ ≤ B) :
    ‖Q.measuredCutoffCommutator (DiscSpliceCutoff.physicalCutoff side node)
      (DiscSpliceCutoff.physicalCutoff_contDiff side node) hC‖ ≤ D * (1 + B) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  rw [← Q.measuredJets_norm b]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Q.measuredCutoffCommutator_ae J₀ S₀ hSlots
      (DiscSpliceCutoff.physicalCutoff side node) (DiscSpliceCutoff.physicalCutoff_contDiff side node) hC b,
    hD,hB] with z hz hDz hBz
  rw [hz]
  by_cases h : z ∈ DiscSpliceCutoff.physicalTransition side node
  · have hα : 0 ≤ a z := (faceSourceFactor_pos side node Q.scale_pos z).le
    have hJB : 1 + ‖J₀ z‖ ≤ 1 + B := add_le_add le_rfl (hBz h)
    have hCoeff :
        (a z * ‖fderiv ℝ (DiscSpliceCutoff.physicalCutoff side node) z‖) * (1 + ‖J₀ z‖) ≤
          D * (1 + B) :=
      mul_le_mul (hDz h) hJB (by positivity) hD₀
    exact (norm_scaled_actual_cutoff_commutator_symbol_le hα
      (fderiv ℝ (DiscSpliceCutoff.physicalCutoff side node) z) (J₀ z)
        ((Q.measuredJets b) z).1).trans
      (mul_le_mul hCoeff (norm_fst_le _) (norm_nonneg _) (by positivity))
  · rw [DiscSpliceCutoff.physicalCutoff_fderiv_zero side node h]
    simp only [zero_apply,mul_zero,zero_smul,add_zero,norm_zero]
    positivity

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_measuredCutoffTarget_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_measuredCutoffTarget_le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.measuredCutoffCommutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.measuredCutoffCommutator_ae

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_physicalCutoffCommutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_physicalCutoffCommutator_le
