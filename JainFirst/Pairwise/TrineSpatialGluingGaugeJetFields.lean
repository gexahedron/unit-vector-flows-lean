module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.MulAction
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-!
# Uniform first-jet fields for the fixed strip gauge

The three coefficients are bounded continuous functions on the full strip
coordinate plane. Their parameter continuity is measured in the supremum
norm, and their formulas agree with the ordinary spatial derivatives.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The supremum-norm additive topology, with the bounded-function instance
made explicit so that its topology is retained across module boundaries. -/
instance gaugeBoundedContinuousAdd {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] : ContinuousAdd (X →ᵇ E) :=
  (@SeminormedAddCommGroup.toIsTopologicalAddGroup _
    BoundedContinuousFunction.instSeminormedAddCommGroup).toContinuousAdd

/-- Negation is continuous for the same supremum-norm topology. -/
instance gaugeBoundedContinuousNeg {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] : ContinuousNeg (X →ᵇ E) :=
  (@SeminormedAddCommGroup.toIsTopologicalAddGroup _
    BoundedContinuousFunction.instSeminormedAddCommGroup).toContinuousNeg

/-- Subtraction is continuous in the bounded-function norm. -/
instance gaugeBoundedContinuousSub {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] : ContinuousSub (X →ᵇ E) where
  continuous_sub := by
    simp only [sub_eq_add_neg]
    exact (continuous_fst : Continuous (fun q : (X →ᵇ E) × (X →ᵇ E) ↦ q.1)).add
      continuous_snd.neg

/-- Multiplication is continuous in the bounded-function algebra norm. -/
instance gaugeBoundedContinuousMul {X R : Type*} [TopologicalSpace X]
    [NonUnitalSeminormedRing R] : ContinuousMul (X →ᵇ R) :=
  @NonUnitalSeminormedRing.toContinuousMul _
    BoundedContinuousFunction.instNonUnitalSeminormedRing

local notation "Pt" => ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V


/-- Smoothness of the fixed transverse cutoff. -/
theorem contDiff_edgeGaugeCutoff : ContDiff ℝ ∞ edgeGaugeCutoff :=
  contDiff_const.sub (TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop))

/-- The derivative of the fixed cutoff is the rescaled cutoff derivative. -/
theorem deriv_edgeGaugeCutoff (t : ℝ) :
    deriv edgeGaugeCutoff t = -(deriv TauCeti.Floer.pregluingCutoff (2*t-1) * 2) := by
  have h := ((TauCeti.Floer.contDiff_pregluingCutoff (n := ⊤)).differentiable (by simp) (2*t-1)).hasDerivAt
  have h' := (hasDerivAt_const t (1 : ℝ)).sub
    (h.comp t (((hasDerivAt_id t).const_mul 2).sub_const 1))
  have he : ((fun _ : ℝ ↦ (1 : ℝ)) - TauCeti.Floer.pregluingCutoff ∘ (fun x : ℝ ↦ 2 * id x - 1)) =
      edgeGaugeCutoff := by
    funext x
    rfl
  rw [he] at h'
  simpa only [zero_sub, mul_one] using h'.deriv

/-- A global bound for the cutoff derivative. -/
theorem exists_bound_deriv_edgeGaugeCutoff : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t, ‖deriv edgeGaugeCutoff t‖ ≤ K := by
  obtain ⟨B, hB⟩ := TauCeti.Floer.exists_abs_deriv_pregluingCutoff_le
  refine ⟨2 * max B 0, by positivity, fun t ↦ ?_⟩
  have htwo : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [deriv_edgeGaugeCutoff, norm_neg, norm_mul, htwo, Real.norm_eq_abs]
  nlinarith [hB (2*t-1), le_max_left B 0]

/-- The transverse cutoff as a bounded scalar field on the coordinate plane. -/
@[expose] def edgeGaugeCutoffField : Pt →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ edgeGaugeCutoff z.2) (contDiff_edgeGaugeCutoff.continuous.comp continuous_snd) 1
    (fun z ↦ by
      dsimp only [edgeGaugeCutoff]
      rw [Real.norm_eq_abs, abs_of_nonneg
        (sub_nonneg.mpr (TauCeti.Floer.pregluingCutoff_le_one _))]
      exact sub_le_self _ (TauCeti.Floer.pregluingCutoff_nonneg _))

/-- Its ordinary derivative, bounded on the entire coordinate plane. -/
@[expose] def edgeGaugeCutoffDerivativeField : Pt →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ deriv edgeGaugeCutoff z.2)
    ((contDiff_edgeGaugeCutoff.continuous_deriv (by simp)).comp continuous_snd)
    exists_bound_deriv_edgeGaugeCutoff.choose
    (fun z ↦ exists_bound_deriv_edgeGaugeCutoff.choose_spec.2 z.2)

/-- Pull a longitudinal profile to the coordinate plane. -/
@[expose] def edgeGaugeProfile (f : ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  f.compContinuous ⟨Prod.fst, continuous_fst⟩

/-- The selected forward field, in the supremum norm. -/
@[expose] def edgeGaugeField (C : Bool → ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  1 + (1 - edgeGaugeCutoffField) • edgeGaugeProfile (C false) +
    edgeGaugeCutoffField • edgeGaugeProfile (C true)

/-- The longitudinal derivative coefficient. -/
@[expose] def edgeGaugeLongitudinalField (dC : Bool → ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  (1 - edgeGaugeCutoffField) • edgeGaugeProfile (dC false) +
    edgeGaugeCutoffField • edgeGaugeProfile (dC true)

/-- The transverse derivative coefficient. -/
@[expose] def edgeGaugeTransverseField (C : Bool → ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  (-edgeGaugeCutoffDerivativeField) • edgeGaugeProfile (C false) +
    edgeGaugeCutoffDerivativeField • edgeGaugeProfile (C true)

/-- The bounded field represents the literal selected forward gauge. -/
theorem edgeGaugeField_apply (C : Bool → ℝ →ᵇ Endo) (z : Pt) :
    edgeGaugeField C z = edgeGauge (fun b ↦ C b) z := rfl

/-- Norm continuity of the forward field from norm continuity of the two edges. -/
theorem continuous_edgeGaugeField {α : Type*} [TopologicalSpace α]
    (C : α → Bool → ℝ →ᵇ Endo) (hC : ∀ b, Continuous (fun a ↦ C a b)) :
    Continuous (fun a ↦ edgeGaugeField (C a)) := by
  have hp (b : Bool) : Continuous (fun a ↦ edgeGaugeProfile (C a b)) :=
    (BoundedContinuousFunction.continuous_compContinuous ⟨Prod.fst, continuous_fst⟩).comp (hC b)
  exact ((continuous_const (y := (1 : Pt →ᵇ Endo))).add
    ((continuous_const (y := (1-edgeGaugeCutoffField))).smul (hp false))).add
      ((continuous_const (y := edgeGaugeCutoffField)).smul (hp true))

/-- Norm continuity of the longitudinal derivative field. -/
theorem continuous_edgeGaugeLongitudinalField {α : Type*} [TopologicalSpace α]
    (dC : α → Bool → ℝ →ᵇ Endo) (hC : ∀ b, Continuous (fun a ↦ dC a b)) :
    Continuous (fun a ↦ edgeGaugeLongitudinalField (dC a)) := by
  have hp (b : Bool) : Continuous (fun a ↦ edgeGaugeProfile (dC a b)) :=
    (BoundedContinuousFunction.continuous_compContinuous ⟨Prod.fst, continuous_fst⟩).comp (hC b)
  exact ((continuous_const (y := (1-edgeGaugeCutoffField))).smul (hp false)).add
    ((continuous_const (y := edgeGaugeCutoffField)).smul (hp true))

/-- Norm continuity of the transverse derivative field. -/
theorem continuous_edgeGaugeTransverseField {α : Type*} [TopologicalSpace α]
    (C : α → Bool → ℝ →ᵇ Endo) (hC : ∀ b, Continuous (fun a ↦ C a b)) :
    Continuous (fun a ↦ edgeGaugeTransverseField (C a)) := by
  have hp (b : Bool) : Continuous (fun a ↦ edgeGaugeProfile (C a b)) :=
    (BoundedContinuousFunction.continuous_compContinuous ⟨Prod.fst, continuous_fst⟩).comp (hC b)
  exact ((continuous_const (y := -edgeGaugeCutoffDerivativeField)).smul (hp false)).add
    ((continuous_const (y := edgeGaugeCutoffDerivativeField)).smul (hp true))

/-- The two displayed coefficient fields are exactly the spatial derivatives. -/
theorem edgeGauge_derivative_fields
    (C dC : Bool → ℝ →ᵇ Endo) (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hdC : ∀ b s, dC b s = deriv (C b) s) (z : Pt) :
    fderiv ℝ (edgeGauge (fun b ↦ C b)) z (1, 0) = edgeGaugeLongitudinalField dC z ∧
    fderiv ℝ (edgeGauge (fun b ↦ C b)) z (0, 1) = edgeGaugeTransverseField C z := by
  let A := edgeGauge (fun b ↦ C b)
  have hA : ContDiff ℝ ∞ A := by
    have hc := contDiff_edgeGaugeCutoff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Pt → ℝ))
    exact (contDiff_const.add ((contDiff_const.sub hc).smul ((hC false).comp contDiff_fst))).add
      (hc.smul ((hC true).comp contDiff_fst))
  have hds := ((hA.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have hdt := ((hA.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  constructor
  · have h := ((hasDerivAt_const z.1 (1 : Endo)).add
      (((hC false).differentiable (by simp) z.1).hasDerivAt.const_smul
        (1 - edgeGaugeCutoff z.2))).add
      (((hC true).differentiable (by simp) z.1).hasDerivAt.const_smul (edgeGaugeCutoff z.2))
    change fderiv ℝ A z (1, 0) =
      (1 - edgeGaugeCutoff z.2) • dC false z.1 + edgeGaugeCutoff z.2 • dC true z.1
    rw [hdC, hdC]
    simpa only [A, edgeGauge, zero_add] using hds.deriv.symm.trans h.deriv
  · have h := (contDiff_edgeGaugeCutoff.differentiable (by simp) z.2).hasDerivAt
    have h' := ((hasDerivAt_const z.2 (1 : Endo)).add
      (((hasDerivAt_const z.2 (1 : ℝ)).sub h).smul_const (C false z.1))).add
      (h.smul_const (C true z.1))
    change fderiv ℝ A z (0, 1) =
      (-deriv edgeGaugeCutoff z.2) • C false z.1 + deriv edgeGaugeCutoff z.2 • C true z.1
    simpa only [A, edgeGauge, zero_add, zero_sub] using hdt.deriv.symm.trans h'.deriv

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
