module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Gate 4, coverage: the explicit value-readable geometric slice of the gluing

The slice used for broken-strip coverage (INTERFACE.md v5/v6) consists of two continuous linear
functionals on the native source of a spliced tube, read through the **continuous values**
`T.fullBoundedValue b` (the actual fibre coordinates, no weight): pairings with two fixed
compactly supported continuous dual fields, one translated to each rigid component.

* `SliceTestField E` — continuous, compactly supported `θ : ℝ × ℝ → (E →L[ℝ] ℝ)`;
  `SliceTestField.shift θ a = θ (· + (a, 0))`.
* `SliceTestField.pairing θ : (ℝ × ℝ →ᵇ E) →L[ℝ] ℝ`, `f ↦ ∫ z in openStrip, θ z (f z)`, with
  `‖pairing θ‖ ≤ ∫ z in openStrip, ‖θ z‖` (`pairing_apply`, `norm_pairing_le`).
* `geometricSlice T θu θv R : StripW1p δ planes 4 →L[ℝ] (Fin 2 → ℝ)`,
  `b ↦ (pairing (θu.shift R) (T.fullBoundedValue b), pairing (θv.shift (-R)) (T.fullBoundedValue b))`
  (`geometricSlice_apply`): one condition near the lower component (`s ≈ -R`, the strip `u`) and one
  near the upper component (`s ≈ R`, the strip `v`).

The slice conditions `geometricSlice (C R) θu θv R b = 0` are therefore literal integral identities
of the tube values, which gate2-close's successor achieves by overall translation and neck length,
and which Gate 4 identifies with `range (sliceRightInverse …)` (`SliceCoverage.lean`).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

/-- A continuous compactly supported dual field on the strip. -/
structure SliceTestField (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The dual field. -/
  field : Point → (E →L[ℝ] ℝ)
  /-- Continuity. -/
  continuous : Continuous field
  /-- Compact support. -/
  compactSupport : HasCompactSupport field

namespace SliceTestField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Longitudinal translation of a test field: `θ (· + (a, 0))`. -/
def shift (θ : SliceTestField E) (a : ℝ) : SliceTestField E where
  field z := θ.field (z + (a, 0))
  continuous := θ.continuous.comp (continuous_id.add continuous_const)
  compactSupport := θ.compactSupport.comp_homeomorph (Homeomorph.addRight (a, (0 : ℝ)))

theorem integrable_apply (θ : SliceTestField E) (f : Point →ᵇ E) :
    Integrable (fun z ↦ θ.field z (f z)) (volume.restrict Floer.openStrip) := by
  have hc : Continuous fun z ↦ θ.field z (f z) := θ.continuous.clm_apply f.continuous
  have hs : HasCompactSupport fun z ↦ θ.field z (f z) :=
    θ.compactSupport.mono fun z hz h ↦ hz (by simp only [h, zero_apply])
  exact (hc.integrable_of_hasCompactSupport hs).integrableOn

theorem integrable_norm (θ : SliceTestField E) :
    Integrable (fun z ↦ ‖θ.field z‖) (volume.restrict Floer.openStrip) :=
  (θ.continuous.norm.integrable_of_hasCompactSupport θ.compactSupport.norm).integrableOn

/-- The pairing `f ↦ ∫ z in openStrip, θ z (f z)` of bounded continuous fields. -/
def pairing (θ : SliceTestField E) : (Point →ᵇ E) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z in Floer.openStrip, θ.field z (f z)
      map_add' := fun f g ↦ by
        change ∫ z in Floer.openStrip, θ.field z ((f + g) z) =
          (∫ z in Floer.openStrip, θ.field z (f z)) + ∫ z in Floer.openStrip, θ.field z (g z)
        simp only [add_apply, map_add]
        exact integral_add (θ.integrable_apply f) (θ.integrable_apply g)
      map_smul' := fun c f ↦ by
        change ∫ z in Floer.openStrip, θ.field z ((c • f) z) = c • ∫ z in Floer.openStrip, θ.field z (f z)
        simp only [smul_apply, map_smul, smul_eq_mul]
        exact integral_const_mul c _ }
    (∫ z in Floer.openStrip, ‖θ.field z‖) fun f ↦ by
      change ‖∫ z in Floer.openStrip, θ.field z (f z)‖ ≤ _
      have hb : ∀ z, ‖θ.field z (f z)‖ ≤ ‖θ.field z‖ * ‖f‖ := fun z ↦
        ((θ.field z).le_opNorm (f z)).trans
          (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) (norm_nonneg _))
      refine (norm_integral_le_of_norm_le (θ.integrable_norm.mul_const ‖f‖)
        (Eventually.of_forall hb)).trans_eq ?_
      exact integral_mul_const _ _

theorem pairing_apply (θ : SliceTestField E) (f : Point →ᵇ E) :
    θ.pairing f = ∫ z in Floer.openStrip, θ.field z (f z) := rfl

theorem norm_pairing_le (θ : SliceTestField E) :
    ‖θ.pairing‖ ≤ ∫ z in Floer.openStrip, ‖θ.field z‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

end SliceTestField

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The geometric slice of the gluing at length `R`.** For a tube `T` (the splice tube of length
`R`) and test fields `θu` (lower component `u`, around `s = -R`) and `θv` (upper component `v`,
around `s = R`): `b ↦ (∫ θu (z + (R, 0)) (value b z), ∫ θv (z - (R, 0)) (value b z))`. -/
def geometricSlice {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (θu θv : SliceTestField E) (R : ℝ) :
    StripW1p δ planes 4 →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.pi
    (![(θu.shift R).pairing, (θv.shift (-R)).pairing] : Fin 2 → (Point →ᵇ E) →L[ℝ] ℝ)).comp
    T.fullBoundedValue

theorem geometricSlice_apply {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (θu θv : SliceTestField E) (R : ℝ)
    (b : StripW1p δ planes 4) :
    geometricSlice T θu θv R b =
      ![∫ z in Floer.openStrip, θu.field (z + (R, 0)) (T.fullBoundedValue b z),
        ∫ z in Floer.openStrip, θv.field (z + (-R, 0)) (T.fullBoundedValue b z)] := by
  ext i
  fin_cases i <;> rfl

/-- The slice conditions are the two integral identities of the tube values. -/
theorem geometricSlice_eq_zero_iff {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (θu θv : SliceTestField E) (R : ℝ)
    (b : StripW1p δ planes 4) :
    geometricSlice T θu θv R b = 0 ↔
      (∫ z in Floer.openStrip, θu.field (z + (R, 0)) (T.fullBoundedValue b z)) = 0 ∧
        (∫ z in Floer.openStrip, θv.field (z + (-R, 0)) (T.fullBoundedValue b z)) = 0 := by
  rw [geometricSlice_apply]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Uniform bound: `‖geometricSlice T θu θv R‖ ≤ ‖T.fullBoundedValue‖ (∫ ‖θu‖ + ∫ ‖θv‖)`
(translation does not change the integrals of the shifted fields over `openStrip`). -/
theorem norm_geometricSlice_le {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (θu θv : SliceTestField E) (R : ℝ) :
    ‖geometricSlice T θu θv R‖ ≤ ‖T.fullBoundedValue‖ *
      ((∫ z in Floer.openStrip, ‖(θu.shift R).field z‖) +
        ∫ z in Floer.openStrip, ‖(θv.shift (-R)).field z‖) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T.fullBoundedValue)
  have hn0 : 0 ≤ ∫ z in Floer.openStrip, ‖(θu.shift R).field z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hn1 : 0 ≤ ∫ z in Floer.openStrip, ‖(θv.shift (-R)).field z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hn0 hn1) fun f ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg hn0 hn1) (norm_nonneg f))).2
    fun i ↦ ?_
  have h0 := ((θu.shift R).pairing.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (θu.shift R).norm_pairing_le (norm_nonneg f))
  have h1 := ((θv.shift (-R)).pairing.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (θv.shift (-R)).norm_pairing_le (norm_nonneg f))
  fin_cases i
  · change ‖(θu.shift R).pairing f‖ ≤ _
    nlinarith [norm_nonneg f]
  · change ‖(θv.shift (-R)).pairing f‖ ≤ _
    nlinarith [norm_nonneg f]

end JainFirst.Unconditional.Gluing
