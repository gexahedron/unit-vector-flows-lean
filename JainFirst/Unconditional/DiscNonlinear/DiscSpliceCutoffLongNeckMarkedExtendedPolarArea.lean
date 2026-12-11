module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedLogAnnulusDensity
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ

/-- The original log chart, in centred logarithmic radius instead of its normalized coordinate. -/
def centeredBandAffine (R : ℝ) (q : Point) : Point := (1 / 2 + q.1 / R, q.2)

def centeredBandPolar (upper : Bool) (node R : ℝ) (q : Point) : Point :=
  discNeckLogPolar upper node R (centeredBandAffine R q)

private def centeredBandLinear (R : ℝ) : Point →L[ℝ] Point :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight R⁻¹).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem hasFDerivAt_centeredBandAffine (R : ℝ) (q : Point) :
    HasFDerivAt (centeredBandAffine R) (centeredBandLinear R) q := by
  have he : (fun p : Point ↦ centeredBandLinear R p + ((1 / 2 : ℝ), (0 : ℝ))) =
      centeredBandAffine R := by
    funext p
    apply Prod.ext
    · change p.1 * R⁻¹ + 1 / 2 = 1 / 2 + p.1 / R
      rw [div_eq_mul_inv, add_comm]
      rw [div_eq_mul_inv]
    · change p.2 + 0 = p.2
      exact add_zero _
  rw [← he]
  exact (centeredBandLinear R).hasFDerivAt.add_const _

private theorem centeredBandLinear_det (R : ℝ) :
    (centeredBandLinear R).det = R⁻¹ := by
  rw [centeredBandLinear, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap]
  simp

private def centeredBandDerivative (upper : Bool) (R : ℝ) (q : Point) :
    Point →L[ℝ] Point :=
  (discNeckLogPolarDerivative upper R (centeredBandAffine R q)).comp (centeredBandLinear R)

private theorem hasFDerivAt_centeredBandPolar (upper : Bool) (node R : ℝ) (q : Point) :
    HasFDerivAt (centeredBandPolar upper node R) (centeredBandDerivative upper R q) q :=
  (hasFDerivAt_discNeckLogPolar upper node R (centeredBandAffine R q)).comp q
    (hasFDerivAt_centeredBandAffine R q)

private theorem centeredBandDerivative_det (upper : Bool) {R : ℝ} (hR : 0 < R)
    (q : Point) :
    (centeredBandDerivative upper R q).det =
      discNeckLogRadius R (centeredBandAffine R q).1 ^ 2 := by
  let A := discNeckLogPolarDerivative upper R (centeredBandAffine R q)
  let B := centeredBandLinear R
  change (A.comp B).det = _
  have hh : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _
  rw [hh, show A.det = R * discNeckLogRadius R (centeredBandAffine R q).1 ^ 2
    from discNeckLogPolarDerivative_det _ _ _, show B.det = R⁻¹ from centeredBandLinear_det R]
  field_simp [hR.ne']

/-- The exact pullback of the closed radial O/D band, with the physical open angles. -/
def centeredRegularizedBand (upper : Bool) (node R : ℝ) : Set Point :=
  {q | q.2 ∈ Ioo (0 : ℝ) Real.pi ∧
    Real.exp (-2 * R) ≤
      radialRadius (Real.exp (-3 * R)) (sideCoordinate upper node (centeredBandPolar upper node R q)) ∧
    radialRadius (Real.exp (-3 * R)) (sideCoordinate upper node (centeredBandPolar upper node R q)) ≤
      Real.exp (-R)}

/-- The actual cutoff band on the open strip, not the old physical annulus. -/
def physicalRegularizedBand (upper : Bool) (node R : ℝ) : Set Point :=
  {p | p ∈ Floer.openStrip ∧
    Real.exp (-2 * R) ≤ radialRadius (Real.exp (-3 * R)) (sideCoordinate upper node p) ∧
    radialRadius (Real.exp (-3 * R)) (sideCoordinate upper node p) ≤ Real.exp (-R)}

private theorem centeredRegularizedBand_measurable (upper : Bool) (node R : ℝ) :
    MeasurableSet (centeredRegularizedBand upper node R) := by
  let ρ : Point → ℝ := fun q ↦ radialRadius (Real.exp (-3 * R))
    (sideCoordinate upper node (centeredBandPolar upper node R q))
  have hp : Continuous (centeredBandPolar upper node R) :=
    continuous_iff_continuousAt.2 (fun q ↦
      (hasFDerivAt_centeredBandPolar upper node R q).continuousAt)
  have hρ : Continuous ρ :=
    (contDiff_radialRadius (Real.exp_pos _)).continuous.comp
      ((sideCoordinate_contDiff upper node).continuous.comp hp)
  change MeasurableSet
    ((fun q : Point ↦ q.2) ⁻¹' Ioo (0 : ℝ) Real.pi ∩
      (ρ ⁻¹' Icc (Real.exp (-2 * R)) (Real.exp (-R))))
  exact (measurable_snd measurableSet_Ioo).inter (hρ.measurable measurableSet_Icc)

private theorem centeredBand_mapsTo_openStrip (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) :
    MapsTo (centeredBandPolar upper node R) (centeredRegularizedBand upper node R)
      Floer.openStrip := by
  intro q hq
  let r := discNeckLogRadius R (centeredBandAffine R q).1
  let p := centeredBandPolar upper node R q
  let ρ := radialRadius (Real.exp (-3 * R)) (sideCoordinate upper node p)
  have hr : 0 < r := discNeckLogRadius_pos _ _
  have hρ : 0 < ρ := radialRadius_pos (Real.exp_pos _) _
  have hrs : r ≤ ρ := by
    apply (sq_le_sq₀ hr.le hρ.le).1
    have hsq : ρ ^ 2 = (Real.exp (-3 * R)) ^ 2 + r ^ 2 := by
      change (radialRadius _ _) ^ 2 = _
      rw [radialRadius_sq, show ‖sideCoordinate upper node p‖ = r from
        discNeckLogPolar_sideCoordinate_norm upper node R (centeredBandAffine R q)]
    rw [hsq]
    linarith [sq_nonneg (Real.exp (-3 * R))]
  have hr1 : r < 1 :=
    (hrs.trans hq.2.2).trans_lt (Real.exp_lt_one_iff.2 (neg_neg_of_pos hR))
  have hs : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2
  have hm : 0 < r * Real.sin q.2 := mul_pos hr hs
  have hm1 : r * Real.sin q.2 < 1 :=
    (mul_le_of_le_one_right hr.le (Real.sin_le_one _)).trans_lt hr1
  cases upper
  · simpa [Floer.openStrip, centeredBandPolar, discNeckLogPolar,
      discNeckLogPolarInput, centeredBandAffine, sideSign, sideTime, polarCoord_symm_apply, r]
      using And.intro hm hm1
  · simpa [Floer.openStrip, centeredBandPolar, discNeckLogPolar,
      discNeckLogPolarInput, centeredBandAffine, sideSign, sideTime, polarCoord_symm_apply,
      r, sub_eq_add_neg] using
      (show 0 < 1 - r * Real.sin q.2 ∧ 1 - r * Real.sin q.2 < 1 from
        ⟨by linarith, by linarith⟩)

private theorem centeredBand_injOn (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) :
    InjOn (centeredBandPolar upper node R) (centeredRegularizedBand upper node R) := by
  intro p hp q hq h
  have hsign : sideSign upper ≠ 0 := by cases upper <;> simp [sideSign]
  have he : polarCoord.symm (discNeckLogPolarInput R (centeredBandAffine R p)) =
      polarCoord.symm (discNeckLogPolarInput R (centeredBandAffine R q)) :=
    (smul_right_injective (M := Point) hsign) (add_left_cancel h)
  have hmem (w : Point) (hw : w.2 ∈ Ioo (0 : ℝ) Real.pi) :
      discNeckLogPolarInput R (centeredBandAffine R w) ∈ polarCoord.target := by
    rw [polarCoord_target]
    have hθ : -Real.pi < w.2 := by linarith [hw.1, Real.pi_pos]
    exact ⟨discNeckLogRadius_pos _ _, hθ, hw.2⟩
  have hin := polarCoord.symm.injOn (hmem p hp.1) (hmem q hq.1) he
  have hclock := Real.exp_injective (congrArg Prod.fst hin)
  change R * (1 / 2 + p.1 / R - 2) = R * (1 / 2 + q.1 / R - 2) at hclock
  have hfirst : p.1 = q.1 := by
    have hdivide : p.1 / R = q.1 / R := by
      have hh := mul_left_cancel₀ hR.ne' hclock
      linarith
    have hm := congrArg (fun s : ℝ ↦ s * R) hdivide
    simpa only [div_mul_cancel₀ _ hR.ne'] using hm
  have hsecond := congrArg (fun z : Point => z.2) hin
  change p.2 = q.2 at hsecond
  exact Prod.ext hfirst hsecond

/-- The pullback uses all physical points of the true band, including the inner
sliver outside the old rectangle. The angular edges are not in the open strip. -/
theorem centeredBandPolar_image (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) :
    centeredBandPolar upper node R '' centeredRegularizedBand upper node R =
      physicalRegularizedBand upper node R := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨centeredBand_mapsTo_openStrip upper node hR hq, hq.2⟩
  · intro hz
    let ζ := sideCoordinate upper node z
    have him : 0 < ζ.im := by
      cases upper
      · simpa [ζ,sideCoordinate,sideSign,sideTime,Floer.openStrip] using hz.1.1
      · simpa [ζ,sideCoordinate,sideSign,sideTime,Floer.openStrip,sub_eq_add_neg] using
          (show 0 < 1 - z.2 from sub_pos.mpr hz.1.2)
    have hz0 : ζ ≠ 0 := by
      intro h
      simp [h] at him
    have hθ₀ : 0 < ζ.arg := by
      apply lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le)
      intro he
      exact him.ne' (Complex.arg_eq_zero_iff.1 he.symm).2
    have hθ₁ : ζ.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
    have hζ : ζ ∈ Complex.polarCoord.source := by
      rw [Complex.polarCoord_source]
      exact Complex.mem_slitPlane_iff_arg.2 ⟨hθ₁.ne,hz0⟩
    let q : Point := (Real.log ‖ζ‖ + 3 * R / 2, ζ.arg)
    have hrad : discNeckLogRadius R (centeredBandAffine R q).1 = ‖ζ‖ := by
      have hclock : R * (1 / 2 + (Real.log ‖ζ‖ + 3 * R / 2) / R - 2) = Real.log ‖ζ‖ := by
        field_simp [hR.ne']; ring
      change Real.exp (R * (1 / 2 + (Real.log ‖ζ‖ + 3 * R / 2) / R - 2)) = _
      rw [hclock, Real.exp_log (norm_pos_iff.2 hz0)]
    have hside : sideCoordinate upper node (centeredBandPolar upper node R q) = ζ := by
      rw [centeredBandPolar,discNeckLogPolar_sideCoordinate]
      have hInput : discNeckLogPolarInput R (centeredBandAffine R q) =
          Complex.polarCoord ζ := by
        rw [Complex.polarCoord_apply]
        exact Prod.ext hrad rfl
      rw [hInput, Complex.polarCoord.left_inv hζ]
    have hp : centeredBandPolar upper node R q = z := by
      apply Prod.ext
      · have hr := congrArg Complex.re hside
        cases upper <;> simp [ζ, sideCoordinate] at hr <;> linarith
      · have hi := congrArg Complex.im hside
        cases upper <;> simp [ζ, sideCoordinate] at hi <;> linarith
    have hq : q ∈ centeredRegularizedBand upper node R := by
      change q.2 ∈ Ioo (0 : ℝ) Real.pi ∧ _
      rw [hside]
      exact ⟨⟨hθ₀,hθ₁⟩,hz.2⟩
    exact ⟨q,hq,hp⟩

/-- Nonnegative marked fourth-mass change of variables on the original
extended regularized band. The integrand may take the value infinity.
The physical end-weight factors, if present, remain in `f`; no
integrability assumption or angular normalization is used here. -/
theorem lintegral_markedRegularizedBand_centered (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (f : Point → ℝ≥0∞) :
    let ε := Real.exp (-3 * R)
    (∫⁻ z in physicalRegularizedBand upper node R,
      ENNReal.ofReal (markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4) * f z
        ∂faceConformalMeasure upper node ε) =
    ∫⁻ q in centeredRegularizedBand upper node R,
      ENNReal.ofReal (markedLogAnnulusDensity upper node R (centeredBandAffine R q)) *
        f (centeredBandPolar upper node R q) := by
  let ε := Real.exp (-3 * R)
  let p := centeredBandPolar upper node R
  let S := centeredRegularizedBand upper node R
  let N := p '' S
  let μ₀ := (volume : Measure Point).restrict Floer.openStrip
  let g (z : Point) := conformalDensity ε (sideCoordinate upper node z)
  let w (z : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node z)
  have hS : MeasurableSet S := centeredRegularizedBand_measurable upper node R
  have hInj : InjOn p S := centeredBand_injOn upper node hR
  have hN : MeasurableSet N := hS.image_of_continuousOn_injOn
    (fun q _ ↦ (hasFDerivAt_centeredBandPolar upper node R q).continuousAt.continuousWithinAt)
    hInj
  have hNS : N ⊆ Floer.openStrip := (centeredBand_mapsTo_openStrip upper node hR).image_subset
  have hg : Continuous g := (contDiff_conformalDensity (Real.exp_pos _)).continuous.comp
    (sideCoordinate_contDiff upper node).continuous
  have hgFinite : ∀ᵐ z ∂μ₀.restrict N, ENNReal.ofReal (g z) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [← centeredBandPolar_image upper node hR]
  change (∫⁻ z in N, ENNReal.ofReal (w z ^ 4) * f z
    ∂faceConformalMeasure upper node ε) = _
  rw [faceConformalMeasure_exact upper node (Real.exp_pos _)]
  change (∫⁻ z in N, ENNReal.ofReal (w z ^ 4) * f z
    ∂(μ₀.withDensity fun z ↦ ENNReal.ofReal (g z))) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable μ₀
    hg.measurable.ennreal_ofReal (fun z ↦ ENNReal.ofReal (w z ^ 4) * f z) hN hgFinite]
  change (∫⁻ z, ENNReal.ofReal (g z) * (ENNReal.ofReal (w z ^ 4) * f z)
    ∂((volume : Measure Point).restrict Floer.openStrip).restrict N) = _
  rw [Measure.restrict_restrict_of_subset hNS,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun q _ ↦ (hasFDerivAt_centeredBandPolar upper node R q).hasFDerivWithinAt) hInj]
  apply setLIntegral_congr_fun hS
  intro q _
  let r := discNeckLogRadius R (centeredBandAffine R q).1
  let a := faceSourceFactor upper node ε (p q)
  change ENNReal.ofReal |(centeredBandDerivative upper R q).det| *
      (ENNReal.ofReal (g (p q)) * (ENNReal.ofReal (w (p q) ^ 4) * f (p q))) =
    ENNReal.ofReal (markedLogAnnulusDensity upper node R (centeredBandAffine R q)) * f (p q)
  rw [centeredBandDerivative_det upper hR, abs_of_nonneg (sq_nonneg _)]
  change ENNReal.ofReal (r ^ 2) *
      (ENNReal.ofReal (a⁻¹ ^ 2) * (ENNReal.ofReal (w (p q) ^ 4) * f (p q))) =
    ENNReal.ofReal (w (p q) ^ 4 * (r / a) ^ 2) * f (p q)
  have hFactor : r ^ 2 * a⁻¹ ^ 2 * w (p q) ^ 4 = w (p q) ^ 4 * (r / a) ^ 2 := by
    rw [div_eq_mul_inv, mul_pow]
    ring
  calc
    _ = (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (a⁻¹ ^ 2) *
        ENNReal.ofReal (w (p q) ^ 4)) * f (p q) := by rw [← mul_assoc, ← mul_assoc]
    _ = ENNReal.ofReal (r ^ 2 * a⁻¹ ^ 2 * w (p q) ^ 4) * f (p q) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) (sq_nonneg a⁻¹)),
        ENNReal.ofReal_mul (sq_nonneg r)]
    _ = _ := by rw [hFactor]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredBandPolar_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredBandPolar_image

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.lintegral_markedRegularizedBand_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.lintegral_markedRegularizedBand_centered
