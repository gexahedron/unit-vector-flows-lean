module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedExtendedPolarArea
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedSignedAngularFactorCore
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTest
import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedRegularizedBand
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring

/-! The actual physical weighted fourth-root estimate for the centered mean
in the original regularized log band. The input is the fixed-scale
interval primitive of the same projected measured first jets. No
pointwise derivative, trace-flux identity or full forcing is asserted. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ

private theorem markedAC_R_pos {R : ℝ} (hR0 : Real.log 32 ≤ R) : 0 < R :=
  (Real.log_pos (by norm_num : (1 : ℝ) < 32)).trans_le hR0

private theorem markedAC_window_small {R : ℝ} (hR0 : Real.log 32 ≤ R) :
    Real.exp (-R) < (1 : ℝ) / 8 := by
  calc
    Real.exp (-R) ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.mpr (neg_le_neg hR0)
    _ = (1 : ℝ) / 32 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 32), one_div]
    _ < 1 / 8 := by norm_num

/-- The literal original radius in the centered logarithmic clock. -/
def centeredMarkedRawRadius (R x : ℝ) : ℝ :=
  discNeckLogRadius R (1 / 2 + x / R)

/-- Positive regularized radius; this equals the original `radialRadius`
on the physical chart, including the part outside the old rectangle. -/
def centeredMarkedRegularizedRadius (R x : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-3 * R) ^ 2 + centeredMarkedRawRadius R x ^ 2)

/-- The one-dimensional radial preimage of the literal O/D levels. -/
def centeredMarkedRadialBand (R : ℝ) : Set ℝ :=
  centeredMarkedRegularizedRadius R ⁻¹' Icc (Real.exp (-2 * R)) (Real.exp (-R))

/-- The exact fourth density per unit centered log radius and angle
on the genuine small regularized band. -/
private def centeredMarkedRadialDensity (R x : ℝ) : ℝ :=
  let r := centeredMarkedRawRadius R x
  let ρ := centeredMarkedRegularizedRadius R x
  r ^ 2 * (1 + ρ) ^ 2 / (ρ ^ 2 + Real.exp (-3 * R)) ^ 2


private theorem centeredMarkedRawRadius_continuous (R : ℝ) :
    Continuous (centeredMarkedRawRadius R) := by
  change Continuous (fun x : ℝ ↦ Real.exp (R * ((1 / 2 + x / R) - 2)))
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.add (continuous_id.div_const R)).sub continuous_const))

private theorem centeredMarkedRegularizedRadius_continuous (R : ℝ) :
    Continuous (centeredMarkedRegularizedRadius R) :=
  Real.continuous_sqrt.comp (continuous_const.add ((centeredMarkedRawRadius_continuous R).pow 2))

private theorem centeredMarkedRadialBand_measurable (R : ℝ) :
    MeasurableSet (centeredMarkedRadialBand R) :=
  (centeredMarkedRegularizedRadius_continuous R).measurable measurableSet_Icc

private theorem centeredMarkedRadialDensity_continuous (R : ℝ) :
    Continuous (centeredMarkedRadialDensity R) := by
  have hr := centeredMarkedRawRadius_continuous R
  have hρ := centeredMarkedRegularizedRadius_continuous R
  change Continuous (fun x : ℝ ↦
    centeredMarkedRawRadius R x ^ 2 * (1 + centeredMarkedRegularizedRadius R x) ^ 2 /
      (centeredMarkedRegularizedRadius R x ^ 2 + Real.exp (-3 * R)) ^ 2)
  exact ((hr.pow 2).mul ((continuous_const.add hρ).pow 2)).div
    (((hρ.pow 2).add continuous_const).pow 2)
    (fun x ↦ pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)).ne')

/-- Physical radii at the two literal regularized O/D levels. -/
def centeredMarkedRawLower (R : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-2 * R) ^ 2 - Real.exp (-3 * R) ^ 2)

def centeredMarkedRawUpper (R : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-R) ^ 2 - Real.exp (-3 * R) ^ 2)

private theorem centeredMarkedRawLower_le_upper {R : ℝ} (hR : 0 ≤ R) :
    centeredMarkedRawLower R ≤ centeredMarkedRawUpper R := by
  have he : Real.exp (-2 * R) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
  have he₂ : Real.exp (-2 * R) ^ 2 ≤ Real.exp (-R) ^ 2 :=
    (sq_le_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).2 he
  exact Real.sqrt_le_sqrt (sub_le_sub_right he₂ _)

private theorem centeredMarkedRawBounds_on {R x : ℝ} (hx : x ∈ centeredMarkedRadialBand R) :
    centeredMarkedRawLower R ≤ centeredMarkedRawRadius R x ∧
      centeredMarkedRawRadius R x ≤ centeredMarkedRawUpper R := by
  let r := centeredMarkedRawRadius R x
  let ρ := centeredMarkedRegularizedRadius R x
  let ε := Real.exp (-3 * R)
  have hr : 0 ≤ r := (discNeckLogRadius_pos _ _).le
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hs : ρ ^ 2 = ε ^ 2 + r ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg ε) (sq_nonneg r))
  have hl : Real.exp (-2 * R) ^ 2 ≤ ρ ^ 2 :=
    (sq_le_sq₀ (Real.exp_pos _).le hρ).2 hx.1
  have hu : ρ ^ 2 ≤ Real.exp (-R) ^ 2 :=
    (sq_le_sq₀ hρ (Real.exp_pos _).le).2 hx.2
  constructor
  · change Real.sqrt (Real.exp (-2 * R) ^ 2 - ε ^ 2) ≤ r
    exact (Real.sqrt_le_left hr).2 (by linarith only [hs, hl])
  · change r ≤ Real.sqrt (Real.exp (-R) ^ 2 - ε ^ 2)
    exact Real.le_sqrt_of_sq_le (by linarith only [hs, hu])

/-- Unweighted radial fourth mass for the same scalar field, without the
shared Lebesgue angular factor π. -/
private def centeredMarkedRadialFourthMass (R : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in centeredMarkedRadialBand R, ENNReal.ofReal (centeredMarkedRadialDensity R x) * f x

private theorem nodeSignedDeltaAngularFactor_zero (s node δ : ℝ) :
    nodeSignedDeltaAngularFactor s node δ 0 =
      ENNReal.ofReal (Real.exp (4 * δ * |node|)) * ENNReal.ofReal Real.pi := by
  unfold nodeSignedDeltaAngularFactor nodeSignedDeltaAngularDensity
  simp only [mul_zero, zero_mul, add_zero, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero]

/-- Positivity and finiteness of the actual angular factor, proved first
at radius zero and transported by the same two-sided comparison. -/
private theorem nodeSignedDeltaAngularFactor_pos_lt_top (s node δ r : ℝ) (hs : |s| = 1) :
    0 < nodeSignedDeltaAngularFactor s node δ r ∧
      nodeSignedDeltaAngularFactor s node δ r < ⊤ := by
  have hpos : 0 < nodeSignedDeltaAngularFactor s node δ 0 := by
    rw [nodeSignedDeltaAngularFactor_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hfin : nodeSignedDeltaAngularFactor s node δ 0 < ⊤ := by
    rw [nodeSignedDeltaAngularFactor_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  obtain ⟨hUpper,hReverse⟩ := nodeSignedDeltaAngularFactor_compare s node δ 0 r hs
  constructor
  · by_contra hn
    have hz : nodeSignedDeltaAngularFactor s node δ r = 0 :=
      le_antisymm (le_of_not_gt hn) bot_le
    rw [hz, mul_zero] at hReverse
    exact (not_le_of_gt hpos) hReverse
  · exact hUpper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- There is a common positive finite lower angular factor on the
genuine compact radius band. Uniform comparison of all ordered radius
pairs gives the upper bound with one full band width, not two. -/
private theorem nodeSignedDeltaAngularFactor_band_bounds
    (s node δ rmin rmax : ℝ) (hs : |s| = 1) (hr : rmin ≤ rmax) :
    ∃ a : ℝ≥0∞, 0 < a ∧ a < ⊤ ∧ ∀ r ∈ Icc rmin rmax,
      a ≤ nodeSignedDeltaAngularFactor s node δ r ∧
        nodeSignedDeltaAngularFactor s node δ r ≤
          ENNReal.ofReal (Real.exp (4 * |δ| * (rmax - rmin))) * a := by
  let I := Icc rmin rmax
  let A (r : ℝ) := nodeSignedDeltaAngularFactor s node δ r
  let K := ENNReal.ofReal (Real.exp (4 * |δ| * (rmax - rmin)))
  let a := ⨅ r : I, A (r : ℝ)
  let r₀ : I := ⟨rmin, le_rfl, hr⟩
  have hKpos : 0 < K := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hKfin : K < ⊤ := ENNReal.ofReal_lt_top
  have hPair (x y : I) : A (y : ℝ) ≤ K * A (x : ℝ) := by
    have hd : |(y : ℝ) - (x : ℝ)| ≤ rmax - rmin := by
      apply abs_le.mpr
      exact ⟨by linarith only [y.property.1, x.property.2],
        by linarith only [y.property.2, x.property.1]⟩
    have hδ₄ : 0 ≤ 4 * |δ| := mul_nonneg (by norm_num) (abs_nonneg δ)
    have hK : ENNReal.ofReal (Real.exp (4 * |δ| * |(y : ℝ) - (x : ℝ)|)) ≤ K :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hδ₄))
    calc
      _ ≤ ENNReal.ofReal (Real.exp (4 * |δ| * |(y : ℝ) - (x : ℝ)|)) * A (x : ℝ) :=
        (nodeSignedDeltaAngularFactor_compare s node δ (x : ℝ) (y : ℝ) hs).1
      _ = A (x : ℝ) * ENNReal.ofReal (Real.exp (4 * |δ| * |(y : ℝ) - (x : ℝ)|)) := mul_comm _ _
      _ ≤ A (x : ℝ) * K := mul_le_mul_right hK _
      _ = _ := mul_comm _ _
  have hUp (y : I) : A (y : ℝ) ≤ K * a := by
    dsimp only [a]
    rw [ENNReal.mul_iInf_of_ne hKpos.ne' hKfin.ne]
    exact le_iInf fun x ↦ hPair x y
  have haPos : 0 < a := by
    by_contra hn
    have hz : a = 0 := le_antisymm (le_of_not_gt hn) bot_le
    have h := hUp r₀
    rw [hz, mul_zero] at h
    exact (not_le_of_gt (nodeSignedDeltaAngularFactor_pos_lt_top s node δ rmin hs).1) h
  have haFin : a < ⊤ :=
    (iInf_le (fun r : I ↦ A (r : ℝ)) r₀).trans_lt
      (nodeSignedDeltaAngularFactor_pos_lt_top s node δ rmin hs).2
  exact ⟨a, haPos, haFin, fun r hmem ↦
    ⟨iInf_le (fun t : I ↦ A (t : ℝ)) ⟨r,hmem⟩, hUp ⟨r,hmem⟩⟩⟩

/-- Fourth-root transfer on the same radial measure and the same genuine
radius band. The factors f and g carry the original radial density and
fourth powers; the literal physical angular factor is kept intact. -/
private theorem nodeSignedDeltaBandFourthRootTransfer
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (r : X → ℝ)
    (s node δ rmin rmax : ℝ) (hs : |s| = 1) (hWidths : rmin ≤ rmax)
    (hBand : ∀ᵐ x ∂μ, r x ∈ Icc rmin rmax) (f g : X → ℝ≥0∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (C : ℝ≥0∞)
    (hScalar : (∫⁻ x, f x ∂μ) ^ (1 / 4 : ℝ) ≤ C * (∫⁻ x, g x ∂μ) ^ (1 / 4 : ℝ)) :
    (∫⁻ x, f x * nodeSignedDeltaAngularFactor s node δ (r x) ∂μ) ^ (1 / 4 : ℝ) ≤
      (ENNReal.ofReal (Real.exp (|δ| * (rmax - rmin))) * C) *
        (∫⁻ x, g x * nodeSignedDeltaAngularFactor s node δ (r x) ∂μ) ^ (1 / 4 : ℝ) := by
  let K := ENNReal.ofReal (Real.exp (4 * |δ| * (rmax - rmin)))
  let d := ENNReal.ofReal (Real.exp (|δ| * (rmax - rmin)))
  let q : ℝ := 1 / 4
  let A (x : X) := nodeSignedDeltaAngularFactor s node δ (r x)
  let M₀ := ∫⁻ x, f x ∂μ
  let M₁ := ∫⁻ x, g x ∂μ
  let W₀ := ∫⁻ x, f x * A x ∂μ
  let W₁ := ∫⁻ x, g x * A x ∂μ
  obtain ⟨a,_,_,ha⟩ := nodeSignedDeltaAngularFactor_band_bounds s node δ rmin rmax hs hWidths
  have hq : 0 ≤ q := by norm_num [q]
  have hK : K ^ q = d := by
    have he : (4 * |δ| * (rmax - rmin)) * q = |δ| * (rmax - rmin) := by dsimp only [q]; ring
    change ENNReal.ofReal (Real.exp (4 * |δ| * (rmax - rmin))) ^ q =
      ENNReal.ofReal (Real.exp (|δ| * (rmax - rmin)))
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, he]
  have hW₀ : W₀ ≤ (K * a) * M₀ := calc
    _ ≤ ∫⁻ x, (K * a) * f x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hBand] with x hx
      calc
        f x * A x ≤ f x * (K * a) := mul_le_mul_right (ha (r x) hx).2 _
        _ = _ := mul_comm _ _
    _ = _ := lintegral_const_mul'' (K * a) hf
  have hW₁ : a * M₁ ≤ W₁ := calc
    _ = ∫⁻ x, a * g x ∂μ := (lintegral_const_mul'' a hg).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hBand] with x hx
      calc
        a * g x = g x * a := mul_comm _ _
        _ ≤ g x * A x := mul_le_mul_right (ha (r x) hx).1 _
  change W₀ ^ q ≤ (d * C) * W₁ ^ q
  calc
    _ ≤ ((K * a) * M₀) ^ q := ENNReal.rpow_le_rpow hW₀ hq
    _ = d * (a ^ q * M₀ ^ q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq, hK]
      ac_rfl
    _ ≤ d * (a ^ q * (C * M₁ ^ q)) := mul_le_mul_right (mul_le_mul_right hScalar _) _
    _ = (d * C) * (a * M₁) ^ q := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hW₁ hq) _

private theorem centeredOriginalNorm_polar (upper : Bool) (node R x θ : ℝ) :
    ‖sideCoordinate upper node (centeredBandPolar upper node R (x,θ))‖ =
      centeredMarkedRawRadius R x :=
  discNeckLogPolar_sideCoordinate_norm _ _ _ _

private theorem centeredOriginalRadius_polar (upper : Bool) (node R x θ : ℝ) :
    radialRadius (Real.exp (-3 * R))
      (sideCoordinate upper node (centeredBandPolar upper node R (x,θ))) =
      centeredMarkedRegularizedRadius R x := by
  unfold radialRadius centeredMarkedRegularizedRadius
  rw [centeredOriginalNorm_polar]

private theorem centeredOriginalBand_eq_prod (upper : Bool) (node R : ℝ) :
    centeredRegularizedBand upper node R =
      centeredMarkedRadialBand R ×ˢ Ioo (0 : ℝ) Real.pi := by
  ext q
  rcases q with ⟨x,θ⟩
  let ρ := radialRadius (Real.exp (-3 * R))
    (sideCoordinate upper node (centeredBandPolar upper node R (x,θ)))
  change (θ ∈ Ioo (0 : ℝ) Real.pi ∧ Real.exp (-2 * R) ≤ ρ ∧ ρ ≤ Real.exp (-R)) ↔
    ((Real.exp (-2 * R) ≤ centeredMarkedRegularizedRadius R x ∧
      centeredMarkedRegularizedRadius R x ≤ Real.exp (-R)) ∧ θ ∈ Ioo (0 : ℝ) Real.pi)
  rw [show ρ = centeredMarkedRegularizedRadius R x from centeredOriginalRadius_polar upper node R x θ]
  exact and_comm

/-- The actual centered log-radius observation at the original node. -/
def centeredOriginalPhysicalClock (upper : Bool) (node R : ℝ) (z : Point) : ℝ :=
  Real.log ‖sideCoordinate upper node z‖ + 3 * R / 2

private theorem centeredOriginalClock_polar (upper : Bool) (node : ℝ) {R : ℝ}
    (hR : 0 < R) (x θ : ℝ) :
    centeredOriginalPhysicalClock upper node R (centeredBandPolar upper node R (x,θ)) = x := by
  unfold centeredOriginalPhysicalClock
  rw [centeredOriginalNorm_polar]
  change Real.log (Real.exp (R * ((1 / 2 + x / R) - 2))) + 3 * R / 2 = x
  rw [Real.log_exp]
  field_simp [hR.ne'] <;> ring


private theorem centeredOriginalDensity_on (upper : Bool) (node : ℝ) {R : ℝ}
    (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    {x : ℝ} (hx : x ∈ centeredMarkedRadialBand R) (θ : ℝ) :
    markedLogAnnulusDensity upper node R (centeredBandAffine R (x,θ)) =
      centeredMarkedRadialDensity R x := by
  let ε := Real.exp (-3 * R)
  let r := centeredMarkedRawRadius R x
  let ρ := centeredMarkedRegularizedRadius R x
  have hρ : radialRadius ε
      (sideCoordinate upper node (centeredBandPolar upper node R (x,θ))) = ρ :=
    centeredOriginalRadius_polar upper node R x θ
  have hBand : Real.exp (-2 * R) ≤ radialRadius ε
      (sideCoordinate upper node (centeredBandPolar upper node R (x,θ))) ∧
      radialRadius ε (sideCoordinate upper node (centeredBandPolar upper node R (x,θ))) ≤
        Real.exp (-R) := by
    rw [hρ]
    exact hx
  have hd := (MarkedRegularizedBand.density_eq_and_bounds_regularized upper node hR hHead
    (q := centeredBandAffine R (x,θ)) hBand).1
  change markedLogAnnulusDensity upper node R (centeredBandAffine R (x,θ)) =
    r ^ 2 * (1 + radialRadius ε (sideCoordinate upper node
      (centeredBandPolar upper node R (x,θ)))) ^ 2 / (r ^ 2 + ε + ε ^ 2) ^ 2 at hd
  have hs : ρ ^ 2 = ε ^ 2 + r ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg ε) (sq_nonneg r))
  rw [hd,hρ]
  change r ^ 2 * (1 + ρ) ^ 2 / (r ^ 2 + ε + ε ^ 2) ^ 2 =
    r ^ 2 * (1 + ρ) ^ 2 / (ρ ^ 2 + ε) ^ 2
  rw [hs, show r ^ 2 + ε + ε ^ 2 = ε ^ 2 + r ^ 2 + ε by ring]

private theorem centeredOriginalDeltaDensity_polar (upper : Bool) (node R δ x θ : ℝ) :
    ENNReal.ofReal (discNeckWeight δ (centeredBandPolar upper node R (x,θ)) ^ 4) =
      nodeSignedDeltaAngularDensity (sideSign upper) node δ (centeredMarkedRawRadius R x) θ := by
  let r := centeredMarkedRawRadius R x
  have hp : (centeredBandPolar upper node R (x,θ)).1 = node + sideSign upper * r * Real.cos θ := by
    unfold centeredBandPolar discNeckLogPolar
    rw [polarCoord_symm_apply]
    change node + sideSign upper * (r * Real.cos θ) = _
    rw [mul_assoc]
  change ENNReal.ofReal (discNeckWeight δ (centeredBandPolar upper node R (x,θ)) ^ 4) =
    ENNReal.ofReal (Real.exp (4 * δ * |node + sideSign upper * r * Real.cos θ|))
  rw [discNeckWeight, hp, ← Real.exp_nat_mul _ 4]
  have he : (↑(4 : ℕ) : ℝ) * (δ * |node + sideSign upper * r * Real.cos θ|) =
      4 * δ * |node + sideSign upper * r * Real.cos θ| := by ring
  exact congrArg (fun y : ℝ ↦ ENNReal.ofReal (Real.exp y)) he

/-- Original δ-marked physical fourth mass on the true restricted band,
with the original arbitrary node retained. -/
def centeredOriginalDeltaPhysicalFourthMass (upper : Bool) (node R δ : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  let ε := Real.exp (-3 * R)
  ∫⁻ z in physicalRegularizedBand upper node R,
    ENNReal.ofReal (markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4) *
      (ENNReal.ofReal (discNeckWeight δ z ^ 4) * f (centeredOriginalPhysicalClock upper node R z))
    ∂faceConformalMeasure upper node ε

/-- Exact nonnegative Tonelli readback for the original arbitrary node. -/
private theorem centeredOriginalDeltaPhysicalFourthMass_eq
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (δ : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    centeredOriginalDeltaPhysicalFourthMass upper node R δ f =
      ∫⁻ x in centeredMarkedRadialBand R,
        (ENNReal.ofReal (centeredMarkedRadialDensity R x) * f x) *
          nodeSignedDeltaAngularFactor (sideSign upper) node δ (centeredMarkedRawRadius R x) := by
  have hR := markedAC_R_pos hR0
  have hHead := markedAC_window_small hR0
  let I := centeredMarkedRadialBand R
  let J := Ioo (0 : ℝ) Real.pi
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure ℝ).restrict J
  let F (x : ℝ) := ENNReal.ofReal (centeredMarkedRadialDensity R x) * f x
  let A (q : Point) := nodeSignedDeltaAngularDensity (sideSign upper) node δ
    (centeredMarkedRawRadius R q.1) q.2
  have hI : MeasurableSet I := centeredMarkedRadialBand_measurable R
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hF : Measurable F := (centeredMarkedRadialDensity_continuous R).measurable.ennreal_ofReal.mul hf
  have hA : Measurable A := by
    have hr : Continuous (fun q : Point ↦ centeredMarkedRawRadius R q.1) :=
      (centeredMarkedRawRadius_continuous R).comp continuous_fst
    have hc : Continuous (fun q : Point ↦ Real.cos q.2) := Real.continuous_cos.comp continuous_snd
    have hZ : Continuous (fun q : Point ↦ node + sideSign upper * centeredMarkedRawRadius R q.1 * Real.cos q.2) :=
      continuous_const.add ((continuous_const.mul hr).mul hc)
    change Measurable (fun q : Point ↦ ENNReal.ofReal
      (Real.exp (4 * δ * |node + sideSign upper * centeredMarkedRawRadius R q.1 * Real.cos q.2|)))
    exact (Real.continuous_exp.comp (continuous_const.mul hZ.abs)).measurable.ennreal_ofReal
  have hAθ (x : ℝ) : Measurable (nodeSignedDeltaAngularDensity (sideSign upper) node δ
      (centeredMarkedRawRadius R x)) := hA.comp (measurable_const.prodMk measurable_id)
  have hFA : Measurable (fun q : Point ↦ F q.1 * A q) := (hF.comp measurable_fst).mul hA
  unfold centeredOriginalDeltaPhysicalFourthMass
  rw [lintegral_markedRegularizedBand_centered upper node hR
    (fun z ↦ ENNReal.ofReal (discNeckWeight δ z ^ 4) * f (centeredOriginalPhysicalClock upper node R z)),
    centeredOriginalBand_eq_prod]
  calc
    _ = ∫⁻ q in I ×ˢ J, F q.1 * A q := by
      apply setLIntegral_congr_fun (hI.prod hJ)
      rintro ⟨x,θ⟩ hq
      have hx : x ∈ centeredMarkedRadialBand R := hq.1
      simp only [F, A, centeredOriginalClock_polar upper node hR,
        centeredOriginalDensity_on upper node hR hHead hx, centeredOriginalDeltaDensity_polar]
      ac_rfl
    _ = _ := by
      change (∫⁻ q, F q.1 * A q ∂(((volume : Measure ℝ).prod volume).restrict (I ×ˢ J))) = _
      rw [← Measure.prod_restrict]
      change (∫⁻ q, F q.1 * A q ∂μ.prod ν) =
        ∫⁻ x, F x * nodeSignedDeltaAngularFactor (sideSign upper) node δ (centeredMarkedRawRadius R x) ∂μ
      rw [lintegral_prod (μ := μ) (ν := ν) (fun q : Point ↦ F q.1 * A q) hFA.aemeasurable]
      apply lintegral_congr
      intro x
      change (∫⁻ θ, F x * nodeSignedDeltaAngularDensity (sideSign upper) node δ
        (centeredMarkedRawRadius R x) θ ∂ν) =
          F x * ∫⁻ θ, nodeSignedDeltaAngularDensity (sideSign upper) node δ
            (centeredMarkedRawRadius R x) θ ∂ν
      exact lintegral_const_mul (F x) (hAθ x)

/-- Physical same-band fourth-root bound at every original node and both signs
with the exact sharp-width loss from the angular comparison. -/
private theorem centeredOriginalDeltaPhysicalFourthRootTransfer
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (δ : ℝ)
    (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (C : ℝ≥0∞)
    (hScalar : centeredMarkedRadialFourthMass R f ^ (1 / 4 : ℝ) ≤
      C * centeredMarkedRadialFourthMass R g ^ (1 / 4 : ℝ)) :
    centeredOriginalDeltaPhysicalFourthMass upper node R δ f ^ (1 / 4 : ℝ) ≤
      (ENNReal.ofReal (Real.exp (|δ| * (centeredMarkedRawUpper R - centeredMarkedRawLower R))) * C) *
        centeredOriginalDeltaPhysicalFourthMass upper node R δ g ^ (1 / 4 : ℝ) := by
  let I := centeredMarkedRadialBand R
  let μ := (volume : Measure ℝ).restrict I
  let F (x : ℝ) := ENNReal.ofReal (centeredMarkedRadialDensity R x) * f x
  let G (x : ℝ) := ENNReal.ofReal (centeredMarkedRadialDensity R x) * g x
  have hR : 0 ≤ R := (Real.log_pos (by norm_num : (1 : ℝ) < 32)).le.trans hR0
  have hs : |sideSign upper| = 1 := by cases upper <;> simp [sideSign]
  have hI : MeasurableSet I := centeredMarkedRadialBand_measurable R
  have hBand : ∀ᵐ x ∂μ, centeredMarkedRawRadius R x ∈ Icc (centeredMarkedRawLower R) (centeredMarkedRawUpper R) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hI] with x hx
    exact centeredMarkedRawBounds_on hx
  have hD : Measurable (fun x ↦ ENNReal.ofReal (centeredMarkedRadialDensity R x)) :=
    (centeredMarkedRadialDensity_continuous R).measurable.ennreal_ofReal
  rw [centeredOriginalDeltaPhysicalFourthMass_eq upper node hR0 δ f hf,
    centeredOriginalDeltaPhysicalFourthMass_eq upper node hR0 δ g hg]
  exact nodeSignedDeltaBandFourthRootTransfer μ (centeredMarkedRawRadius R)
    (sideSign upper) node δ (centeredMarkedRawLower R) (centeredMarkedRawUpper R) hs
    (centeredMarkedRawLower_le_upper hR) hBand F G (hD.mul hf).aemeasurable
    (hD.mul hg).aemeasurable C hScalar

private theorem centeredMarkedRadialBand_eq_cut (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) :
    centeredMarkedRadialBand R =
      Icc (-MarkedRegularizedBand.cutBandMinus R) (MarkedRegularizedBand.cutBandPlus R) := by
  ext x
  change (Real.exp (-2 * R) ≤ centeredMarkedRegularizedRadius R x ∧
    centeredMarkedRegularizedRadius R x ≤ Real.exp (-R)) ↔
      x ∈ Icc (-MarkedRegularizedBand.cutBandMinus R) (MarkedRegularizedBand.cutBandPlus R)
  rw [← centeredOriginalRadius_polar upper node R x (Real.pi / 2)]
  exact MarkedRegularizedBand.mem_canonical_cut_band_iff upper node hR x (Real.pi / 2)

private def centeredMarkedSignedHalfMass (R T σ : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Icc 0 T, ENNReal.ofReal (centeredMarkedRadialDensity R (σ * y)) *
    ENNReal.ofReal (‖u y‖ ^ 4)

private theorem centeredMarkedSignedHalfMass_eLpNorm
    (R T σ : ℝ) (u : ℝ → ℝ)
    (hu : AEStronglyMeasurable u ((volume : Measure ℝ).restrict (Icc 0 T))) :
    eLpNorm u 4 (((volume : Measure ℝ).restrict (Icc 0 T)).withDensity
      fun y ↦ ENNReal.ofReal (centeredMarkedRadialDensity R (σ * y))) =
      centeredMarkedSignedHalfMass R T σ u ^ (1 / 4 : ℝ) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let d (y : ℝ) := ENNReal.ofReal (centeredMarkedRadialDensity R (σ * y))
  have hd : Measurable d :=
    (((centeredMarkedRadialDensity_continuous R).comp
      (continuous_const.mul continuous_id)).measurable).ennreal_ofReal
  have hu' : AEStronglyMeasurable u (μ.withDensity d) :=
    hu.mono_ac (withDensity_absolutelyContinuous _ _)
  change eLpNorm u 4 (μ.withDensity d) = centeredMarkedSignedHalfMass R T σ u ^ (1 / 4 : ℝ)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu']
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ hd
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  unfold centeredMarkedSignedHalfMass
  congr 1
  apply lintegral_congr
  intro y
  rw [ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    Real.norm_eq_abs]

private theorem centeredMarkedSignedHalfMass_primitive_rpow
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (outward : Bool)
    (u g : ℝ → ℝ) :
    let T := if outward then MarkedRegularizedBand.cutBandPlus R else MarkedRegularizedBand.cutBandMinus R
    let σ : ℝ := if outward then 1 else -1
    IntegrableOn g (Icc 0 T) →
      (∀ y ∈ Icc 0 T, u y = ∫ t in Icc 0 y, g t) →
      centeredMarkedSignedHalfMass R T σ u ^ (1 / 4 : ℝ) ≤
        (2 * ENNReal.ofReal (Real.sqrt 6)) * centeredMarkedSignedHalfMass R T σ g ^ (1 / 4 : ℝ) := by
  let T := if outward then MarkedRegularizedBand.cutBandPlus R else MarkedRegularizedBand.cutBandMinus R
  let σ : ℝ := if outward then 1 else -1
  change IntegrableOn g (Icc 0 T) →
    (∀ y ∈ Icc 0 T, u y = ∫ t in Icc 0 y, g t) →
    centeredMarkedSignedHalfMass R T σ u ^ (1 / 4 : ℝ) ≤
      (2 * ENNReal.ofReal (Real.sqrt 6)) * centeredMarkedSignedHalfMass R T σ g ^ (1 / 4 : ℝ)
  intro hg hu
  have hR := markedAC_R_pos hR0
  have hHead := markedAC_window_small hR0
  have hEnds := MarkedRegularizedBand.cutBand_halves_nonneg hR0
  have hMap (y : ℝ) (hy : y ∈ Icc 0 T) : σ * y ∈ centeredMarkedRadialBand R := by
    rw [centeredMarkedRadialBand_eq_cut upper node hR]
    rcases hy with ⟨hy₀,hy₁⟩
    cases outward
    · change y ≤ MarkedRegularizedBand.cutBandMinus R at hy₁
      change -MarkedRegularizedBand.cutBandMinus R ≤ (-1 : ℝ) * y ∧
        (-1 : ℝ) * y ≤ MarkedRegularizedBand.cutBandPlus R
      exact ⟨by linarith, by linarith [hEnds.2]⟩
    · change y ≤ MarkedRegularizedBand.cutBandPlus R at hy₁
      change -MarkedRegularizedBand.cutBandMinus R ≤ (1 : ℝ) * y ∧
        (1 : ℝ) * y ≤ MarkedRegularizedBand.cutBandPlus R
      exact ⟨by linarith [hEnds.1], by linarith⟩
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let p (y : ℝ) := ∫ t in Icc 0 y, g t
  have hp : AEStronglyMeasurable p μ :=
    (intervalIntegral.continuousOn_primitive_Icc hg).aestronglyMeasurable measurableSet_Icc
  have hν :
      μ.withDensity (fun y ↦ ENNReal.ofReal
        (markedLogAnnulusDensity upper node R (1 / 2 + σ * y / R,Real.pi / 2))) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (centeredMarkedRadialDensity R (σ * y))) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with y hy
    exact congrArg ENNReal.ofReal (centeredOriginalDensity_on upper node hR hHead (hMap y hy) (Real.pi / 2))
  have hHardy := MarkedRegularizedBand.eLpNorm_markedCutBand_orientedPrimitive_le
    upper node (R := R) (θ := Real.pi / 2) hR0 outward g hg
  change eLpNorm p 4 (μ.withDensity (fun y ↦ ENNReal.ofReal
      (markedLogAnnulusDensity upper node R (1 / 2 + σ * y / R,Real.pi / 2)))) ≤
    (2 * ENNReal.ofReal (Real.sqrt 6)) * eLpNorm g 4 (μ.withDensity (fun y ↦ ENNReal.ofReal
      (markedLogAnnulusDensity upper node R (1 / 2 + σ * y / R,Real.pi / 2)))) at hHardy
  rw [hν, centeredMarkedSignedHalfMass_eLpNorm R T σ p hp,
    centeredMarkedSignedHalfMass_eLpNorm R T σ g hg.aestronglyMeasurable] at hHardy
  have hMass : centeredMarkedSignedHalfMass R T σ u = centeredMarkedSignedHalfMass R T σ p := by
    unfold centeredMarkedSignedHalfMass
    exact setLIntegral_congr_fun measurableSet_Icc (fun y hy ↦ by rw [hu y hy])
  rw [hMass]
  exact hHardy

private theorem centeredMarkedSigned_lintegral_neg (T : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ y in Icc 0 T, F (-y)) = ∫⁻ x in Icc (-T) 0, F x := by
  have hn : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    ⟨measurable_neg, by
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
        using Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)⟩
  have hPre : (fun y : ℝ ↦ -y) ⁻¹' Icc (-T) 0 = Icc 0 T := by
    ext y
    change (-T ≤ -y ∧ -y ≤ 0) ↔ (0 ≤ y ∧ y ≤ T)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h := hn.setLIntegral_comp_preimage_emb (measurableEmbedding_neg (α := ℝ)) F (Icc (-T) 0)
  rw [hPre] at h
  exact h

private theorem centeredMarkedRadialFourthMass_split
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (u : ℝ → ℝ) :
    centeredMarkedRadialFourthMass R (fun x ↦ ENNReal.ofReal (‖u x‖ ^ 4)) =
      centeredMarkedSignedHalfMass R (MarkedRegularizedBand.cutBandMinus R) (-1) (fun y ↦ u (-y)) +
      centeredMarkedSignedHalfMass R (MarkedRegularizedBand.cutBandPlus R) 1 u := by
  let T₋ := MarkedRegularizedBand.cutBandMinus R
  let T₊ := MarkedRegularizedBand.cutBandPlus R
  let F (x : ℝ) := ENNReal.ofReal (centeredMarkedRadialDensity R x) * ENNReal.ofReal (‖u x‖ ^ 4)
  have hR := markedAC_R_pos hR0
  obtain ⟨h₋,h₊⟩ := MarkedRegularizedBand.cutBand_halves_nonneg hR0
  have hSplit : Icc (-T₋) T₊ = Icc (-T₋) 0 ∪ Ioc 0 T₊ := by
    ext x
    change (-T₋ ≤ x ∧ x ≤ T₊) ↔ (-T₋ ≤ x ∧ x ≤ 0) ∨ (0 < x ∧ x ≤ T₊)
    constructor
    · rintro ⟨hl,hu⟩
      rcases le_or_gt x 0 with hx | hx
      · exact Or.inl ⟨hl,hx⟩
      · exact Or.inr ⟨hx,hu⟩
    · rintro (⟨hl,hu⟩ | ⟨hl,hu⟩)
      · exact ⟨hl,hu.trans h₊⟩
      · exact ⟨(neg_nonpos.mpr h₋).trans hl.le,hu⟩
  have hDisj : Disjoint (Icc (-T₋) 0) (Ioc 0 T₊) :=
    Set.disjoint_left.2 fun _ hx hy ↦ (not_lt_of_ge hx.2) hy.1
  have hMeasures : (volume : Measure ℝ).restrict (Icc (-T₋) T₊) =
      volume.restrict (Icc (-T₋) 0) + volume.restrict (Icc 0 T₊) := by
    rw [hSplit, Measure.restrict_union hDisj measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  unfold centeredMarkedRadialFourthMass
  rw [centeredMarkedRadialBand_eq_cut upper node hR]
  change (∫⁻ x, F x ∂(volume : Measure ℝ).restrict (Icc (-T₋) T₊)) =
    centeredMarkedSignedHalfMass R T₋ (-1) (fun y ↦ u (-y)) + centeredMarkedSignedHalfMass R T₊ 1 u
  rw [hMeasures, lintegral_add_measure, ← centeredMarkedSigned_lintegral_neg T₋ F]
  simp only [centeredMarkedSignedHalfMass, F, neg_one_mul, one_mul]

private theorem centeredMarkedQuarterEstimate_to_mass {M N C : ℝ≥0∞}
    (h : M ^ (1 / 4 : ℝ) ≤ C * N ^ (1 / 4 : ℝ)) : M ≤ C ^ (4 : ℝ) * N := by
  have he (a : ℝ≥0∞) : (a ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = a := by
    rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one]
  calc
    M = (M ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := (he M).symm
    _ ≤ (C * N ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), he]

/-- The same exact O/D radial fourth-mass bound for a closed-band
interval primitive. In particular, take the canonical absolutely continuous
mean and its a.e. derivative; no pointwise derivative is required. -/
private theorem centeredMarkedRadialFourthMass_le_of_intervalPrimitive
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (m B : ℝ → ℝ)
    (hB : IntegrableOn B (centeredMarkedRadialBand R))
    (hFTC : ∀ x ∈ centeredMarkedRadialBand R, m x - m 0 = ∫ t in 0..x, B t) :
    centeredMarkedRadialFourthMass R (fun x ↦ ENNReal.ofReal (‖m x - m 0‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      (2 * ENNReal.ofReal (Real.sqrt 6)) *
        centeredMarkedRadialFourthMass R (fun x ↦ ENNReal.ofReal (‖B x‖ ^ 4)) ^ (1 / 4 : ℝ) := by
  let T₋ := MarkedRegularizedBand.cutBandMinus R
  let T₊ := MarkedRegularizedBand.cutBandPlus R
  let u (x : ℝ) := m x - m 0
  let C : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.sqrt 6)
  have hR := markedAC_R_pos hR0
  obtain ⟨h₋,h₊⟩ := MarkedRegularizedBand.cutBand_halves_nonneg hR0
  rw [centeredMarkedRadialBand_eq_cut upper node hR] at hB hFTC
  have hInt₊ : IntegrableOn B (Icc 0 T₊) :=
    hB.mono_set (fun _ hx ↦ ⟨(neg_nonpos.mpr h₋).trans hx.1,hx.2⟩)
  have hIntleft : IntervalIntegrable B volume (-T₋) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr h₋)).2
      (hB.mono_set (fun _ hx ↦ ⟨hx.1,hx.2.trans h₊⟩))
  have hInt₋ : IntegrableOn (fun y ↦ -B (-y)) (Icc 0 T₋) := by
    have hRef : IntervalIntegrable (fun y ↦ B (-y)) volume (-(-T₋)) (-0) :=
      (IntervalIntegrable.iff_comp_neg (by simp)).1 hIntleft
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le h₋).1
    simpa only [neg_neg, neg_zero, Pi.neg_apply] using hRef.symm.neg
  have hPrim₊ (y : ℝ) (hy : y ∈ Icc 0 T₊) : u y = ∫ t in Icc 0 y, B t := by
    have hy' : y ∈ Icc (-T₋) T₊ :=
      ⟨(neg_nonpos.mpr h₋).trans hy.1, hy.2⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1]
    exact hFTC y hy'
  have hPrim₋ (y : ℝ) (hy : y ∈ Icc 0 T₋) : u (-y) = ∫ t in Icc 0 y, -B (-t) := by
    have hy' : -y ∈ Icc (-T₋) T₊ :=
      ⟨neg_le_neg hy.2, (neg_nonpos.mpr hy.1).trans h₊⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1,
      intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero,
      ← intervalIntegral.integral_symm (-y) 0]
    exact hFTC (-y) hy'
  have hLp₊ := centeredMarkedSignedHalfMass_primitive_rpow upper node hR0 true u B
    hInt₊ (fun y hy ↦ hPrim₊ y hy)
  have hLp₋ := centeredMarkedSignedHalfMass_primitive_rpow upper node hR0 false
    (fun y ↦ u (-y)) (fun y ↦ -B (-y)) hInt₋ (fun y hy ↦ hPrim₋ y hy)
  have hM₊ : centeredMarkedSignedHalfMass R T₊ 1 u ≤
      C ^ (4 : ℝ) * centeredMarkedSignedHalfMass R T₊ 1 B :=
    centeredMarkedQuarterEstimate_to_mass hLp₊
  have hM₋ : centeredMarkedSignedHalfMass R T₋ (-1) (fun y ↦ u (-y)) ≤
      C ^ (4 : ℝ) * centeredMarkedSignedHalfMass R T₋ (-1) (fun y ↦ B (-y)) := by
    have hh := centeredMarkedQuarterEstimate_to_mass hLp₋
    change centeredMarkedSignedHalfMass R T₋ (-1) (fun y ↦ u (-y)) ≤
      C ^ (4 : ℝ) * centeredMarkedSignedHalfMass R T₋ (-1) (fun y ↦ -B (-y)) at hh
    simpa only [centeredMarkedSignedHalfMass, norm_neg] using hh
  let M := centeredMarkedRadialFourthMass R (fun x ↦ ENNReal.ofReal (‖u x‖ ^ 4))
  let N := centeredMarkedRadialFourthMass R (fun x ↦ ENNReal.ofReal (‖B x‖ ^ 4))
  have hMass : M ≤ C ^ (4 : ℝ) * N := by
    dsimp only [M, N]
    rw [centeredMarkedRadialFourthMass_split upper node hR0 u,
      centeredMarkedRadialFourthMass_split upper node hR0 B, mul_add]
    exact add_le_add hM₋ hM₊
  change M ^ (1 / 4 : ℝ) ≤ C * N ^ (1 / 4 : ℝ)
  calc
    _ ≤ (C ^ (4 : ℝ) * N) ^ (1 / 4 : ℝ) := ENNReal.rpow_le_rpow hMass (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one]

private theorem centeredMarkedRadialFourthMass_congr_ae
    {R : ℝ} {f g : ℝ → ℝ≥0∞}
    (hfg : f =ᵐ[(volume : Measure ℝ).restrict (centeredMarkedRadialBand R)] g) :
    centeredMarkedRadialFourthMass R f = centeredMarkedRadialFourthMass R g := by
  unfold centeredMarkedRadialFourthMass
  apply lintegral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Equality of radial inputs almost everywhere on the actual retained
band suffices for equality of the original physical fourth masses.
No value of either input off the retained radial band is read. -/
private theorem centeredOriginalDeltaPhysicalFourthMass_congr_ae
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) (δ : ℝ) {f g : ℝ → ℝ≥0∞}
    (hfg : f =ᵐ[(volume : Measure ℝ).restrict (centeredMarkedRadialBand R)] g) :
    centeredOriginalDeltaPhysicalFourthMass upper node R δ f =
      centeredOriginalDeltaPhysicalFourthMass upper node R δ g := by
  unfold centeredOriginalDeltaPhysicalFourthMass
  rw [lintegral_markedRegularizedBand_centered upper node hR
    (fun z ↦ ENNReal.ofReal (discNeckWeight δ z ^ 4) * f (centeredOriginalPhysicalClock upper node R z)),
    lintegral_markedRegularizedBand_centered upper node hR
    (fun z ↦ ENNReal.ofReal (discNeckWeight δ z ^ 4) * g (centeredOriginalPhysicalClock upper node R z)),
    centeredOriginalBand_eq_prod]
  apply lintegral_congr_ae
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hPair : ∀ᵐ q : Point ∂((volume : Measure ℝ).restrict (centeredMarkedRadialBand R)).prod
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)), f q.1 = g q.1 :=
    (quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict (centeredMarkedRadialBand R))
      (ν := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi))).ae hfg
  filter_upwards [hPair] with q hq
  rcases q with ⟨x,θ⟩
  simp only [centeredOriginalClock_polar upper node hR]
  exact congrArg (fun t : ℝ≥0∞ ↦
    ENNReal.ofReal (markedLogAnnulusDensity upper node R (centeredBandAffine R (x,θ))) *
      (ENNReal.ofReal (discNeckWeight δ (centeredBandPolar upper node R (x,θ)) ^ 4) * t)) hq

/-- The interval primitive furnished by the fixed-scale completed mean
suffices for the actual node's δ-weighted physical fourth-root estimate. -/
private theorem centeredOriginalDeltaPhysicalFourthRoot_le_of_intervalPrimitive
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (δ : ℝ)
    (m B : ℝ → ℝ) (hB : IntegrableOn B (centeredMarkedRadialBand R))
    (hFTC : ∀ x ∈ centeredMarkedRadialBand R, m x - m 0 = ∫ t in 0..x, B t) :
    centeredOriginalDeltaPhysicalFourthMass upper node R δ
        (fun x ↦ ENNReal.ofReal (‖m x - m 0‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      (ENNReal.ofReal (Real.exp (|δ| * (centeredMarkedRawUpper R - centeredMarkedRawLower R))) *
          (2 * ENNReal.ofReal (Real.sqrt 6))) *
        centeredOriginalDeltaPhysicalFourthMass upper node R δ
          (fun x ↦ ENNReal.ofReal (‖B x‖ ^ 4)) ^ (1 / 4 : ℝ) := by
  let I := centeredMarkedRadialBand R
  let μ := (volume : Measure ℝ).restrict I
  let f (x : ℝ) := ENNReal.ofReal (‖m x - m 0‖ ^ 4)
  let g (x : ℝ) := ENNReal.ofReal (‖B x‖ ^ 4)
  let C : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.sqrt 6)
  have hR := markedAC_R_pos hR0
  have hI : MeasurableSet I := centeredMarkedRadialBand_measurable R
  let a := -MarkedRegularizedBand.cutBandMinus R
  let b := MarkedRegularizedBand.cutBandPlus R
  obtain ⟨h₋, h₊⟩ := MarkedRegularizedBand.cutBand_halves_nonneg hR0
  have ha : a ≤ 0 := neg_nonpos.mpr h₋
  have hb : 0 ≤ b := h₊
  have hIeq : I = uIcc a b :=
    (centeredMarkedRadialBand_eq_cut upper node hR).trans (uIcc_of_le (ha.trans hb)).symm
  have hBu : IntegrableOn B (uIcc a b) := by
    rw [← hIeq]
    exact hB
  have h0 : (0 : ℝ) ∈ uIcc a b := mem_uIcc_of_le ha hb
  have hContPrim : ContinuousOn (fun x : ℝ ↦ ∫ t in 0..x, B t) I := by
    rw [hIeq]
    exact intervalIntegral.continuousOn_primitive_interval' hBu.intervalIntegrable h0
  have hEq : EqOn (fun x : ℝ ↦ m x - m 0) (fun x : ℝ ↦ ∫ t in 0..x, B t) I := hFTC
  have hm' : AEMeasurable (fun x ↦ m x - m 0) μ :=
    ((hContPrim.congr hEq).aestronglyMeasurable hI).aemeasurable
  have hB' : AEMeasurable B μ := hB.aestronglyMeasurable.aemeasurable
  have hfAE : AEMeasurable f μ :=
    ((continuous_norm.measurable.comp_aemeasurable hm').pow_const (4 : ℕ)).ennreal_ofReal
  have hgAE : AEMeasurable g μ :=
    ((continuous_norm.measurable.comp_aemeasurable hB').pow_const (4 : ℕ)).ennreal_ofReal
  let F := I.indicator (hfAE.mk f)
  let G := I.indicator (hgAE.mk g)
  have hF : Measurable F := hfAE.measurable_mk.indicator hI
  have hG : Measurable G := hgAE.measurable_mk.indicator hI
  have hMem : ∀ᵐ x ∂μ, x ∈ I := ae_restrict_mem (μ := (volume : Measure ℝ)) hI
  have hf : f =ᵐ[μ] F := by
    filter_upwards [hfAE.ae_eq_mk, hMem] with x hx hxI
    rw [F, indicator_of_mem hxI]
    exact hx
  have hg : g =ᵐ[μ] G := by
    filter_upwards [hgAE.ae_eq_mk, hMem] with x hx hxI
    rw [G, indicator_of_mem hxI]
    exact hx
  have hScalar := centeredMarkedRadialFourthMass_le_of_intervalPrimitive upper node hR0 m B hB hFTC
  change centeredMarkedRadialFourthMass R f ^ (1 / 4 : ℝ) ≤
    C * centeredMarkedRadialFourthMass R g ^ (1 / 4 : ℝ) at hScalar
  rw [centeredMarkedRadialFourthMass_congr_ae hf, centeredMarkedRadialFourthMass_congr_ae hg] at hScalar
  change centeredOriginalDeltaPhysicalFourthMass upper node R δ f ^ (1 / 4 : ℝ) ≤
    (ENNReal.ofReal (Real.exp (|δ| * (centeredMarkedRawUpper R - centeredMarkedRawLower R))) * C) *
      centeredOriginalDeltaPhysicalFourthMass upper node R δ g ^ (1 / 4 : ℝ)
  rw [centeredOriginalDeltaPhysicalFourthMass_congr_ae upper node hR δ hf,
    centeredOriginalDeltaPhysicalFourthMass_congr_ae upper node hR δ hg]
  exact centeredOriginalDeltaPhysicalFourthRootTransfer upper node hR0 δ F G hF hG C hScalar

/-- Average the literal radial gradient from the two measured first-jet
slots of the fixed-scale chart. This is not a forcing or flux expression. -/
def centeredOriginalMeasuredRadialMeanDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node R δ : ℝ) (ℓ : E →L[ℝ] ℝ)
    (jₛ jₜ : Point → E) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in Ioo (0 : ℝ) Real.pi,
    let z := centeredBandPolar upper node R (x,θ)
    let a := faceSourceFactor upper node (Real.exp (-3 * R)) z
    sideSign upper * (centeredMarkedRawRadius R x / (a * discNeckWeight δ z)) *
      ℓ (Real.cos θ • jₛ z + Real.sin θ • jₜ z)

/-- On the actual marked band, the canonical radial mean centered at its
own value is bounded in the original physical δ-weighted fourth norm by the
literal fixed-scale measured radial gradient. The supplied interval identity
is the canonical AC readback, not a pointwise derivative hypothesis. -/
theorem centeredOriginalDeltaPhysicalFourthRoot_le_of_measuredRadialPrimitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (δ : ℝ)
    (ℓ : E →L[ℝ] ℝ) (jₛ jₜ : Point → E) (m : ℝ → ℝ)
    (hB : IntegrableOn (centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ)
      (centeredMarkedRadialBand R))
    (hFTC : ∀ x ∈ centeredMarkedRadialBand R, m x - m 0 =
      ∫ t in 0..x, centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ t) :
    centeredOriginalDeltaPhysicalFourthMass upper node R δ
        (fun x ↦ ENNReal.ofReal (‖m x - m 0‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      (ENNReal.ofReal (Real.exp (|δ| * (centeredMarkedRawUpper R - centeredMarkedRawLower R))) *
          (2 * ENNReal.ofReal (Real.sqrt 6))) *
        centeredOriginalDeltaPhysicalFourthMass upper node R δ
          (fun x ↦ ENNReal.ofReal
            (‖centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ x‖ ^ 4)) ^
            (1 / 4 : ℝ) :=
  centeredOriginalDeltaPhysicalFourthRoot_le_of_intervalPrimitive upper node hR0 δ m
    (centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ) hB hFTC

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredOriginalDeltaPhysicalFourthRoot_le_of_measuredRadialPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredOriginalDeltaPhysicalFourthRoot_le_of_measuredRadialPrimitive
