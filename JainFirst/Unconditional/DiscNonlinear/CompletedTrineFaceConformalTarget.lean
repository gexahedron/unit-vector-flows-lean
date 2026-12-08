module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalDiagonal
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds
public import JainFirst.WeightLpEquiv

/-!
# The encoded residual and the literal conformal L⁴ density

The physical residual itself is multiplied by a in the conformal source
frame. Multiplication by a^{-1/2} identifies its L⁴ space for a^{-2}dμ
isometrically with ordinary L⁴; together these give the a^{1/2} encoder.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Simplification13 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict JainFirst.Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem faceScalar_field_memLp {k : Point → ℝ} (hk : Continuous k)
    {M : ℝ} (hM : ∀ z, |k z| ≤ M) :
    MemLp (fun z ↦ k z • ContinuousLinearMap.id ℝ E) ∞ ν := by
  apply memLp_top_of_bound (hk.smul continuous_const).aestronglyMeasurable M
  filter_upwards with z
  change ‖k z • ContinuousLinearMap.id ℝ E‖ ≤ M
  rw [norm_smul, Real.norm_eq_abs]
  exact ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
    (abs_nonneg _)).trans (by simpa only [mul_one] using hM z))

/-- The measured physical residual is encoded by a bounded invertible
pointwise multiplier. Its inverse is local in the given positive scale. -/
def faceTargetLpEquiv {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M) :
    StripLp (E := E) 4 ≃L[ℝ] StripLp (E := E) 4 :=
  let hp (z : Point) := hm.trans_le (hlo z)
  fieldMultiplyEquiv
    (faceScalar_field_memLp hk (fun z ↦ (abs_of_pos (hp z)).symm ▸ hhi z))
    (faceScalar_field_memLp (hk.inv₀ fun z ↦ (hp z).ne')
      (fun z ↦ (abs_of_pos (inv_pos.mpr (hp z))).symm ▸
        (inv_le_inv₀ (hp z) hm).2 (hlo z)))
    (fun z v ↦ by simp [smul_smul, (hp z).ne'])
    (fun z v ↦ by simp [smul_smul, (hp z).ne'])

theorem faceTargetLpEquiv_ae {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M)
    (u : StripLp (E := E) 4) :
    faceTargetLpEquiv hk hm hlo hhi u =ᵐ[ν] fun z ↦ k z • u z := by
  unfold faceTargetLpEquiv
  have h := fieldMultiply_ae (faceScalar_field_memLp (E := E) hk
    (fun z ↦ (abs_of_pos (hm.trans_le (hlo z))).symm ▸ hhi z)) u
  filter_upwards [h] with z hz
  exact hz.trans (by simp only [smul_apply, ContinuousLinearMap.id_apply])

def faceMeasureRoot (upper : Bool) (node ε : ℝ) (z : Point) : ℝ :=
  (Real.sqrt (faceSourceFactor upper node ε z))⁻¹

/-- The precise conformal density at p=4, encoded with the root used by
the existing isometry. The density is not part of the end weight. -/
def faceConformalMeasure (upper : Bool) (node ε : ℝ) : Measure Point :=
  Measure.withDensity ν (fun z ↦ ‖faceMeasureRoot upper node ε z‖ₑ ^ (4 : ℝ≥0∞).toReal)

theorem faceMeasureRoot_fourthPower (upper : Bool) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) (z : Point) :
    ‖faceMeasureRoot upper node ε z‖ₑ ^ (4 : ℝ≥0∞).toReal =
      ENNReal.ofReal (conformalDensity ε (JainFirst.NativeDiscFacePreglue.sideCoordinate upper node z)) := by
  let a := faceSourceFactor upper node ε z
  have ha : 0 < a := faceSourceFactor_pos upper node hε z
  have hk : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  change ‖(Real.sqrt a)⁻¹‖ₑ ^ (4 : ℝ≥0∞).toReal = ENNReal.ofReal (a⁻¹ ^ 2)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hk)]
  norm_num only [ENNReal.toReal_ofNat]
  change ENNReal.ofReal (Real.sqrt a)⁻¹ ^ ((4 : ℕ) : ℝ) = _
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (inv_nonneg.mpr hk.le) 4]
  congr 1
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, inv_pow, Real.sq_sqrt ha.le]

theorem faceConformalMeasure_exact (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    faceConformalMeasure upper node ε = Measure.withDensity ν (fun z ↦ ENNReal.ofReal
      (conformalDensity ε (JainFirst.NativeDiscFacePreglue.sideCoordinate upper node z))) := by
  exact congrArg (Measure.withDensity ν) (funext (faceMeasureRoot_fourthPower upper node hε))

/-- Isometric density identification, separate from the bounded
fixed-scale change of source completion. -/
def faceConformalLpIsometry (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Lp E 4 (faceConformalMeasure upper node ε) ≃ₗᵢ[ℝ] StripLp (E := E) 4 :=
  weightLpEquiv (K := ℝ) (V := E) (μ := ν) (p := 4)
    (w := faceMeasureRoot upper node ε) (by norm_num)
    (((Real.continuous_sqrt.comp (faceSourceFactor_smooth upper node hε).continuous).inv₀
      (fun z ↦ (Real.sqrt_pos.2 (faceSourceFactor_pos upper node hε z)).ne')).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ inv_ne_zero (Real.sqrt_pos.2
      (faceSourceFactor_pos upper node hε z)).ne')

/-- The factor encoding the conformal residual in flat L⁴ coordinates. -/
def faceSqrtFactor (upper : Bool) (node ε : ℝ) (z : Point) : ℝ :=
  Real.sqrt (faceSourceFactor upper node ε z)

theorem faceSqrtFactor_continuous (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (faceSqrtFactor upper node ε) :=
  Real.continuous_sqrt.comp (faceSourceFactor_smooth upper node hε).continuous

theorem faceSqrtFactor_pos (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (z : Point) :
    0 < faceSqrtFactor upper node ε z :=
  Real.sqrt_pos.2 (faceSourceFactor_pos upper node hε z)

theorem faceSqrtFactor_bounds (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (z : Point) :
    Real.sqrt (ε / (1 + ε)) ≤ faceSqrtFactor upper node ε z ∧ faceSqrtFactor upper node ε z ≤ 1 := by
  obtain ⟨hl, hu⟩ := faceSourceFactor_bounds upper node hε z
  exact ⟨Real.sqrt_le_sqrt hl, by simpa only [faceSqrtFactor, Real.sqrt_one] using Real.sqrt_le_sqrt hu⟩

theorem faceSqrtFactor_lower_pos {ε : ℝ} (hε : 0 < ε) :
    0 < Real.sqrt (ε / (1 + ε)) := by
  positivity

/-- On the measured target, this representation is multiplication of
the original residual by the physical conformal source frame factor a. -/
def faceMeasuredResidualEquiv (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    StripLp (E := E) 4 ≃L[ℝ] Lp E 4 (faceConformalMeasure upper node ε) :=
  (faceTargetLpEquiv (faceSqrtFactor_continuous upper node hε) (faceSqrtFactor_lower_pos hε)
    (fun z ↦ (faceSqrtFactor_bounds upper node hε z).1)
    (fun z ↦ (faceSqrtFactor_bounds upper node hε z).2)).trans
      (faceConformalLpIsometry upper node hε).symm.toContinuousLinearEquiv

theorem faceMeasuredResidualEquiv_ae (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : StripLp (E := E) 4) :
    faceMeasuredResidualEquiv upper node hε u =ᵐ[faceConformalMeasure upper node ε]
      fun z ↦ faceSourceFactor upper node ε z • u z := by
  let k := faceSqrtFactor upper node ε
  let e := faceTargetLpEquiv (E := E) (faceSqrtFactor_continuous upper node hε)
    (faceSqrtFactor_lower_pos hε) (fun z ↦ (faceSqrtFactor_bounds upper node hε z).1)
    (fun z ↦ (faceSqrtFactor_bounds upper node hε z).2)
  have hc : faceConformalMeasure upper node ε ≪ ν := withDensity_absolutelyContinuous _ _
  have he : e u =ᵐ[ν] fun z ↦ k z • u z := faceTargetLpEquiv_ae _ _ _ _ u
  have hw : AEStronglyMeasurable (faceMeasureRoot upper node ε) ν :=
    ((faceSqrtFactor_continuous upper node hε).inv₀
      (fun z ↦ (faceSqrtFactor_pos upper node hε z).ne')).aestronglyMeasurable
  have h₀ : ∀ᵐ z ∂ν, faceMeasureRoot upper node ε z ≠ 0 :=
    Eventually.of_forall fun z ↦ inv_ne_zero (faceSqrtFactor_pos upper node hε z).ne'
  have hm : (faceConformalLpIsometry upper node hε).symm (e u)
      =ᵐ[faceConformalMeasure upper node ε] fun z ↦ (faceMeasureRoot upper node ε z)⁻¹ • (e u) z :=
    (weightLpEquiv_symm_ae (K := ℝ) (V := E) (μ := ν) (p := 4)
      (w := faceMeasureRoot upper node ε) (by norm_num) hw h₀ (e u)).filter_mono hc.ae_le
  filter_upwards [hm, he.filter_mono hc.ae_le] with z h₁ h₂
  change ((faceConformalLpIsometry upper node hε).symm (e u)) z = _
  rw [h₁, h₂]
  change ((Real.sqrt (faceSourceFactor upper node ε z))⁻¹)⁻¹ •
      (Real.sqrt (faceSourceFactor upper node ε z) • u z) = _
  rw [inv_inv, smul_smul, ← pow_two, Real.sq_sqrt (faceSourceFactor_pos upper node hε z).le]

end JainFirst.Unconditional.DiscNonlinear.TrineFace
