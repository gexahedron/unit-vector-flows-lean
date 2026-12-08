module

public import JainFirst.Unconditional.DiscResidual.Coordinate
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalTarget
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Oriented logarithmic polar coordinates on the actual upper or lower
disc neck in the original real strip. The Jacobian is computed before
introducing the native conformal area factor. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => ℝ × ℝ

def discNeckLogRectangle : Set Point :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi

def discNeckLogRadius (R t : ℝ) : ℝ :=
  Real.exp (R * (t - 2))

def discNeckLogPolarInput (R : ℝ) (q : Point) : Point :=
  (discNeckLogRadius R q.1,q.2)

/-- This is a reparametrization of the same physical strip. In
particular it includes the sign on both coordinates at the top edge. -/
def discNeckLogPolar (upper : Bool) (node R : ℝ) (q : Point) : Point :=
  (node,sideTime upper) + sideSign upper • polarCoord.symm (discNeckLogPolarInput R q)

theorem discNeckLogRadius_pos (R t : ℝ) : 0 < discNeckLogRadius R t :=
  Real.exp_pos _

theorem discNeckLogRadius_window {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp (-2 * R) ≤ discNeckLogRadius R t ∧
      discNeckLogRadius R t ≤ Real.exp (-R) := by
  constructor
  · exact Real.exp_le_exp.mpr (show -2 * R ≤ R * (t - 2) from by
      nlinarith [mul_nonneg hR.le ht.1])
  · exact Real.exp_le_exp.mpr (show R * (t - 2) ≤ -R from by
      nlinarith [mul_nonneg hR.le (sub_nonneg.mpr ht.2)])

private theorem sideSign_ne_zero (upper : Bool) : sideSign upper ≠ 0 := by
  cases upper <;> simp [sideSign]

theorem discNeckLogPolar_sideCoordinate (upper : Bool) (node R : ℝ) (q : Point) :
    sideCoordinate upper node (discNeckLogPolar upper node R q) =
      Complex.polarCoord.symm (discNeckLogPolarInput R q) := by
  unfold discNeckLogPolar
  apply Complex.ext <;> cases upper <;>
    simp [sideCoordinate,sideSign,sideTime,polarCoord_symm_apply,Complex.polarCoord_symm_apply]

theorem discNeckLogPolar_sideCoordinate_norm (upper : Bool) (node R : ℝ) (q : Point) :
    ‖sideCoordinate upper node (discNeckLogPolar upper node R q)‖ = discNeckLogRadius R q.1 := by
  rw [discNeckLogPolar_sideCoordinate,Complex.norm_polarCoord_symm]
  exact abs_of_pos (discNeckLogRadius_pos R q.1)

theorem discNeckLogPolar_injOn (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) :
    InjOn (discNeckLogPolar upper node R) discNeckLogRectangle := by
  intro p hp q hq h
  have hEq : polarCoord.symm (discNeckLogPolarInput R p) =
      polarCoord.symm (discNeckLogPolarInput R q) :=
    (smul_right_injective (M := Point) (sideSign_ne_zero upper)) (add_left_cancel h)
  have hmem (r : Point) (hr : r ∈ discNeckLogRectangle) :
      discNeckLogPolarInput R r ∈ polarCoord.target := by
    rw [polarCoord_target]
    have hθ : -Real.pi < r.2 := by linarith [show 0 < r.2 from hr.2.1,Real.pi_pos]
    exact ⟨discNeckLogRadius_pos R r.1,hθ,hr.2.2⟩
  have hin := polarCoord.symm.injOn (hmem p hp) (hmem q hq) hEq
  have hs := Real.exp_injective (congrArg Prod.fst hin)
  have hs' : p.1 - 2 = q.1 - 2 := mul_left_cancel₀ hR.ne'
    (show R * (p.1 - 2) = R * (q.1 - 2) from hs)
  have hθ := congrArg (fun x : Point ↦ x.2) hin
  change p.2 = q.2 at hθ
  exact Prod.ext (by linarith) hθ

/-- The angle and normalized logarithmic coordinate are recovered
without another orientation or source normalization. -/
theorem discNeckLogPolar_inverseCoordinates
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) {q : Point} (hq : q ∈ discNeckLogRectangle) :
    let ζ := sideCoordinate upper node (discNeckLogPolar upper node R q)
    (Real.log ‖ζ‖ / R + 2, ζ.arg) = q := by
  have hmem : discNeckLogPolarInput R q ∈ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    have hθ : -Real.pi < q.2 := by linarith [show 0 < q.2 from hq.2.1,Real.pi_pos]
    exact ⟨discNeckLogRadius_pos R q.1,hθ,hq.2.2⟩
  have hArg := congrArg Prod.snd (Complex.polarCoord.right_inv hmem)
  rw [Complex.polarCoord_apply] at hArg
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [discNeckLogPolar_sideCoordinate_norm,discNeckLogRadius,Real.log_exp]
    field_simp [hR.ne']; ring
  · dsimp only
    rw [discNeckLogPolar_sideCoordinate]
    exact hArg

theorem discNeckLogPolar_angular_edges (upper : Bool) (node R s : ℝ) :
    (discNeckLogPolar upper node R (s,0)).2 = sideTime upper ∧
      (discNeckLogPolar upper node R (s,Real.pi)).2 = sideTime upper := by
  simp [discNeckLogPolar,discNeckLogPolarInput,polarCoord_symm_apply]

theorem discNeckLogPolar_mapsTo_openStrip (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) :
    MapsTo (discNeckLogPolar upper node R) discNeckLogRectangle Floer.openStrip := by
  intro q hq
  have hr : 0 < discNeckLogRadius R q.1 := discNeckLogRadius_pos R q.1
  have hr1 : discNeckLogRadius R q.1 < 1 :=
    ((discNeckLogRadius_window hR (Ioo_subset_Icc_self hq.1)).2).trans_lt
      (Real.exp_lt_one_iff.2 (neg_neg_of_pos hR))
  have hs : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2
  have hm : 0 < discNeckLogRadius R q.1 * Real.sin q.2 := mul_pos hr hs
  have hm1 : discNeckLogRadius R q.1 * Real.sin q.2 < 1 :=
    (mul_le_of_le_one_right hr.le (Real.sin_le_one _)).trans_lt hr1
  cases upper
  · simpa [Floer.openStrip,discNeckLogPolar,discNeckLogPolarInput,sideSign,sideTime,
      polarCoord_symm_apply] using And.intro hm hm1
  · simpa [Floer.openStrip,discNeckLogPolar,discNeckLogPolarInput,sideSign,sideTime,
      polarCoord_symm_apply,sub_eq_add_neg] using
      (show 0 < 1 - discNeckLogRadius R q.1 * Real.sin q.2 ∧
        1 - discNeckLogRadius R q.1 * Real.sin q.2 < 1 from ⟨by linarith, by linarith⟩)

theorem contDiff_discNeckLogPolar (upper : Bool) (node R : ℝ) :
    ContDiff ℝ ∞ (discNeckLogPolar upper node R) := by
  have hr : ContDiff ℝ ∞ (fun q : Point ↦ discNeckLogRadius R q.1) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  have hcos : ContDiff ℝ ∞ (fun q : Point ↦ Real.cos q.2) := Real.contDiff_cos.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun q : Point ↦ Real.sin q.2) := Real.contDiff_sin.comp contDiff_snd
  change ContDiff ℝ ∞ (fun q : Point ↦ (node,sideTime upper) +
    sideSign upper • polarCoord.symm (discNeckLogPolarInput R q))
  simpa only [polarCoord_symm_apply,discNeckLogPolarInput] using
    contDiff_const.add (((hr.mul hcos).prodMk (hr.mul hsin)).const_smul (sideSign upper))

private def discNeckLogPolarInputDerivative (R : ℝ) (p : Point) : Point →L[ℝ] Point :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (R * discNeckLogRadius R p.1)).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

private theorem hasFDerivAt_discNeckLogPolarInput (R : ℝ) (p : Point) :
    HasFDerivAt (discNeckLogPolarInput R) (discNeckLogPolarInputDerivative R p) p := by
  have hf := (Real.hasDerivAt_exp (R * (p.1 - 2))).comp p.1
    (((hasDerivAt_id p.1).sub_const 2).const_mul R)
  have hF : HasDerivAt (discNeckLogRadius R) (R * discNeckLogRadius R p.1) p.1 := by
    unfold discNeckLogRadius
    simpa only [Function.comp_def,id,mul_one,mul_comm] using hf
  have hprod := HasFDerivAt.prodMap (p := p) hF.hasFDerivAt (hasFDerivAt_id p.2)
  change HasFDerivAt (Prod.map (discNeckLogRadius R) id)
    (discNeckLogPolarInputDerivative R p) p
  exact hprod

private theorem discNeckLogPolarInputDerivative_det (R : ℝ) (p : Point) :
    (discNeckLogPolarInputDerivative R p).det = R * discNeckLogRadius R p.1 := by
  rw [discNeckLogPolarInputDerivative,ContinuousLinearMap.det,ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap]
  simp

private def discNeckLogPolarDerivative (upper : Bool) (R : ℝ) (p : Point) : Point →L[ℝ] Point :=
  sideSign upper • (fderivPolarCoordSymm (discNeckLogPolarInput R p)).comp
    (discNeckLogPolarInputDerivative R p)

private theorem hasFDerivAt_discNeckLogPolar (upper : Bool) (node R : ℝ) (p : Point) :
    HasFDerivAt (discNeckLogPolar upper node R) (discNeckLogPolarDerivative upper R p) p :=
  (((hasFDerivAt_polarCoord_symm (discNeckLogPolarInput R p)).comp p
    (hasFDerivAt_discNeckLogPolarInput R p)).const_smul (sideSign upper)).const_add
      (node,sideTime upper)

private theorem discNeckLogPolarDerivative_det (upper : Bool) (R : ℝ) (p : Point) :
    (discNeckLogPolarDerivative upper R p).det = R * (discNeckLogRadius R p.1) ^ 2 := by
  let A := fderivPolarCoordSymm (discNeckLogPolarInput R p)
  let B := discNeckLogPolarInputDerivative R p
  have hs : sideSign upper ^ Module.finrank ℝ Point = 1 := by
    cases upper <;> norm_num [sideSign,Module.finrank_prod]
  have hDet : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _
  calc
    _ = (sideSign upper) ^ Module.finrank ℝ Point * (A.comp B).det := by
      change ((sideSign upper) • (A.comp B)).det = _
      exact LinearMap.det_smul _ _
    _ = _ := by
      rw [hs,one_mul,hDet]
      change (fderivPolarCoordSymm (discNeckLogPolarInput R p)).det *
        (discNeckLogPolarInputDerivative R p).det = _
      rw [det_fderivPolarCoordSymm,discNeckLogPolarInputDerivative_det]
      change discNeckLogRadius R p.1 * (R * discNeckLogRadius R p.1) =
        R * (discNeckLogRadius R p.1) ^ 2
      ring

private theorem discNeckLogPolarDerivative_directions
    (upper : Bool) (R : ℝ) (p : Point) :
    discNeckLogPolarDerivative upper R p (1,0) =
      (sideSign upper * R * discNeckLogRadius R p.1) • (Real.cos p.2,Real.sin p.2) ∧
    discNeckLogPolarDerivative upper R p (0,1) =
      (sideSign upper * discNeckLogRadius R p.1) • (-Real.sin p.2,Real.cos p.2) := by
  unfold discNeckLogPolarDerivative discNeckLogPolarInputDerivative fderivPolarCoordSymm
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  constructor <;> apply Prod.ext <;>
    simp [discNeckLogPolarInput,ContinuousLinearMap.coe_prodMap',smul_eq_mul] <;> ring

/-- Longitudinal and angular derivatives of the same original physical
map. The scalar R appears only in the long normalized direction. -/
theorem discNeckLogPolar_pullback_firstJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point → E) (hu : ContDiffOn ℝ 1 u Floer.closedStrip)
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) {q : Point}
    (hq : q ∈ discNeckLogRectangle) :
    let p := discNeckLogPolar upper node R
    let A := fderivWithin ℝ u Floer.closedStrip (p q)
    let r := discNeckLogRadius R q.1
    let s := sideSign upper
    fderiv ℝ (u ∘ p) q (1,0) =
      (s * R * r) • (Real.cos q.2 • A (1,0) + Real.sin q.2 • A (0,1)) ∧
    fderiv ℝ (u ∘ p) q (0,1) =
      (s * r) • (-Real.sin q.2 • A (1,0) + Real.cos q.2 • A (0,1)) := by
  let p := discNeckLogPolar upper node R
  have hOpen := discNeckLogPolar_mapsTo_openStrip upper node hR hq
  have hS : Floer.closedStrip ∈ 𝓝 (p q) :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hOpen)
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hDiff : DifferentiableAt ℝ u (p q) :=
    (hu.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hOpen)).differentiableAt hS
  have hD := (hDiff.hasFDerivAt.comp q (hasFDerivAt_discNeckLogPolar upper node R q)).fderiv
  dsimp only
  rw [fderivWithin_of_mem_nhds hS,hD]
  let A := fderiv ℝ u (p q)
  have hLin (x y : ℝ) : A (x,y) = x • A (1,0) + y • A (0,1) := by
    have he : (x,y) = x • ((1,0) : Point) + y • ((0,1) : Point) := by ext <;> simp
    conv_lhs => rw [he,map_add,map_smul,map_smul]
  obtain ⟨h1,h2⟩ := discNeckLogPolarDerivative_directions upper R q
  simp only [ContinuousLinearMap.comp_apply,h1,h2,map_smul]
  exact ⟨congrArg _ (hLin _ _),congrArg _ (hLin _ _)⟩

theorem discNeckLogPolar_volume_change
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) (f : Point → E) :
    (∫ z in discNeckLogPolar upper node R '' discNeckLogRectangle, f z) =
      ∫ q in discNeckLogRectangle,
        (R * (discNeckLogRadius R q.1) ^ 2) • f (discNeckLogPolar upper node R q) := by
  have hQ : MeasurableSet discNeckLogRectangle := measurableSet_Ioo.prod measurableSet_Ioo
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hQ
    (fun q _ ↦ (hasFDerivAt_discNeckLogPolar upper node R q).hasFDerivWithinAt)
    (discNeckLogPolar_injOn upper node hR)]
  apply setIntegral_congr_fun hQ
  intro q _
  change |(discNeckLogPolarDerivative upper R q).det| • f (discNeckLogPolar upper node R q) =
    (R * discNeckLogRadius R q.1 ^ 2) • f (discNeckLogPolar upper node R q)
  rw [discNeckLogPolarDerivative_det,abs_of_nonneg (by positivity)]

/-- No measure proxy: this is the pushforward identity for *the same*
conformal measure used by the original measured derivative. -/
theorem discNeckLogPolar_conformal_change
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (f : Point → E) :
    let p := discNeckLogPolar upper node R
    (∫ z in p '' discNeckLogRectangle, f z ∂faceConformalMeasure upper node ε) =
      ∫ q in discNeckLogRectangle,
        (R * (discNeckLogRadius R q.1 / faceSourceFactor upper node ε (p q)) ^ 2) • f (p q) := by
  let p := discNeckLogPolar upper node R
  let N := p '' discNeckLogRectangle
  let g (z : Point) := conformalDensity ε (sideCoordinate upper node z)
  have hQ : MeasurableSet discNeckLogRectangle := measurableSet_Ioo.prod measurableSet_Ioo
  have hN : MeasurableSet N := hQ.image_of_continuousOn_injOn
    (fun q _ ↦ (hasFDerivAt_discNeckLogPolar upper node R q).continuousAt.continuousWithinAt)
    (discNeckLogPolar_injOn upper node hR)
  have hNS : N ⊆ Floer.openStrip := (discNeckLogPolar_mapsTo_openStrip upper node hR).image_subset
  have hg : Continuous g := (contDiff_conformalDensity hε).continuous.comp
    (sideCoordinate_contDiff upper node).continuous
  change (∫ z in N, f z ∂faceConformalMeasure upper node ε) = _
  rw [faceConformalMeasure_exact upper node hε,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hg.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hN]
  have hDensity (z : Point) : (ENNReal.ofReal (g z)).toReal = g z :=
    ENNReal.toReal_ofReal (sq_nonneg _)
  simp only [hDensity]
  change (∫ z, g z • f z ∂((volume : Measure Point).restrict Floer.openStrip).restrict N) = _
  rw [Measure.restrict_restrict_of_subset hNS,discNeckLogPolar_volume_change upper node hR]
  apply setIntegral_congr_fun hQ
  intro q _
  change (R * (discNeckLogRadius R q.1) ^ 2) • (g (p q) • f (p q)) = _
  rw [smul_smul]
  change (R * (discNeckLogRadius R q.1) ^ 2 *
    (faceSourceFactor upper node ε (p q))⁻¹ ^ 2) • f (p q) = _
  congr 1
  rw [div_eq_mul_inv,mul_pow]
  ring

def discNeckPhysicalWindow (upper : Bool) (node R : ℝ) : Set Point :=
  discNeckLogPolar upper node R '' discNeckLogRectangle

theorem discNeckPhysicalWindow_measurable (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) :
    MeasurableSet (discNeckPhysicalWindow upper node R) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn
    (fun q _ ↦ (hasFDerivAt_discNeckLogPolar upper node R q).continuousAt.continuousWithinAt)
    (discNeckLogPolar_injOn upper node hR)

theorem discNeckLogPolar_mapsTo_closedStrip (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) :
    MapsTo (discNeckLogPolar upper node R)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) Floer.closedStrip := by
  intro q hq
  have hr : 0 ≤ discNeckLogRadius R q.1 := (discNeckLogRadius_pos R q.1).le
  have hr1 : discNeckLogRadius R q.1 ≤ 1 :=
    (discNeckLogRadius_window hR hq.1).2.trans (Real.exp_le_one_iff.2 (neg_nonpos.mpr hR.le))
  have hs : 0 ≤ Real.sin q.2 := Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2
  have hm : 0 ≤ discNeckLogRadius R q.1 * Real.sin q.2 := mul_nonneg hr hs
  have hm1 : discNeckLogRadius R q.1 * Real.sin q.2 ≤ 1 :=
    (mul_le_of_le_one_right hr (Real.sin_le_one _)).trans hr1
  cases upper
  · simpa [Floer.closedStrip,discNeckLogPolar,discNeckLogPolarInput,sideSign,sideTime,
      polarCoord_symm_apply] using And.intro hm hm1
  · simpa [Floer.closedStrip,discNeckLogPolar,discNeckLogPolarInput,sideSign,sideTime,
      polarCoord_symm_apply,sub_eq_add_neg] using
      (show 0 ≤ 1 - discNeckLogRadius R q.1 * Real.sin q.2 ∧
        1 - discNeckLogRadius R q.1 * Real.sin q.2 ≤ 1 from ⟨by linarith, by linarith⟩)

/-- Exact jets extend continuously to the two actual angular traces.
Only derivatives within the closed strip are used at these edges. -/
theorem discNeckLogPolar_pullback_within_firstJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point → E) (hu : ContDiffOn ℝ 1 u Floer.closedStrip)
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) {q : Point}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) :
    let p := discNeckLogPolar upper node R
    let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi
    let A := fderivWithin ℝ u Floer.closedStrip (p q)
    let r := discNeckLogRadius R q.1
    let s := sideSign upper
    fderivWithin ℝ (u ∘ p) K q (1,0) =
      (s * R * r) • (Real.cos q.2 • A (1,0) + Real.sin q.2 • A (0,1)) ∧
    fderivWithin ℝ (u ∘ p) K q (0,1) =
      (s * r) • (-Real.sin q.2 • A (1,0) + Real.cos q.2 • A (0,1)) := by
  let p := discNeckLogPolar upper node R
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi
  have hMaps := discNeckLogPolar_mapsTo_closedStrip upper node hR
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc Real.pi_pos)
  let A := fderivWithin ℝ u Floer.closedStrip (p q)
  have hD : fderivWithin ℝ (u ∘ p) K q = A.comp (discNeckLogPolarDerivative upper R q) :=
    (((hu.differentiableOn one_ne_zero _ (hMaps hq)).hasFDerivWithinAt).comp q
      (hasFDerivAt_discNeckLogPolar upper node R q).hasFDerivWithinAt hMaps).fderivWithin
      (hK _ hq)
  have hLin (x y : ℝ) : A (x,y) = x • A (1,0) + y • A (0,1) := by
    have he : (x,y) = x • ((1,0) : Point) + y • ((0,1) : Point) := by ext <;> simp
    conv_lhs => rw [he,map_add,map_smul,map_smul]
  obtain ⟨h₁,h₂⟩ := discNeckLogPolarDerivative_directions upper R q
  dsimp only
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply,h₁,h₂,map_smul]
  exact ⟨congrArg _ (hLin _ _),congrArg _ (hLin _ _)⟩

theorem discNeckPhysicalWindow_conformal_finite (upper : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    faceConformalMeasure upper node ε (discNeckPhysicalWindow upper node R) < ⊤ := by
  let p := discNeckLogPolar upper node R
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi
  let μ := faceConformalMeasure upper node ε
  have hp : Continuous p := continuous_iff_continuousAt.2 fun z ↦
    (hasFDerivAt_discNeckLogPolar upper node R z).continuousAt
  let : IsLocallyFiniteMeasure μ := by
    dsimp only [μ]
    rw [faceConformalMeasure_exact upper node hε]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      ((contDiff_conformalDensity hε).continuous.comp (sideCoordinate_contDiff upper node).continuous)
  have hK : IsCompact (p '' K) := (isCompact_Icc.prod isCompact_Icc).image hp
  have hN : discNeckPhysicalWindow upper node R ⊆ p '' K := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q,⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩,rfl⟩
  exact (measure_mono hN).trans_lt (hK.measure_lt_top (μ := μ))

theorem discNeckLogPolar_ratio (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    {q : Point} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) :
    let ε := Real.exp (-3 * R)
    let a := faceSourceFactor upper node ε (discNeckLogPolar upper node R q)
    let r := discNeckLogRadius R q.1
    (1 / 2 ≤ a / r ∧ a / r ≤ 2) ∧ (1 / 2 ≤ r / a ∧ r / a ≤ 2) := by
  let p := discNeckLogPolar upper node R q
  let ε := Real.exp (-3 * R)
  let r := discNeckLogRadius R q.1
  let a := faceSourceFactor upper node ε p
  have hε : 0 < ε := Real.exp_pos _
  have hζ : ‖sideCoordinate upper node p‖ = r := discNeckLogPolar_sideCoordinate_norm _ _ _ _
  have hW := discNeckLogRadius_window hR hq.1
  have hIn : ε ≤ ‖sideCoordinate upper node p‖ := by
    rw [hζ]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hW.1
  have hOut : ‖sideCoordinate upper node p‖ ≤ 1 / 8 := by
    rw [hζ]
    exact hW.2.trans hHead.le
  have ha : 0 < a := faceSourceFactor_pos upper node hε p
  have hr : 0 < r := discNeckLogRadius_pos R q.1
  have hA := discAnnulus_faceSourceFactor_div_radius upper node hε hIn hOut
  rw [hζ] at hA
  change (1 / 2 ≤ a / r ∧ a / r ≤ 2) ∧ (1 / 2 ≤ r / a ∧ r / a ≤ 2)
  refine ⟨hA, (le_div_iff₀ ha).2 ?_, (div_le_iff₀ ha).2 ?_⟩
  · linarith [(div_le_iff₀ hr).1 hA.2]
  · linarith [(le_div_iff₀ hr).1 hA.1]

theorem discNeckLogRectangle_volume : (volume : Measure Point) discNeckLogRectangle =
    ENNReal.ofReal Real.pi := by
  rw [discNeckLogRectangle,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,
    Real.volume_Ioo,sub_zero,sub_zero,ENNReal.ofReal_one,one_mul]

/-- The fixed original conformal window mass grows at most linearly
in the logarithmic width; no cutoff measure or comparable global norm
is substituted for the original measure. -/
theorem discNeckPhysicalWindow_conformal_mass_le (upper : Bool) (node : ℝ) {R : ℝ}
    (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8) :
    (faceConformalMeasure upper node (Real.exp (-3 * R))).real
      (discNeckPhysicalWindow upper node R) ≤ 4 * Real.pi * R := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let μ := faceConformalMeasure upper node ε
  let f := fun q : Point ↦ R * (discNeckLogRadius R q.1 /
    faceSourceFactor upper node ε (p q)) ^ 2
  have hε : 0 < ε := Real.exp_pos _
  have hRect : MeasurableSet discNeckLogRectangle := measurableSet_Ioo.prod measurableSet_Ioo
  have hVol : (volume : Measure Point) discNeckLogRectangle < ⊤ := by
    rw [discNeckLogRectangle_volume]; exact ENNReal.ofReal_lt_top
  have hf : ∀ q ∈ discNeckLogRectangle, 0 ≤ f q ∧ f q ≤ 4 * R := by
    intro q hq
    obtain ⟨_,hr⟩ := discNeckLogPolar_ratio upper node hR hHead
      (show q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi from
        ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
    refine ⟨by dsimp [f]; positivity,?_⟩
    let b := discNeckLogRadius R q.1 / faceSourceFactor upper node ε (p q)
    have hb₀ : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 1/2).trans hr.1
    have hSq : b ^ 2 ≤ (2 : ℝ) ^ 2 := (sq_le_sq₀ hb₀ (by norm_num)).2 hr.2
    change R * b ^ 2 ≤ 4 * R
    nlinarith only [mul_le_mul_of_nonneg_left hSq hR.le]
  have hp : Continuous p := continuous_iff_continuousAt.2 fun z ↦
    (hasFDerivAt_discNeckLogPolar upper node R z).continuousAt
  have ha : Continuous (faceSourceFactor upper node ε ∘ p) :=
    (faceSourceFactor_smooth upper node hε).continuous.comp hp
  have hfC : Continuous f := continuous_const.mul
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))).div
      ha (fun z ↦ (faceSourceFactor_pos upper node hε (p z)).ne')).pow 2)
  have hfI : IntegrableOn f discNeckLogRectangle :=
    IntegrableOn.of_bound hVol hfC.aestronglyMeasurable (4 * R)
      ((ae_restrict_iff' hRect).2 (Eventually.of_forall fun q hq ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hf q hq).1]
        exact (hf q hq).2))
  have hConst : IntegrableOn (fun _ : Point ↦ (4 * R)) discNeckLogRectangle :=
    integrableOn_const hVol.ne
  calc
    _ = ∫ z in p '' discNeckLogRectangle, (1 : ℝ) ∂μ := by
      rw [setIntegral_const,smul_eq_mul,mul_one]; rfl
    _ = ∫ q in discNeckLogRectangle, f q := by
      simpa only [smul_eq_mul,mul_one] using
        discNeckLogPolar_conformal_change upper node hε hR (fun _ ↦ (1 : ℝ))
    _ ≤ ∫ q in discNeckLogRectangle, (4 * R : ℝ) :=
      setIntegral_mono_on hfI hConst hRect (fun q hq ↦ (hf q hq).2)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,discNeckLogRectangle_volume,
        ENNReal.toReal_ofReal Real.pi_pos.le]
      ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_sideCoordinate_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_sideCoordinate_norm

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_volume_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_volume_change

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_conformal_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_conformal_change

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_pullback_firstJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_pullback_firstJets


/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPhysicalWindow_conformal_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPhysicalWindow_conformal_mass_le


/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_pullback_within_firstJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_pullback_within_firstJets
