module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapOutput
public import JainFirst.Unconditional.Polygon.Caps.CapOperator

/-!
# The cap ↔ strip commutator of the excision (node `linear-excision`, LE-4, `(2,4)`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the commutator of the cap
transplant with the operators is a zeroth-order term carrying the derivative of the cutoff, supported in the rotation
window, hence compact (Rellich). The cap operator is `(a, b, c) ↦ b + J c` (`capOperator`) and the strip operator is
`∂_s + J ∂_t` (`stripConstantPrincipal`); both use the same constant `J`, and the weight ratio carried by both the source
and the target transplant makes the operators agree exactly where `cos θ ≠ 0`.

* `capStripValue out ρ J q = −(∂_s (cos θ ∘ dep) + J ∂_t (cos θ ∘ dep))(q)` (`= −neckValueCoeff out (excisionCos ρ) J 1`);
* `inputCapCommutator_ae`: `(Q.a₂₄ ∘ D₂ − D₄ ∘ R.a₂₄) η = q ↦ capStripValue false ρ J q (η (R.strip i q)).1`;
* `inputCapCommutator_isCompact` (Rellich through the shifted cap end, `exists_compact_stripValue`);
* the same for the output cap (`outputCapCommutator_ae`, `…_isCompact`, `out = true`, cap jets reflected, targets `−1`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripConstantPrincipal
  stripConstantPrincipal_ae)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Value

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The value coefficient of the cap commutator**, `−(∂_s χ̃ + J ∂_t χ̃)`, `χ̃ = cos θ ∘ dep`. -/
@[expose] def capStripValue (out : Bool) (ρ : ℝ) (J : V →L[ℝ] V) (q : Point) : V →L[ℝ] V :=
  -neckValueCoeff out (excisionCos ρ) J (fun _ ↦ ContinuousLinearMap.id ℝ V) q

theorem capStripValue_eq_zero {out : Bool} {ρ : ℝ} (J : V →L[ℝ] V) {q : Point}
    (h : signedStripTailLength out q ∉ Icc ρ (ρ + 1)) : capStripValue out ρ J q = 0 := by
  have hd : fderiv ℝ (fun q ↦ excisionCos ρ (signedStripTailLength out q)) q = 0 := by
    have hc := ((contDiff_excisionCos ρ).differentiable (by simp) (signedStripTailLength out q)).hasFDerivAt.comp q
      (((contDiff_signedStripTailLength out).differentiable (by simp)) q).hasFDerivAt
    change fderiv ℝ (excisionCos ρ ∘ signedStripTailLength out) q = 0
    rw [hc.fderiv, fderiv_excisionCos_eq_zero h, ContinuousLinearMap.zero_comp]
  rw [capStripValue, neg_eq_zero]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [neckValueCoeff_apply, hd]
  simp

theorem continuousOn_capStripValue (out : Bool) (ρ : ℝ) (J : V →L[ℝ] V) (s : Set Point) :
    ContinuousOn (capStripValue out ρ J) s :=
  (continuousOn_neckValueCoeff out (contDiff_excisionCos ρ) J continuousOn_const).neg

/-- The jet of the `cos θ` frame and the cap symbol: `capSymbol J (jet) = cos θ • capSymbol J j − value`. -/
theorem capSymbol_stripCosFrame (ρ : ℝ) (J : V →L[ℝ] V) (q : Point) (j : V × V × V) :
    (stripFibreJetField (stripCosFrame ρ) q j).2.1 + J (stripFibreJetField (stripCosFrame ρ) q j).2.2 =
      excisionCos ρ q.1 • (j.2.1 + J j.2.2) - capStripValue false ρ J q j.1 := by
  have hf : (fun q : Point ↦ excisionCos ρ (signedStripTailLength false q)) = fun q ↦ excisionCos ρ q.1 := by
    funext q
    simp [signedStripTailLength]
  have hd : DifferentiableAt ℝ (fun q : Point ↦ excisionCos ρ q.1) q :=
    ((contDiff_excisionCos ρ).comp contDiff_fst).differentiable (by simp) q
  have hD : fderiv ℝ (stripCosFrame (V := V) ρ) q =
      (fderiv ℝ (fun q : Point ↦ excisionCos ρ q.1) q).smulRight (ContinuousLinearMap.id ℝ V) := by
    change fderiv ℝ (fun y : Point ↦ excisionCos ρ y.1 • ContinuousLinearMap.id ℝ V) q = _
    exact fderiv_smul_const hd (ContinuousLinearMap.id ℝ V)
  rw [stripFibreJetField_apply, capStripValue, neg_apply, neckValueCoeff_apply, hf, hD]
  simp only [stripCosFrame, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_add]
  abel

/-- The reversed version (output strip, `dep = −s`), on reflected cap jets. -/
theorem capSymbol_stripCosFrameRev (ρ : ℝ) (J : V →L[ℝ] V) (q : Point) (j : V × V × V) :
    (stripFibreJetField (stripCosFrameRev ρ) q (jetSign j)).2.1 +
        J (stripFibreJetField (stripCosFrameRev ρ) q (jetSign j)).2.2 =
      -(excisionCos ρ (-q.1) • (j.2.1 + J j.2.2)) - capStripValue true ρ J q j.1 := by
  have hf : (fun q : Point ↦ excisionCos ρ (signedStripTailLength true q)) =
      fun q ↦ excisionCos ρ (-q.1) := by
    funext q
    simp [signedStripTailLength]
  have hd : DifferentiableAt ℝ (fun q : Point ↦ excisionCos ρ (-q.1)) q :=
    ((contDiff_excisionCos ρ).comp contDiff_fst.neg).differentiable (by simp) q
  have hD : fderiv ℝ (stripCosFrameRev (V := V) ρ) q =
      (fderiv ℝ (fun q : Point ↦ excisionCos ρ (-q.1)) q).smulRight (ContinuousLinearMap.id ℝ V) := by
    change fderiv ℝ (fun y : Point ↦ excisionCos ρ (-y.1) • ContinuousLinearMap.id ℝ V) q = _
    exact fderiv_smul_const hd (ContinuousLinearMap.id ℝ V)
  rw [stripFibreJetField_apply, capStripValue, neg_apply, neckValueCoeff_apply, hf, hD, jetSign_apply]
  simp only [stripCosFrameRev, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_neg, smul_add]
  abel

end Value

/-! ### Input caps -/

section Input

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (c : StripTransverseModel V) (γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane)
  (i : Fin (n + 1)) {L δ ρ : ℝ} (hρ : ρ + 1 < L) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (inputCapDomain d))

local notation "Kc" => capPerturbation K₀ (shiftedInputCapEnd R i (L + 1))
local notation "Sc" => inputCapSobolevData R i L δ
local notation "S'" => shiftedInputCapData R i L δ (L + 1)
local notation "Fc" => inputCapPlanes R γ i L

theorem capStripRatio_eq_one {q : Point} (hq : q ∈ closedStrip) (h1 : 1 ≤ q.1) (hL : q.1 ≤ L) :
    capStripRatio R i (L := L) (δ := δ) q = 1 := by
  rw [capStripRatio, (inputCapSobolevData_on_strip R i (L := L) (δ := δ) hq).2, capProfile_of_mem h1 hL,
    abs_of_nonneg (by linarith), div_self (Real.exp_pos _).ne']

include hρ hρ0 K₀ in
/-- Pull-back of a.e. statements on the cap to the strip, over `{s < L + 1}`. -/
theorem ae_strip_of_ae_inputCap {P : ℂ → Prop} (h : ∀ᵐ z ∂(Sc).measure, P z) :
    ∀ᵐ q ∂μ, q.1 < L + 1 → P (R.strip i q) := by
  have h' := ae_endInterior_of_ae (Kc) (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (L := L) (δ := δ) K₀) 0 h
  filter_upwards [ae_stripShift (-(L + 1)) h',
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q hq hqO hlt
  have := hq (mem_endInterior_stripShift hqO hlt)
  rw [capPerturbation_endChart, shiftedInputCapEnd_shift R i (L + 1) (Ioo_subset_Icc_self hqO)] at this
  exact this

include hρ hρ0 hδ in
/-- **The input cap commutator, a.e. formula**: `Q.a₂₄ ∘ D₂ − D₄ ∘ R.a₂₄` is the value term of the derivative of
`cos θ`, supported in `ρ ≤ s ≤ ρ + 1`. -/
theorem inputCapCommutator_ae (hρ1 : 1 ≤ ρ) (η : inputCapW R γ i L δ) :
    ((inputCapReadY R i hρ hρ0 hδ K₀ (capOperator (Sc) (inputCapDomain d) (Fc) (c.principal 0) η) -
        stripConstantPrincipal (c.principal 0) δ c.planes 4 (inputCapReadX R c γ i hρ hρ0 hδ K₀ η) :
        StripLp (E := V) 4) : Point → V) =ᵐ[μ]
      fun q ↦ capStripValue false ρ (c.principal 0) q (η.val (R.strip i q)).1 := by
  set J := c.principal 0
  filter_upwards [Lp.coeFn_sub (inputCapReadY R i hρ hρ0 hδ K₀ (capOperator (Sc) (inputCapDomain d) (Fc) J η))
      (stripConstantPrincipal J δ c.planes 4 (inputCapReadX R c γ i hρ hρ0 hδ K₀ η)),
    inputCapReadY_ae R i hρ hρ0 hδ K₀ (capOperator (Sc) (inputCapDomain d) (Fc) J η),
    stripConstantPrincipal_ae J δ c.planes 4 (inputCapReadX R c γ i hρ hρ0 hδ K₀ η),
    inputCapReadX_ae R c γ i hρ hρ0 hδ K₀ η,
    ae_strip_of_ae_inputCap R i hρ hρ0 K₀ (capOperator_ae J η),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q hsub hY hP hX hD hq
  rw [hsub, Pi.sub_apply, hY, hP, hX]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · rw [hD hlt]
    set j := η.val (R.strip i q)
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul]
    rw [← smul_add, capSymbol_stripCosFrame, smul_sub, smul_smul, mul_comm, ← smul_smul, sub_sub_cancel]
    by_cases hw : q.1 ∈ Icc ρ (ρ + 1)
    · rw [capStripRatio_eq_one R i hqC (by linarith [hw.1]) (by linarith [hw.2, hρ]), one_smul]
    · have h0 : capStripValue false ρ J q = 0 :=
        capStripValue_eq_zero J (by simpa [signedStripTailLength] using hw)
      rw [h0, zero_apply, smul_zero]
  · have hge : ρ + 1 < q.1 := by linarith
    rw [excisionCos_of_ge hge.le, zero_smul, smul_zero, stripFibreJetField_stripCosFrame_eq_zero hge,
      smul_zero, Prod.snd_zero, Prod.snd_zero, Prod.fst_zero, map_zero, add_zero, sub_zero,
      capStripValue_eq_zero J (by simp [signedStripTailLength]; intro; linarith), zero_apply]

theorem continuous_capStripValue' {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (out : Bool)
    (ρ : ℝ) (J : W →L[ℝ] W) : Continuous (capStripValue out ρ J) :=
  continuousOn_univ.mp (continuousOn_capStripValue out ρ J univ)

include hρ hρ0 hδ in
/-- **The input cap commutator is compact** (Rellich through the end read of the shifted cap end). -/
theorem inputCapCommutator_isCompact (hρ1 : 1 ≤ ρ) :
    IsCompactOperator ⇑((inputCapReadY R i hρ hρ0 hδ K₀).comp
        (capOperator (Sc) (inputCapDomain d) (Fc) (c.principal 0)) -
      (stripConstantPrincipal (c.principal 0) δ c.planes 4).comp (inputCapReadX R c γ i hρ hρ0 hδ K₀) :
        inputCapW R γ i L δ →L[ℝ] StripLp (E := V) 4) := by
  set J := c.principal 0
  have hS' := shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedInputCapData_cylindrical' R i (L := L) (δ := δ) K₀
  set a₀ : ℝ := (1 + (L - ρ)) / 2
  set b₀ : ℝ := L - ρ + 3 / 2
  have ha : 1 < a₀ := by simp only [a₀]; linarith
  set kfun : Point → V →L[ℝ] V := fun p ↦
    Real.exp (δ * (2 * p.1 + (L + 1))) • capStripValue false ρ J (stripShift (L + 1) p)
  have hk : Continuous kfun :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_fst).add
      continuous_const))).smul ((continuous_capStripValue' false ρ J).comp (contDiff_stripShift _).continuous)
  obtain ⟨Lk, hLk, hLkae⟩ := exists_compact_stripValue (Kc) hS' hC' 0 (Fc) hδ (fun _ ↦ 0)
    (inputCapSide R i K₀) (a := a₀) (b := b₀) ha kfun hk.continuousOn
  set K := ((inputCapReadY R i hρ hρ0 hδ K₀).comp
      (capOperator (Sc) (inputCapDomain d) (Fc) J) -
    (stripConstantPrincipal J δ c.planes 4).comp (inputCapReadX R c γ i hρ hρ0 hδ K₀) :
      inputCapW R γ i L δ →L[ℝ] StripLp (E := V) 4)
  have heq : K = (translateLp (E := V) (-(L + 1)) 4).toLinearIsometry.toContinuousLinearMap.comp
      (Lk.comp (inputCapToShift R c γ i hρ hρ0)) := by
    refine ContinuousLinearMap.ext fun η ↦ Lp.ext ?_
    have hW : ((inputCapToShift R c γ i hρ hρ0 η).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
        fun z ↦ ((S').weight z / (Sc).weight z) • η.val z :=
      weightChange_ae (Fc) (memLp_inputCapRatio R i hρ hρ0)
        (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ) η
    filter_upwards [inputCapCommutator_ae R c γ i hρ hρ0 hδ K₀ hρ1 η,
      translateLp_ae (-(L + 1)) 4 (Lk (inputCapToShift R c γ i hρ hρ0 η)),
      ae_stripShift (-(L + 1)) (hLkae (inputCapToShift R c γ i hρ hρ0 η)),
      ae_strip_of_ae_inputCap R i hρ hρ0 K₀ hW,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 h3 h4 hq
    change ((inputCapReadY R i hρ hρ0 hδ K₀ (capOperator (Sc) (inputCapDomain d) (Fc) J η) -
        stripConstantPrincipal J δ c.planes 4 (inputCapReadX R c γ i hρ hρ0 hδ K₀ η) :
        StripLp (E := V) 4) : Point → V) q =
      (translateLp (E := V) (-(L + 1)) 4 (Lk (inputCapToShift R c γ i hρ hρ0 η)) : Point → V) q
    rw [h1, h2, h3]
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    by_cases hw : q.1 ∈ Icc ρ (ρ + 1)
    · have hlt : q.1 < L + 1 := by linarith [hw.2]
      have hI := mem_endInterior_stripShift hq hlt
      have he : signedStripTailLength (decide ((0 : Fin (0 + 1)) = 0)) (stripShift (-(L + 1)) q) =
          L + 1 - q.1 := by
        simp only [signedStripTailLength, stripShift_apply, decide_true, ↓reduceIte]
        ring
      have hWs : stripShift (-(L + 1)) q ∈ stripWindow (decide ((0 : Fin (0 + 1)) = 0)) a₀ b₀ := by
        refine ⟨hq, ?_, ?_⟩
        · rw [he]
          simp only [a₀]
          linarith [hw.1, hw.2]
        · rw [he]
          simp only [b₀]
          linarith [hw.1, hw.2]
      rw [indicator_of_mem hWs, indicator_of_mem hI, capPerturbation_endChart,
        shiftedInputCapEnd_shift R i (L + 1) hqC]
      change capStripValue false ρ J q (η.val (R.strip i q)).1 =
        (Real.exp (δ * (2 * (stripShift (-(L + 1)) q).1 + (L + 1))) •
          capStripValue false ρ J (stripShift (L + 1) (stripShift (-(L + 1)) q)))
          (((inputCapToShift R c γ i hρ hρ0 η).val (R.strip i q)).1)
      rw [h4 hlt, stripShift_neg_stripShift, Prod.smul_fst, smul_apply, map_smul, smul_smul]
      have hw1 : (S').weight (R.strip i q) = Real.exp (δ * (L + 1 - q.1)) := by
        change shiftedInputCapWeight R i δ (L + 1) (R.strip i q) = _
        rw [shiftedInputCapWeight_strip R i δ (L + 1) hqC, capProfile_of_nonpos le_rfl (by linarith),
          abs_of_nonpos (by linarith)]
        ring_nf
      have hw2 : (Sc).weight (R.strip i q) = Real.exp (δ * q.1) := by
        rw [(inputCapSobolevData_on_strip R i (L := L) (δ := δ) hqC).2,
          capProfile_of_mem (by linarith [hw.1]) (by linarith [hw.2])]
      have hone : Real.exp (δ * (2 * (stripShift (-(L + 1)) q).1 + (L + 1))) *
          ((S').weight (R.strip i q) / (Sc).weight (R.strip i q)) = 1 := by
        rw [hw1, hw2, mul_div_assoc', ← Real.exp_add, div_eq_one_iff_eq (Real.exp_pos _).ne']
        congr 1
        simp only [stripShift_apply]
        ring
      rw [hone, one_smul]
    · have h0 : capStripValue false ρ J q = 0 :=
        capStripValue_eq_zero J (by simpa [signedStripTailLength] using hw)
      rw [h0, zero_apply]
      by_cases hWs : stripShift (-(L + 1)) q ∈ stripWindow (decide ((0 : Fin (0 + 1)) = 0)) a₀ b₀
      · rw [indicator_of_mem hWs]
        simp only [kfun, stripShift_neg_stripShift, h0, smul_zero, zero_apply]
      · rw [indicator_of_notMem hWs, zero_apply]
  rw [heq]
  exact (hLk.comp_clm _).clm_comp _

end Input

/-! ### The output cap -/

section Output

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (c : StripTransverseModel V) (γ : CapPath c.form c.complexStructure c.upperPlane c.lowerPlane)
  {L δ ρ : ℝ} (hρ : ρ + 1 < L) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (outputCapDomain d hn))

local notation "Kc" => capPerturbation K₀ (shiftedOutputCapEnd R (L + 1))
local notation "Sc" => outputCapSobolevData R L δ
local notation "S'" => shiftedOutputCapData R L δ (L + 1)
local notation "Fc" => outputCapPlanes R γ L

theorem outputCapStrip_weight {q : Point} (hq : q ∈ closedStrip) :
    (Sc).weight (R.strip 0 q) = Real.exp (δ * capProfile L (-q.1)) := by
  have h := (outputCapSobolevData_on_strip R (L := L) (δ := δ) (stripReflect_mem_closedStrip hq)).2
  have hpt : ((-(stripReflect q).1, 1 - (stripReflect q).2) : Point) = q := by ext <;> simp
  rw [hpt] at h
  rw [h]
  simp

theorem outputCapStripRatio_eq_one {q : Point} (hq : q ∈ closedStrip) (h1 : 1 ≤ -q.1)
    (hL : -q.1 ≤ L) : outputCapStripRatio R (L := L) (δ := δ) q = 1 := by
  rw [outputCapStripRatio, outputCapStrip_weight R hq, capProfile_of_mem h1 hL,
    abs_of_nonpos (by linarith), div_self (Real.exp_pos _).ne']

include hρ hρ0 K₀ in
theorem ae_strip_of_ae_outputCap {P : ℂ → Prop} (h : ∀ᵐ z ∂(Sc).measure, P z) :
    ∀ᵐ q ∂μ, -(L + 1) < q.1 → P (R.strip 0 q) := by
  have h' := ae_endInterior_of_ae (Kc) (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 0 h
  filter_upwards [ae_stripShift (L + 1) (ae_reflect h'),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q hq hqO hlt
  have := hq (mem_endInterior_reflectShift hqO hlt)
  rw [capPerturbation_endChart, shiftedOutputCapEnd_pt R (L + 1) (Ioo_subset_Icc_self hqO)] at this
  exact this

include hρ hρ0 hδ in
/-- **The output cap commutator, a.e. formula**. -/
theorem outputCapCommutator_ae (hρ1 : 1 ≤ ρ) (η : outputCapW R γ L δ) :
    ((outputCapReadY R hρ hρ0 hδ K₀ (capOperator (Sc) (outputCapDomain d hn) (Fc) (c.principal 0) η) -
        stripConstantPrincipal (c.principal 0) δ c.planes 4 (outputCapReadX R c γ hρ hρ0 hδ K₀ η) :
        StripLp (E := V) 4) : Point → V) =ᵐ[μ]
      fun q ↦ capStripValue true ρ (c.principal 0) q (η.val (R.strip 0 q)).1 := by
  set J := c.principal 0
  filter_upwards [Lp.coeFn_sub (outputCapReadY R hρ hρ0 hδ K₀
        (capOperator (Sc) (outputCapDomain d hn) (Fc) J η))
      (stripConstantPrincipal J δ c.planes 4 (outputCapReadX R c γ hρ hρ0 hδ K₀ η)),
    outputCapReadY_ae R hρ hρ0 hδ K₀ (capOperator (Sc) (outputCapDomain d hn) (Fc) J η),
    stripConstantPrincipal_ae J δ c.planes 4 (outputCapReadX R c γ hρ hρ0 hδ K₀ η),
    outputCapReadX_ae R c γ hρ hρ0 hδ K₀ η,
    ae_strip_of_ae_outputCap R hρ hρ0 K₀ (capOperator_ae J η),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q hsub hY hP hX hD hq
  rw [hsub, Pi.sub_apply, hY, hP, hX]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : -(L + 1) < q.1
  · rw [hD hlt]
    set j := η.val (R.strip 0 q)
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul]
    rw [← smul_add, capSymbol_stripCosFrameRev, smul_sub, smul_neg, smul_smul, mul_comm, ← smul_smul,
      show ∀ A B : V, -A - (-A - B) = B from fun A B ↦ by abel]
    by_cases hw : -q.1 ∈ Icc ρ (ρ + 1)
    · rw [outputCapStripRatio_eq_one R hqC (by linarith [hw.1]) (by linarith [hw.2, hρ]), one_smul]
    · have h0 : capStripValue true ρ J q = 0 :=
        capStripValue_eq_zero J (by simpa [signedStripTailLength] using hw)
      rw [h0, zero_apply, smul_zero]
  · have hge : ρ + 1 < -q.1 := by linarith
    rw [excisionCos_of_ge hge.le, zero_smul, smul_zero, neg_zero,
      stripFibreJetField_stripCosFrameRev_eq_zero hge, smul_zero, Prod.snd_zero, Prod.snd_zero,
      Prod.fst_zero, map_zero, add_zero, sub_zero,
      capStripValue_eq_zero J (by simp [signedStripTailLength]; intro; linarith), zero_apply]

include hρ hρ0 hδ in
/-- **The output cap commutator is compact**. -/
theorem outputCapCommutator_isCompact (hρ1 : 1 ≤ ρ) :
    IsCompactOperator ⇑((outputCapReadY R hρ hρ0 hδ K₀).comp
        (capOperator (Sc) (outputCapDomain d hn) (Fc) (c.principal 0)) -
      (stripConstantPrincipal (c.principal 0) δ c.planes 4).comp (outputCapReadX R c γ hρ hρ0 hδ K₀) :
        outputCapW R γ L δ →L[ℝ] StripLp (E := V) 4) := by
  set J := c.principal 0
  have hS' := shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀
  set a₀ : ℝ := (1 + (L - ρ)) / 2
  set b₀ : ℝ := L - ρ + 3 / 2
  have ha : 1 < a₀ := by simp only [a₀]; linarith
  set kfun : Point → V →L[ℝ] V := fun p ↦
    Real.exp (δ * (2 * p.1 + (L + 1))) •
      capStripValue true ρ J (stripShift (-(L + 1)) (stripReflect p))
  have hk : Continuous kfun :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_fst).add
      continuous_const))).smul ((continuous_capStripValue' true ρ J).comp
        ((contDiff_stripShift _).continuous.comp contDiff_stripReflect.continuous))
  obtain ⟨Lk, hLk, hLkae⟩ := exists_compact_stripValue (Kc) hS' hC' 0 (Fc) hδ (fun _ ↦ 0)
    (outputCapSide R K₀) (a := a₀) (b := b₀) ha kfun hk.continuousOn
  set K := ((outputCapReadY R hρ hρ0 hδ K₀).comp
      (capOperator (Sc) (outputCapDomain d hn) (Fc) J) -
    (stripConstantPrincipal J δ c.planes 4).comp (outputCapReadX R c γ hρ hρ0 hδ K₀) :
      outputCapW R γ L δ →L[ℝ] StripLp (E := V) 4)
  have heq : K = (translateLp (E := V) (L + 1) 4).toLinearIsometry.toContinuousLinearMap.comp
      ((reflectLp (E := V) 4).toLinearIsometry.toContinuousLinearMap.comp
        (Lk.comp (outputCapToShift R c γ hρ hρ0))) := by
    refine ContinuousLinearMap.ext fun η ↦ Lp.ext ?_
    have hW : ((outputCapToShift R c γ hρ hρ0 η).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
        fun z ↦ ((S').weight z / (Sc).weight z) • η.val z :=
      weightChange_ae (Fc) (memLp_outputCapRatio R hρ hρ0)
        (outputCapSobolevData_valid R (inputCap_L_nonneg hρ hρ0) δ) η
    filter_upwards [outputCapCommutator_ae R c γ hρ hρ0 hδ K₀ hρ1 η,
      translateLp_ae (L + 1) 4 (reflectLp (E := V) 4 (Lk (outputCapToShift R c γ hρ hρ0 η))),
      ae_stripShift (L + 1) (reflectLp_ae (E := V) 4 (Lk (outputCapToShift R c γ hρ hρ0 η))),
      ae_stripShift (L + 1) (ae_reflect (hLkae (outputCapToShift R c γ hρ hρ0 η))),
      ae_strip_of_ae_outputCap R hρ hρ0 K₀ hW,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 h2' h3 h4 hq
    change ((outputCapReadY R hρ hρ0 hδ K₀ (capOperator (Sc) (outputCapDomain d hn) (Fc) J η) -
        stripConstantPrincipal J δ c.planes 4 (outputCapReadX R c γ hρ hρ0 hδ K₀ η) :
        StripLp (E := V) 4) : Point → V) q =
      (translateLp (E := V) (L + 1) 4 (reflectLp (E := V) 4 (Lk (outputCapToShift R c γ hρ hρ0 η))) :
        Point → V) q
    rw [h1, h2, h2', h3]
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have hback : stripShift (-(L + 1)) (stripReflect (stripReflect (stripShift (L + 1) q))) = q := by
      rw [stripReflect_stripReflect, stripShift_stripShift]
    by_cases hw : -q.1 ∈ Icc ρ (ρ + 1)
    · have hlt : -(L + 1) < q.1 := by linarith [hw.2]
      have hI := mem_endInterior_reflectShift hq hlt
      have he : signedStripTailLength (decide ((0 : Fin (0 + 1)) = 0))
          (stripReflect (stripShift (L + 1) q)) = q.1 + (L + 1) := by
        simp only [signedStripTailLength, stripReflectShift_apply, decide_true, ↓reduceIte, neg_neg]
      have hWs : stripReflect (stripShift (L + 1) q) ∈
          stripWindow (decide ((0 : Fin (0 + 1)) = 0)) a₀ b₀ := by
        refine ⟨(mem_endInterior_iff.1 hI).2, ?_, ?_⟩
        · rw [he]
          simp only [a₀]
          linarith [hw.1, hw.2]
        · rw [he]
          simp only [b₀]
          linarith [hw.1, hw.2]
      rw [indicator_of_mem hWs, indicator_of_mem hI, capPerturbation_endChart,
        shiftedOutputCapEnd_pt R (L + 1) hqC]
      change capStripValue true ρ J q (η.val (R.strip 0 q)).1 =
        (Real.exp (δ * (2 * (stripReflect (stripShift (L + 1) q)).1 + (L + 1))) •
          capStripValue true ρ J (stripShift (-(L + 1)) (stripReflect (stripReflect (stripShift (L + 1) q)))))
          (((outputCapToShift R c γ hρ hρ0 η).val (R.strip 0 q)).1)
      rw [h4 hlt, hback, Prod.smul_fst, smul_apply, map_smul, smul_smul]
      have hw1 : (S').weight (R.strip 0 q) = Real.exp (δ * (q.1 + (L + 1))) := by
        change shiftedOutputCapWeight R δ (L + 1) (R.strip 0 q) = _
        rw [shiftedOutputCapWeight_strip' R δ (L + 1) hqC, capProfile_of_nonpos le_rfl (by linarith),
          abs_of_nonpos (by linarith)]
        ring_nf
      have hw2 : (Sc).weight (R.strip 0 q) = Real.exp (δ * (-q.1)) := by
        rw [outputCapStrip_weight R hqC, capProfile_of_mem (by linarith [hw.1]) (by linarith [hw.2])]
      have hone : Real.exp (δ * (2 * (stripReflect (stripShift (L + 1) q)).1 + (L + 1))) *
          ((S').weight (R.strip 0 q) / (Sc).weight (R.strip 0 q)) = 1 := by
        rw [hw1, hw2, mul_div_assoc', ← Real.exp_add, div_eq_one_iff_eq (Real.exp_pos _).ne']
        congr 1
        simp only [stripReflectShift_apply]
        ring
      rw [hone, one_smul]
    · have h0 : capStripValue true ρ J q = 0 :=
        capStripValue_eq_zero J (by simpa [signedStripTailLength] using hw)
      rw [h0, zero_apply]
      by_cases hWs : stripReflect (stripShift (L + 1) q) ∈
          stripWindow (decide ((0 : Fin (0 + 1)) = 0)) a₀ b₀
      · rw [indicator_of_mem hWs]
        simp only [kfun, hback, h0, smul_zero, zero_apply]
      · rw [indicator_of_notMem hWs, zero_apply]
  rw [heq]
  exact ((hLk.comp_clm _).clm_comp _).clm_comp _

end Output

end JainFirst.Unconditional.Polygon.Caps.Excision
