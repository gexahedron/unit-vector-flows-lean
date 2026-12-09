module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdDisc

/-!
# The eight excision identities of GZ on targets (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), targets:
the same eight identities as on sources, for the target maps `Q.a₁₃ … Q.b₄₂` (multiplications only).
The two cap target transports of the two data differ by the real factor `−S.weight / S'.weight` where
their frames are opposite (`capTargetOf_cross`, `capTargetInvOf_cross`); this is the sign `−1` of the output
cap target read (`outputCapReadY_ae`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### The two cap target transports -/

section CapTarget

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))
  {S S' : SobolevData} {w : ℂ}

theorem capScalarOf_cross (hf : S'.first w = -S.first w) (hw : S.weight w ≠ 0) :
    capScalarOf S' w = ((-(S'.weight w / S.weight w) : ℝ) : ℂ) * capScalarOf S w := by
  have hw' : (S.weight w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw
  simp only [capScalarOf, hf, map_neg]
  push_cast
  field_simp

theorem capTargetOf_cross (hf : S'.first w = -S.first w) (hw : S.weight w ≠ 0) (v : V) : capTargetOf S' A w v = (-(S.weight w / S'.weight w)) • capTargetOf S A w v := by
  rw [capTargetOf, capTargetOf, smul_apply, smul_apply, capScalarOf_cross hf hw,
    ← Complex.coe_smul, smul_smul, mul_inv]
  congr 2
  push_cast
  field_simp

theorem capTargetInvOf_cross (hf : S'.first w = -S.first w) (hw : S.weight w ≠ 0)
    (y : Fin rk → ℂ) :
    capTargetInvOf S' A w y = (-(S'.weight w / S.weight w)) • capTargetInvOf S A w y := by
  simp only [capTargetInvOf, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, capScalarOf_cross hf hw, mul_smul, Complex.coe_smul, map_smul]

end CapTarget

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

section Targets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ

include h in
theorem gz_capTarget_inv {z : ℂ} (hz : z ∈ Floer.openDisc) (v : V) :
    capTargetInvOf (Sin) A z (capTargetOf (Sin) A z v) = v :=
  (capTargetOf_inv A (gzSin_valid R h) (DiscBoundaryExpansion.openDisc_subset_surface _ hz)).1 v

include h in
theorem gz_capTarget_inv' {z : ℂ} (hz : z ∈ Floer.openDisc) (y : Fin rk → ℂ) :
    capTargetOf (Sin) A z (capTargetInvOf (Sin) A z y) = y :=
  (capTargetOf_inv A (gzSin_valid R h) (DiscBoundaryExpansion.openDisc_subset_surface _ hz)).2 y

include h in
theorem gz_capTargetOut_inv {z : ℂ} (hz : z ∈ Floer.openDisc) (v : V) :
    capTargetInvOf (Sout) A z (capTargetOf (Sout) A z v) = v :=
  (capTargetOf_inv A (gzSout_valid R h) (DiscBoundaryExpansion.openDisc_subset_surface _ hz)).1 v

include h in
theorem gz_capTargetOut_inv' {z : ℂ} (hz : z ∈ Floer.openDisc) (y : Fin rk → ℂ) :
    capTargetOf (Sout) A z (capTargetInvOf (Sout) A z y) = y :=
  (capTargetOf_inv A (gzSout_valid R h) (DiscBoundaryExpansion.openDisc_subset_surface _ hz)).2 y

theorem gzChi_mul_body {z : ℂ} (hz : z ∈ Floer.openDisc) :
    gzChi R z * gzBody τ (Γ₁ z).1 = gzBody τ (Γ₁ z).1 := by
  by_cases hβ : gzBody τ (Γ₁ z).1 = 0
  · rw [hβ, mul_zero]
  · rw [gzChi_of_body_ne_zero R hz hβ, one_mul]

/-! #### `one₁` on targets -/

include h in
/-- `Q.b₃₁ ∘ Q.a₁₃`: multiplication by `β²`. -/
theorem gzB₃₁Y_gzA₁₃Y_ae (y : StripLp (E := V) 4) :
    (gzB₃₁Y R h K₀in (gzA₁₃Y R h K₀in y) : Point → V) =ᵐ[μ] fun q ↦ gzBody τ q.1 ^ 2 • y q := by
  have hac : (Sin).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  set v := bodyWriteY (V := V) R h.hL h.hδ K₀in y
  have hT := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    (((gzBodyTgtInv_ae R h (gzBodyTgt R h v)).and (hac.ae_eq (gzBodyTgt_ae R h v))).and
      ((bodyWriteY_ae R h.hL h.hδ K₀in y).and (ae_mem_polygonOpenDisc (Sin))))
  filter_upwards [bodyReadY_ae R h.hL h.hδ K₀in (gzBodyTgtInv R h (gzBodyTgt R h v)), hT,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change (bodyReadY (V := V) R h.hL h.hδ K₀in (gzBodyTgtInv R h (gzBodyTgt R h v)) : Point → V) q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · obtain ⟨⟨f1, f2⟩, f3, hz⟩ := e2 hlt
    have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
    have hχβ := gzChi_mul_body R hz
    rw [hΓ] at hχβ
    have hr := mul_inv_cancel₀ (capStripRatio_pos R i₁ (L := L) (δ := δ) hqC).ne'
    rw [f1, f2, map_smul, gz_capTarget_inv R h hz, f3, hΓ]
    linear_combination (norm := module)
      ((gzBody τ q.1 ^ 2 * gzChi R (R.strip i₁ q) ^ 2) * hr +
        (gzChi R (R.strip i₁ q) * gzBody τ q.1 + gzBody τ q.1) * hχβ) • y q
  · have hge : 2 ≤ q.1 := by linarith [h.hL]
    rw [gzBody_of_ge hge]
    simp

include h in
/-- **`one₁`, targets**. -/
theorem gzOne₁Y :
    (gzB₃₁Y R h K₀in).comp (gzA₁₃Y R h K₀in) + (gzB₄₁Y R h).comp (gzA₁₄Y R h) =
      ContinuousLinearMap.id ℝ (StripLp (E := V) 4) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  apply Lp.ext
  change (gzB₃₁Y R h K₀in (gzA₁₃Y R h K₀in y) + (zInReadY (V := V) (zInReadY (V := V) y) +
    zOutWriteY R h.hδ (zOutReadY R h.hδ y)) : StripLp (E := V) 4) =ᵐ[μ] y
  filter_upwards [Lp.coeFn_add (gzB₃₁Y R h K₀in (gzA₁₃Y R h K₀in y))
      (zInReadY (V := V) (zInReadY (V := V) y) + zOutWriteY R h.hδ (zOutReadY R h.hδ y)),
    Lp.coeFn_add (zInReadY (V := V) (zInReadY (V := V) y)) (zOutWriteY R h.hδ (zOutReadY R h.hδ y)),
    gzB₃₁Y_gzA₁₃Y_ae R h K₀in y, zInReadY_ae (zInReadY (V := V) y), zInReadY_ae (V := V) y,
    zOutWriteY_ae R h.hδ (zOutReadY R h.hδ y), ae_stripShift τ (zOutReadY_ae R h.hδ y)]
    with q h0 h1 h2 h3 h4 h5 h6
  rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, h5, h6, stripShift_stripShift]
  have hw := shiftWeight_mul δ τ q
  have hb := gzBody_sq_add (gzShift_pos R).le q.1
  linear_combination (norm := module) hb • y q + (gzSinOut τ q.1 ^ 2 * hw) • y q

/-! #### `one₂` on targets -/

include h in
theorem gzCapIn_writeY_readY_ae (y : inputCapY (V := V) R i₁ L δ) :
    (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y) : ℂ → V) =ᵐ[(Sin).measure]
      fun w ↦ excisionCos 1 (Γ₁ w).1 ^ 2 • y w := by
  filter_upwards [inputCapWriteY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y),
    ae_inputCap_of_ae_strip R i₁ (h.hρ R) zero_le_one K₀in
      (inputCapReadY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in y),
    ae_mem_polygonOpenDisc (Sin)] with w e1 e2 hw
  rw [e1]
  by_cases hlt : (Γ₁ w).1 < L + 1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc R i₁ hw, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [(capStripRatio_pos R i₁ (L := L) (δ := δ) (Ioo_subset_Icc_self hO)).ne']
  · have hge : (1 : ℝ) + 1 ≤ (Γ₁ w).1 := by linarith [h.hL]
    rw [excisionCos_of_ge hge]
    simp

include h in
theorem gzCapOut_writeY_readY_ae (y : outputCapY (V := V) R L' δ) :
    (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y) : ℂ → V) =ᵐ[(Sout).measure]
      fun w ↦ excisionCos 1 (-(R.chartCoordinate 0 w).1) ^ 2 • y w := by
  filter_upwards [outputCapWriteY_ae R (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y),
    ae_outputCap_of_ae_strip R (h.hρ' R) zero_le_one K₀out
      (outputCapReadY_ae R (h.hρ' R) zero_le_one h.hδ K₀out y),
    ae_mem_polygonOpenDisc (Sout)] with w e1 e2 hw
  rw [e1]
  by_cases hlt : -(L' + 1) < (R.chartCoordinate 0 w).1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc R 0 hw, smul_neg, smul_neg, neg_neg, smul_smul,
      smul_smul, smul_smul]
    congr 1
    field_simp [(outputCapStripRatio_pos R (L := L') (δ := δ) (Ioo_subset_Icc_self hO)).ne']
  · have hge : (1 : ℝ) + 1 ≤ -(R.chartCoordinate 0 w).1 := by linarith [h.hL']
    rw [excisionCos_of_ge hge]
    simp

theorem gzSigmaOut_eq0 {w : ℂ} (hw : w ∈ d.surface) :
    gzSigmaOut R w = excisionSin 1 (-(R.chartCoordinate 0 w).1) := by
  change capCutoffOf R (gzRho n) 0 w = _
  rw [capCutoffOf_of_mem _ hw]
  unfold AffineEndRadii.endDepth
  simp

include h in
/-- **`one₂`, targets**. -/
theorem gzOne₂Y :
    (gzB₃₂Y R h).comp (gzA₂₃Y R h) + (gzB₄₂Y R h K₀in K₀out).comp (gzA₂₄Y R h K₀in K₀out) =
      ContinuousLinearMap.id ℝ (gzY₂ R V L L' δ) := by
  have hacI : (Sin).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  have hacO : (Sout).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  refine ContinuousLinearMap.ext fun y ↦ Prod.ext ?_ ?_
  · apply Lp.ext
    change (gzInTgtInv R h (gzInTgt R h y.1 + gzOutTgt R h y.2) +
      inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1) : inputCapY (V := V) R i₁ L δ)
      =ᵐ[(Sin).measure] y.1
    filter_upwards [Lp.coeFn_add (gzInTgtInv R h (gzInTgt R h y.1 + gzOutTgt R h y.2))
        (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in
          (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1)),
      gzInTgtInv_ae R h (gzInTgt R h y.1 + gzOutTgt R h y.2),
      hacI.ae_eq (Lp.coeFn_add (gzInTgt R h y.1) (gzOutTgt R h y.2)),
      hacI.ae_eq (gzInTgt_ae R h y.1), hacI.ae_eq (gzOutTgt_ae R h y.2),
      gzCapIn_writeY_readY_ae R h K₀in y.1, ae_mem_polygonOpenDisc (Sin)] with z h0 h1 h2 h3 h4 h5 hz
    rw [h0, Pi.add_apply, h1, h2, Pi.add_apply, h3, h4, h5, map_add, map_smul, map_smul,
      gz_capTarget_inv R h hz]
    have hzS := openDisc_subset_surface' (d := d) hz
    have h0' := gzSigmaIn_mul_out R hzS
    have hb : gzSigmaIn R z ^ 2 + excisionCos 1 (Γ₁ z).1 ^ 2 = 1 := by
      rw [gzSigmaIn_eq R hzS]
      have := excisionCos_sq_add_sin_sq (ρ := 1) (Γ₁ z).1
      simp only [gzSinIn]
      linarith
    linear_combination (norm := module) hb • y.1 z +
      h0' • capTargetInvOf (Sin) A z (capTargetOf (Sout) A z (y.2 z))
  · apply Lp.ext
    change (gzOutTgtInv R h (gzInTgt R h y.1 + gzOutTgt R h y.2) +
      outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out
        (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2) : outputCapY (V := V) R L' δ)
      =ᵐ[(Sout).measure] y.2
    filter_upwards [Lp.coeFn_add (gzOutTgtInv R h (gzInTgt R h y.1 + gzOutTgt R h y.2))
        (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out
          (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2)),
      gzOutTgtInv_ae R h (gzInTgt R h y.1 + gzOutTgt R h y.2),
      hacO.ae_eq (Lp.coeFn_add (gzInTgt R h y.1) (gzOutTgt R h y.2)),
      hacO.ae_eq (gzInTgt_ae R h y.1), hacO.ae_eq (gzOutTgt_ae R h y.2),
      gzCapOut_writeY_readY_ae R h K₀out y.2, ae_mem_polygonOpenDisc (Sout)] with z h0 h1 h2 h3 h4 h5 hz
    rw [h0, Pi.add_apply, h1, h2, Pi.add_apply, h3, h4, h5, map_add, map_smul, map_smul,
      gz_capTargetOut_inv R h hz]
    have hzS := openDisc_subset_surface' (d := d) hz
    have h0' := gzSigmaIn_mul_out R hzS
    have hb : gzSigmaOut R z ^ 2 + excisionCos 1 (-(R.chartCoordinate 0 z).1) ^ 2 = 1 := by
      rw [gzSigmaOut_eq0 R hzS]
      have := excisionCos_sq_add_sin_sq (ρ := 1) (-(R.chartCoordinate 0 z).1)
      linarith
    linear_combination (norm := module) hb • y.2 z +
      h0' • capTargetInvOf (Sout) A z (capTargetOf (Sin) A z (y.1 z))

end Targets

end JainFirst.Unconditional.Polygon.Caps.Degree
