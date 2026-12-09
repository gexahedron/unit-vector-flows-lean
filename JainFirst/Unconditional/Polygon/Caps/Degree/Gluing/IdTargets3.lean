module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdTargets2

/-!
# The identities `cross₂`, `one₃`, `cross₃`, `cross₄` of GZ on targets (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), targets.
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

theorem gz_hΓ0 {z : ℂ} (hz : z ∈ Floer.openDisc) : R.chartCoordinate 0 z = stripShift τ (Γ₁ z) := by
  rw [chartCoordinate_zero_eq R (openDisc_subset_pairSurface (d := d) (hn := hn) hz)]
  rfl

theorem gz_ein (s : ℝ) : gzBody τ s * (gzChiS τ s * gzSinIn s) = gzSinIn s * excisionCos 1 s :=
  gz_cross_in R s

/-! #### `one₃` on targets -/

include h in
/-- **`one₃`, targets**. -/
theorem gzOne₃Y :
    (gzA₁₃Y R h K₀in).comp (gzB₃₁Y R h K₀in) + (gzA₂₃Y R h).comp (gzB₃₂Y R h) =
      ContinuousLinearMap.id ℝ (gzY₃ rk) := by
  have hacI : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  have hacO : discMeasure ≪ (Sout).measure := polygonVolume_absolutelyContinuous (gzSout_valid R h)
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  set v := gzBodyTgtInv R h u
  set w := bodyReadY (V := V) R h.hL h.hδ K₀in v
  change (gzBodyTgt R h (bodyWriteY (V := V) R h.hL h.hδ K₀in w) +
    (gzInTgt R h (gzInTgtInv R h u) + gzOutTgt R h (gzOutTgtInv R h u)) : gzY₃ rk) =ᵐ[discMeasure] u
  filter_upwards [Lp.coeFn_add (gzBodyTgt R h (bodyWriteY (V := V) R h.hL h.hδ K₀in w))
      (gzInTgt R h (gzInTgtInv R h u) + gzOutTgt R h (gzOutTgtInv R h u)),
    Lp.coeFn_add (gzInTgt R h (gzInTgtInv R h u)) (gzOutTgt R h (gzOutTgtInv R h u)),
    gzBodyTgt_ae R h (bodyWriteY (V := V) R h.hL h.hδ K₀in w),
    hacI.ae_eq (bodyWriteY_ae R h.hL h.hδ K₀in w),
    hacI.ae_le (ae_inputCap_of_ae_strip R i₁ (δ := δ) (h.hρ R) zero_le_one K₀in
      (bodyReadY_ae R h.hL h.hδ K₀in v)),
    hacI.ae_eq (gzBodyTgtInv_ae R h u), gzInTgt_ae R h (gzInTgtInv R h u),
    hacI.ae_eq (gzInTgtInv_ae R h u), gzOutTgt_ae R h (gzOutTgtInv R h u),
    hacO.ae_eq (gzOutTgtInv_ae R h u), ae_restrict_mem isOpen_ball.measurableSet]
    with z h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hz
  rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h6, h7, h8, h9]
  have hzS := openDisc_subset_surface' (d := d) hz
  have hb := gzBody_sq_add (gzShift_pos R).le (Γ₁ z).1
  rw [gzSigmaIn_eq R hzS, gzSigmaOut_eq R hzS]
  by_cases hlt : (Γ₁ z).1 < L + 1
  · obtain ⟨hO, e4⟩ := h4 hlt
    have hzq : R.strip i₁ (Γ₁ z) = z := strip_chartCoordinate_of_openDisc R i₁ hz
    rw [e4, hzq, h5]
    simp only [map_smul]
    rw [gz_capTarget_inv' R h hz, gz_capTargetOut_inv' R h hz]
    have hχβ := gzChi_mul_body R hz
    have hr := mul_inv_cancel₀ (capStripRatio_pos R i₁ (L := L) (δ := δ) (Ioo_subset_Icc_self hO)).ne'
    linear_combination (norm := module)
      (hb + (gzBody τ (Γ₁ z).1 ^ 2 * gzChi R z ^ 2) * hr +
        (gzChi R z * gzBody τ (Γ₁ z).1 + gzBody τ (Γ₁ z).1) * hχβ) • u z
  · have hge : 2 ≤ (Γ₁ z).1 := by linarith [h.hL, not_lt.1 hlt]
    rw [gzBody_of_ge hge] at hb ⊢
    simp only [zero_smul, smul_zero, map_zero, zero_add, map_smul]
    rw [gz_capTarget_inv' R h hz, gz_capTargetOut_inv' R h hz]
    linear_combination (norm := module) hb • u z

/-! #### `cross₂` on targets -/

include h in
/-- **`cross₂`, targets**: `Q.b₃₂ ∘ Q.a₁₃ = Q.b₄₂ ∘ Q.a₁₄`. -/
theorem gzCross₂Y :
    (gzB₃₂Y R h).comp (gzA₁₃Y R h K₀in) = (gzB₄₂Y R h K₀in K₀out).comp (gzA₁₄Y R h) := by
  have hacI : (Sin).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  have hacO : (Sout).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  have hacOI : (Sout).measure ≪ (Sin).measure :=
    hacO.trans (polygonVolume_absolutelyContinuous (gzSin_valid R h))
  refine ContinuousLinearMap.ext fun y ↦ Prod.ext ?_ ?_
  · apply Lp.ext
    set v := bodyWriteY (V := V) R h.hL h.hδ K₀in y
    change (gzInTgtInv R h (gzBodyTgt R h v) : inputCapY (V := V) R i₁ L δ) =ᵐ[(Sin).measure]
      inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in (zInReadY (V := V) y)
    filter_upwards [gzInTgtInv_ae R h (gzBodyTgt R h v), hacI.ae_eq (gzBodyTgt_ae R h v),
      bodyWriteY_ae R h.hL h.hδ K₀in y,
      inputCapWriteY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in (zInReadY (V := V) y),
      ae_inputCap_of_ae_strip R i₁ (δ := δ) (h.hρ R) zero_le_one K₀in (zInReadY_ae (V := V) y),
      ae_mem_polygonOpenDisc (Sin)] with z e1 e2 e3 e4 e5 hz
    rw [e1, e2, e3, e4]
    simp only [map_smul]
    rw [gz_capTarget_inv R h hz]
    by_cases hlt : (Γ₁ z).1 < L + 1
    · obtain ⟨-, e5'⟩ := e5 hlt
      rw [e5', gzChi_eq R hz, gzSigmaIn_eq R (openDisc_subset_surface' hz)]
      have e := gz_ein R (Γ₁ z).1
      linear_combination (norm := module)
        ((capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * e) • y (Γ₁ z)
    · have hge : 2 ≤ (Γ₁ z).1 := by linarith [h.hL, not_lt.1 hlt]
      rw [gzBody_of_ge hge, excisionCos_of_ge (show (1 : ℝ) + 1 ≤ (Γ₁ z).1 by linarith)]
      simp
  · apply Lp.ext
    set v := bodyWriteY (V := V) R h.hL h.hδ K₀in y
    change (gzOutTgtInv R h (gzBodyTgt R h v) : outputCapY (V := V) R L' δ) =ᵐ[(Sout).measure]
      outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out (zOutReadY R h.hδ y)
    filter_upwards [gzOutTgtInv_ae R h (gzBodyTgt R h v), hacO.ae_eq (gzBodyTgt_ae R h v),
      hacOI.ae_eq (bodyWriteY_ae R h.hL h.hδ K₀in y),
      outputCapWriteY_ae R (h.hρ' R) zero_le_one h.hδ K₀out (zOutReadY R h.hδ y),
      ae_outputCap_of_ae_strip R (h.hρ' R) zero_le_one K₀out (zOutReadY_ae R h.hδ y),
      ae_mem_polygonOpenDisc (Sout)] with z e1 e2 e3 e4 e5 hz
    rw [e1, e2, e3, e4]
    have hzP := openDisc_subset_pairSurface (d := d) (hn := hn) hz
    have hzS := openDisc_subset_surface' (d := d) hz
    have hΓ0 := gz_hΓ0 R hz
    by_cases hd : R.endDepth 0 z < L' + 1
    · have hlt' : -(L' + 1) < (R.chartCoordinate 0 z).1 := by
        have := endDepth_zero_eq R hzP
        rw [hΓ0, stripShift_apply]
        simp only
        linarith
      obtain ⟨-, e5'⟩ := e5 hlt'
      rw [e5', hΓ0, stripShift_stripShift, gz_ecos_out]
      by_cases hs : (Γ₁ z).1 ≤ L + 1
      · obtain ⟨g1, -⟩ := gzSout_eq_neg_Sin R (L := L) (L' := L') (δ := δ) hz hs hd.le
        have hqC : Γ₁ z ∈ closedStrip := R.chartCoordinate_mem_closedStrip i₁ hzS
        have hzq : R.strip i₁ (Γ₁ z) = z := strip_chartCoordinate_of_openDisc R i₁ hz
        have hwI := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
        rw [hzq] at hwI
        simp only [map_smul]
        rw [capTargetInvOf_cross A (S := Sin) (S' := Sout) g1 hwI, gz_capTarget_inv R h hz,
          gzChi_eq R hz, gzSigmaOut_eq R hzS]
        have e := gz_cross_out R (Γ₁ z).1
        have key := gz_cross_ratio_out' R (L := L) (L' := L') (δ := δ) hqC
        rw [hzq] at key
        linear_combination (norm := module)
          (-(((Sout).weight z / (Sin).weight z) *
              (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹) * e -
            gzSinOut τ (Γ₁ z).1 * gzCosOut τ (Γ₁ z).1 * key) • y (Γ₁ z)
      · have hσ : gzSigmaOut R z = 0 := by
          rw [gzSigmaOut_eq R hzS]
          exact gzSinOut_of_ge (by linarith [h.hL, (gzShift_pos R).le, not_le.1 hs])
        rw [hσ, gzSinOut_of_ge (show -1 - τ ≤ (Γ₁ z).1 by
          linarith [h.hL, (gzShift_pos R).le, not_le.1 hs])]
        simp
    · have hs : (Γ₁ z).1 ≤ -2 - τ := by
        have := endDepth_zero_eq R hzP
        linarith [h.hL', not_lt.1 hd]
      have hge : (1 : ℝ) + 1 ≤ -(R.chartCoordinate 0 z).1 := by
        have := endDepth_zero_eq R hzP
        rw [hΓ0, stripShift_apply]
        simp only
        linarith [h.hL', not_lt.1 hd]
      rw [gzBody_of_le hs, excisionCos_of_ge hge]
      simp

/-! #### `cross₃` on targets -/

include h in
/-- **`cross₃`, targets**: `Q.a₁₃ ∘ Q.b₄₁ = Q.a₂₃ ∘ Q.b₄₂`. -/
theorem gzCross₃Y :
    (gzA₁₃Y R h K₀in).comp (gzB₄₁Y R h) = (gzA₂₃Y R h).comp (gzB₄₂Y R h K₀in K₀out) := by
  have hacI : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  have hacO : discMeasure ≪ (Sout).measure := polygonVolume_absolutelyContinuous (gzSout_valid R h)
  refine ContinuousLinearMap.ext fun y ↦ Lp.ext ?_
  set b := (zInReadY (V := V) y.1 + zOutWriteY R h.hδ y.2 : StripLp (E := V) 4)
  have hB : ∀ᵐ q ∂μ, b q = gzSinIn q.1 • y.1 q + gzSinOut τ q.1 • (shiftWeight δ τ q • y.2 (stripShift τ q)) := by
    filter_upwards [Lp.coeFn_add (zInReadY (V := V) y.1) (zOutWriteY R h.hδ y.2),
      zInReadY_ae (V := V) y.1, zOutWriteY_ae R h.hδ y.2] with q e0 e1 e2
    rw [e0, Pi.add_apply, e1, e2]
  change (gzBodyTgt R h (bodyWriteY (V := V) R h.hL h.hδ K₀in b) : gzY₃ rk) =ᵐ[discMeasure]
    (gzInTgt R h (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1) +
      gzOutTgt R h (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2) : gzY₃ rk)
  filter_upwards [gzBodyTgt_ae R h (bodyWriteY (V := V) R h.hL h.hδ K₀in b),
    hacI.ae_eq (bodyWriteY_ae R h.hL h.hδ K₀in b),
    hacI.ae_le (ae_inputCap_of_ae_strip R i₁ (δ := δ) (h.hρ R) zero_le_one K₀in hB),
    Lp.coeFn_add (gzInTgt R h (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1))
      (gzOutTgt R h (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2)),
    gzInTgt_ae R h (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1),
    gzOutTgt_ae R h (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2),
    hacI.ae_eq (inputCapWriteY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1),
    hacO.ae_eq (outputCapWriteY_ae R (h.hρ' R) zero_le_one h.hδ K₀out y.2),
    ae_restrict_mem isOpen_ball.measurableSet] with z e1 e2 e3 e4 e5 e6 e7 e8 hz
  rw [e1, e2, e4, Pi.add_apply, e5, e6, e7, e8]
  have hzP := openDisc_subset_pairSurface (d := d) (hn := hn) hz
  have hzS := openDisc_subset_surface' (d := d) hz
  have hΓ0 := gz_hΓ0 R hz
  rw [hΓ0, gz_ecos_out, gzSigmaIn_eq R hzS, gzSigmaOut_eq R hzS]
  by_cases hlt : (Γ₁ z).1 < L + 1
  · obtain ⟨-, e3'⟩ := e3 hlt
    rw [e3']
    by_cases hd : R.endDepth 0 z ≤ L' + 1
    · obtain ⟨g1, -⟩ := gzSout_eq_neg_Sin R (L := L) (L' := L') (δ := δ) hz hlt.le hd
      have hqC : Γ₁ z ∈ closedStrip := R.chartCoordinate_mem_closedStrip i₁ hzS
      have hzq : R.strip i₁ (Γ₁ z) = z := strip_chartCoordinate_of_openDisc R i₁ hz
      have hwI := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
      have hwO := (gzSout_weight_pos R (L' := L') (δ := δ) hqC).ne'
      have hro := (outputCapStripRatio_pos R (L := L') (δ := δ) (stripShift_mem_closedStrip τ hqC)).ne'
      have hr := (capStripRatio_pos R i₁ (L := L) (δ := δ) hqC).ne'
      have key := gz_cross_ratio_out R (L := L) (L' := L') (δ := δ) hqC
      rw [hzq] at hwI hwO key
      have k2 : (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * shiftWeight δ τ (Γ₁ z) =
          ((Sin).weight z / (Sout).weight z) *
            (outputCapStripRatio R (L := L') (δ := δ) (stripShift τ (Γ₁ z)))⁻¹ := by
        have hsw : shiftWeight δ τ (Γ₁ z) = capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z) *
            ((Sin).weight z / (Sout).weight z) /
              outputCapStripRatio R (L := L') (δ := δ) (stripShift τ (Γ₁ z)) := by
          rw [key, mul_div_assoc, div_self hro, mul_one]
        rw [hsw]
        field_simp
      simp only [map_smul, map_add, map_neg, smul_add]
      rw [capTargetOf_cross A (S := Sin) (S' := Sout) g1 hwI, gzChi_eq R hz]
      have ein := gz_ein R (Γ₁ z).1
      have eout := gz_cross_out R (Γ₁ z).1
      linear_combination (norm := module)
        ((capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * ein) •
            capTargetOf (Sin) A z (y.1 (Γ₁ z)) +
          ((capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * shiftWeight δ τ (Γ₁ z) * eout +
            gzSinOut τ (Γ₁ z).1 * gzCosOut τ (Γ₁ z).1 * k2) •
            capTargetOf (Sin) A z (y.2 (stripShift τ (Γ₁ z)))
    · have hs : (Γ₁ z).1 ≤ -2 - τ := by
        have := endDepth_zero_eq R hzP
        linarith [h.hL', not_le.1 hd]
      have hs1 : (Γ₁ z).1 ≤ 1 := by linarith [(gzShift_pos R).le]
      rw [gzBody_of_le hs, gzSinIn_of_le hs1, gzCosOut_of_le hs]
      simp
  · have hge : 2 ≤ (Γ₁ z).1 := by linarith [h.hL, not_lt.1 hlt]
    rw [gzBody_of_ge hge, excisionCos_of_ge (show (1 : ℝ) + 1 ≤ (Γ₁ z).1 by linarith),
      gzSinOut_of_ge (show -1 - τ ≤ (Γ₁ z).1 by linarith [(gzShift_pos R).le])]
    simp

/-! #### `cross₄` on targets -/

include h in
/-- **`cross₄`, targets**: `Q.a₁₄ ∘ Q.b₃₁ = Q.a₂₄ ∘ Q.b₃₂`. -/
theorem gzCross₄Y :
    (gzA₁₄Y R h).comp (gzB₃₁Y R h K₀in) = (gzA₂₄Y R h K₀in K₀out).comp (gzB₃₂Y R h) := by
  refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ ?_
  · apply Lp.ext
    set v := gzBodyTgtInv R h u
    change (zInReadY (V := V) (bodyReadY (V := V) R h.hL h.hδ K₀in v) : StripLp (E := V) 4) =ᵐ[μ]
      inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in (gzInTgtInv R h u)
    filter_upwards [zInReadY_ae (V := V) (bodyReadY (V := V) R h.hL h.hδ K₀in v),
      bodyReadY_ae R h.hL h.hδ K₀in v,
      inputCapReadY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in (gzInTgtInv R h u),
      ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
        (((gzBodyTgtInv_ae R h u).and (gzInTgtInv_ae R h u)).and (ae_mem_polygonOpenDisc (Sin))),
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 e3 e4 hq
    rw [e1, e2, e3]
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    by_cases hlt : q.1 < L + 1
    · obtain ⟨⟨f1, f2⟩, hz⟩ := e4 hlt
      have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
      rw [f1, f2, gzChi_eq R hz, gzSigmaIn_eq R (openDisc_subset_surface' hz), hΓ]
      have ein := gz_ein R q.1
      linear_combination (norm := module)
        (capStripRatio R i₁ (L := L) (δ := δ) q * ein) •
          capTargetInvOf (Sin) A (R.strip i₁ q) (u (R.strip i₁ q))
    · have hge : 2 ≤ q.1 := by linarith [h.hL, not_lt.1 hlt]
      rw [gzBody_of_ge hge, excisionCos_of_ge (show (1 : ℝ) + 1 ≤ q.1 by linarith)]
      simp
  · apply Lp.ext
    set v := gzBodyTgtInv R h u
    change (zOutReadY R h.hδ (bodyReadY (V := V) R h.hL h.hδ K₀in v) : StripLp (E := V) 4) =ᵐ[μ]
      outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out (gzOutTgtInv R h u)
    filter_upwards [zOutReadY_ae R h.hδ (bodyReadY (V := V) R h.hL h.hδ K₀in v),
      ae_stripShift (-τ) (bodyReadY_ae R h.hL h.hδ K₀in v),
      outputCapReadY_ae R (h.hρ' R) zero_le_one h.hδ K₀out (gzOutTgtInv R h u),
      ae_stripShift (-τ) (ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
        ((gzBodyTgtInv_ae R h u).and (ae_mem_polygonOpenDisc (Sin)))),
      ae_strip_of_ae_outputCap R (h.hρ' R) zero_le_one K₀out
        ((gzOutTgtInv_ae R h u).and (ae_mem_polygonOpenDisc (Sout))),
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q' e1 e2 e3 e4 e5 hq'
    rw [e1, e2, e3]
    set q := stripShift (-τ) q' with hqdef
    have hq'C : q' ∈ closedStrip := Ioo_subset_Icc_self hq'
    have hqC : q ∈ closedStrip := stripShift_mem_closedStrip _ hq'C
    have hq'q : q' = stripShift τ q := (stripShift_neg_stripShift τ q').symm
    have h0q : R.strip 0 q' = R.strip i₁ q := by rw [hq'q, strip_zero_shift]
    rw [h0q]
    by_cases hc : q'.1 ≤ -(L' + 1)
    · have hlow : q.1 ≤ -2 - τ := by
        rw [hqdef, stripShift_apply]
        linarith [h.hL']
      rw [gzBody_of_le hlow, excisionCos_of_ge (show (1 : ℝ) + 1 ≤ -q'.1 by linarith [h.hL'])]
      simp
    push Not at hc
    obtain ⟨f5, hz⟩ := e5 hc
    rw [h0q] at f5 hz
    have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
    have hzS := openDisc_subset_surface' (d := d) hz
    rw [f5, gzSigmaOut_eq R hzS, hΓ]
    by_cases hlt : q.1 < L + 1
    · obtain ⟨f4, -⟩ := e4 hlt
      have hd : R.endDepth 0 (R.strip i₁ q) ≤ L' + 1 := by
        rw [endDepth_zero_eq R (openDisc_subset_pairSurface hz), hΓ, hqdef, stripShift_apply]
        linarith
      obtain ⟨g1, -⟩ := gzSout_eq_neg_Sin R (L := L) (L' := L') (δ := δ) hz (by rw [hΓ]; linarith) hd
      have hwI := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
      have hwO := (gzSout_weight_pos R (L' := L') (δ := δ) hqC).ne'
      rw [f4, gzChi_eq R hz, hΓ, capTargetInvOf_cross A (S := Sin) (S' := Sout) g1 hwI, hq'q,
        gz_ecos_out]
      have key := gz_cross_ratio_out R (L := L) (L' := L') (δ := δ) hqC
      have hw := shiftWeight_mul δ τ q
      have k4 : shiftWeight δ (-τ) (stripShift τ q) * capStripRatio R i₁ (L := L) (δ := δ) q =
          outputCapStripRatio R (L := L') (δ := δ) (stripShift τ q) *
            ((Sout).weight (R.strip i₁ q) / (Sin).weight (R.strip i₁ q)) := by
        have hr : capStripRatio R i₁ (L := L) (δ := δ) q = shiftWeight δ τ q *
            outputCapStripRatio R (L := L') (δ := δ) (stripShift τ q) *
              ((Sout).weight (R.strip i₁ q) / (Sin).weight (R.strip i₁ q)) := by
          rw [← key]
          field_simp
        rw [hr, ← mul_assoc, ← mul_assoc, hw, one_mul]
      have eout := gz_cross_out R q.1
      linear_combination (norm := module)
        (shiftWeight δ (-τ) (stripShift τ q) * capStripRatio R i₁ (L := L) (δ := δ) q * eout +
          gzSinOut τ q.1 * gzCosOut τ q.1 * k4) •
          capTargetInvOf (Sin) A (R.strip i₁ q) (u (R.strip i₁ q))
    · have hge : L + 1 ≤ q.1 := not_lt.1 hlt
      rw [gzSinOut_of_ge (show -1 - τ ≤ q.1 by linarith [h.hL, (gzShift_pos R).le]),
        gzBody_of_ge (show 2 ≤ q.1 by linarith [h.hL])]
      simp

end Targets

end JainFirst.Unconditional.Polygon.Caps.Degree
