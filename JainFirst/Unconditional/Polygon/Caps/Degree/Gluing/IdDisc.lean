module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdCross

/-!
# The identities `one₃`, `cross₃`, `cross₄` of GZ on sources (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9):

* `one₃`: `a₁₃ b₃₁ + a₂₃ b₃₂ = 1` on the glued disc (values: `β² + σ_in² + σ_out² = 1`, `χ β = β`);
* `cross₃`: `a₁₃ b₄₁ = a₂₃ b₄₂` (strips → glued disc, values);
* `cross₄`: `a₁₄ b₃₁ = a₂₄ b₃₂` (glued disc → strips, jets through the chain rule of the backward
  transplant).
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
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem sframe_jet_fst {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : Point) (j : V × V × V) :
    (stripFibreJetField (sframe f) q j).1 = f q.1 • j.1 := by
  rw [sframe_jet hf]

theorem stripFibreJetField_fst (A : Point → V →L[ℝ] V) (q : Point) (j : V × V × V) :
    (stripFibreJetField A q j).1 = A q j.1 := by
  rw [stripFibreJetField_apply]

theorem jetSign_fst (j : V × V × V) : (jetSign j).1 = j.1 := by
  rw [jetSign_apply]

theorem discBackwardJet_fst {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {S : SobolevData} {dc : Domain m} (Ψ : ℂ → E →L[ℝ] V) (z : ℂ) (p : E × (ℂ →L[ℝ] E)) :
    (discBackwardJet S dc Ψ z p).1 = S.weight z • Ψ z p.1 := by
  rw [discBackwardJet_apply]
  rfl

end Generic

section Disc

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane}
  {γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A) {Fam : ℂ → Submodule ℝ V} (hF : GZFam R ci co γi γo P L L' A Fam)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ
local notation "W" => gzDiscW rk

omit [FiniteDimensional ℝ V] in
theorem gz_A_symm_smul (c : ℝ) (v : Fin rk → ℂ) :
    (c • (A : V →L[ℝ] (Fin rk → ℂ))) ((c • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) v) = (c ^ 2) • v := by
  simp [smul_smul, sq]

theorem gzChi_of_body_ne_zero {z : ℂ} (hz : z ∈ Floer.openDisc) (hβ : gzBody τ (Γ₁ z).1 ≠ 0) :
    gzChi R z = 1 := by
  have hs : -2 - τ < (Γ₁ z).1 := lt_of_not_ge fun h' ↦ hβ (gzBody_of_le h')
  have h3 : R.endDepth 0 z < 3 := by
    rw [endDepth_zero_eq R (openDisc_subset_pairSurface hz)]
    linarith
  exact (gzChi_eventually_one R hz h3).self_of_nhds

include h in
/-- **The value of `a₁₃ ∘ b₃₁`**: multiplication by `β²`. -/
theorem gzA₁₃_gzB₃₁_value (u : gzX₃ R hF) :
    valueL ((gzA₁₃ R h hF K₀in (gzB₃₁ R h hF K₀in u) : gzX₃ R hF) : W) =ᵐ[discMeasure] fun z ↦
      gzBody τ (Γ₁ z).1 ^ 2 • valueL (u : W) z := by
  have hac : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  set η := gzBodyBwd R h hF u
  set y := gzBodyRead R h hF K₀in η
  have hW := bodyWrite_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in y
  have hR := ae_inputCap_of_ae_strip R i₁ (δ := δ) (h.hρ R) zero_le_one K₀in
    (bodyRead_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in η)
  filter_upwards [gzBodyFwd_value R h hF (gzBodyWrite R h hF K₀in y), hac.ae_eq hW, hac.ae_le hR,
    hac.ae_eq (gzBodyBwd_ae R h hF u), ae_restrict_mem isOpen_ball.measurableSet] with z e1 e2 e3 e4 hz
  change valueL ((gzBodyFwd R h hF (gzBodyWrite R h hF K₀in y) : gzX₃ R hF) : W) z = _
  rw [e1, discForwardValue_eq]
  have h3 : ((gzBodyWrite R h hF K₀in y).val z).1 =
      ((capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * gzBody τ (Γ₁ z).1) • (y.val (Γ₁ z)).1 := by
    rw [e2, Prod.smul_fst, sframe_jet_fst (contDiff_gzBody τ), smul_smul]
  by_cases hβ : gzBody τ (Γ₁ z).1 = 0
  · rw [h3, hβ]
    simp
  have hlt : (Γ₁ z).1 < L + 1 := by
    by_contra h'
    exact hβ (gzBody_of_ge (by linarith [h.hL, not_lt.1 h']))
  obtain ⟨hO, e3'⟩ := e3 hlt
  have hzq : R.strip i₁ (Γ₁ z) = z := strip_chartCoordinate_of_openDisc R i₁ hz
  have hqC : Γ₁ z ∈ closedStrip := Ioo_subset_Icc_self hO
  have hr := (capStripRatio_pos R i₁ (L := L) (δ := δ) hqC).ne'
  have hw := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
  rw [hzq] at hw
  have h2 : (y.val (Γ₁ z)).1 = (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z) * gzBody τ (Γ₁ z).1) •
      (η.val z).1 := by
    rw [e3', hzq, Prod.smul_fst, sframe_jet_fst (contDiff_gzBody τ), smul_smul]
  have h1 : (η.val z).1 = ((Sin).weight z * gzChi R z) • A.symm (valueL (u : W) z) := by
    rw [e4, discBackwardJet_fst, smul_apply, smul_smul]
    rfl
  rw [h3, h2, h1]
  simp only [smul_smul, map_smul, smul_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [gzChi_of_body_ne_zero R hz hβ]
  congr 1
  field_simp

include h in
/-- **`one₃`**: `a₁₃ ∘ b₃₁ + a₂₃ ∘ b₃₂ = 1` on the glued disc. -/
theorem gzOne₃ :
    (gzA₁₃ R h hF K₀in).comp (gzB₃₁ R h hF K₀in) + (gzA₂₃ R h hF).comp (gzB₃₂ R h hF) =
      ContinuousLinearMap.id ℝ (gzX₃ R hF) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  apply Subtype.ext
  apply valueL_injective
  apply Lp.ext
  change (valueL (((gzA₁₃ R h hF K₀in (gzB₃₁ R h hF K₀in u) : gzX₃ R hF) : W) +
      (((gzInFwd R h hF (gzInBwd R h hF u) : gzX₃ R hF) : W) +
      ((gzOutFwd R h hF (gzOutBwd R h hF u) : gzX₃ R hF) : W))) : ℂ → Fin rk → ℂ)
    =ᵐ[discMeasure] valueL (u : W)
  rw [map_add, map_add]
  have hI := forward_backward_value_ae (gzSin_valid R h) (gzInFwd_value R h hF) (gzInBwd_ae R h hF) u
  have hO := forward_backward_value_ae (gzSout_valid R h) (gzOutFwd_value R h hF) (gzOutBwd_ae R h hF) u
  filter_upwards [Lp.coeFn_add (valueL ((gzA₁₃ R h hF K₀in (gzB₃₁ R h hF K₀in u) : gzX₃ R hF) : W))
      (valueL ((gzInFwd R h hF (gzInBwd R h hF u) : gzX₃ R hF) : W) +
        valueL ((gzOutFwd R h hF (gzOutBwd R h hF u) : gzX₃ R hF) : W)),
    Lp.coeFn_add (valueL ((gzInFwd R h hF (gzInBwd R h hF u) : gzX₃ R hF) : W))
      (valueL ((gzOutFwd R h hF (gzOutBwd R h hF u) : gzX₃ R hF) : W)),
    gzA₁₃_gzB₃₁_value R h hF K₀in u, hI, hO, ae_restrict_mem isOpen_ball.measurableSet]
    with z h0 h1 h2 h3 h4 hz
  rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4]
  have hzS := openDisc_subset_surface' (d := d) hz
  rw [gz_A_symm_smul, gz_A_symm_smul, gzSigmaIn_eq R hzS, gzSigmaOut_eq R hzS, ← add_smul, ← add_smul,
    ← add_assoc, gzBody_sq_add (gzShift_pos R).le, one_smul]

/-! #### `cross₃` -/

include h in
/-- The value of `R.a₁₃ ∘ R.b₄₁`. -/
theorem gzA₁₃_gzB₄₁_value (y : gzX₄ ci co δ) :
    valueL ((gzA₁₃ R h hF K₀in (gzB₄₁ R h y) : gzX₃ R hF) : W) =ᵐ[discMeasure] fun z ↦
      if (Γ₁ z).1 < L + 1 then
        (gzChi R z * ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ *
          gzBody τ (Γ₁ z).1 * gzSinIn (Γ₁ z).1) • (A : V →L[ℝ] (Fin rk → ℂ)) (y.1.val (Γ₁ z)).1 +
        (gzChi R z * ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ *
          gzBody τ (Γ₁ z).1 * shiftWeight δ τ (Γ₁ z) * gzSinOut τ (Γ₁ z).1) •
            (A : V →L[ℝ] (Fin rk → ℂ)) (y.2.val (stripShift τ (Γ₁ z))).1
      else 0 := by
  have hac : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  have hW := bodyWrite_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in (gzB₄₁ R h y)
  have hB : ∀ᵐ q ∂μ, ((gzB₄₁ R h y).val q).1 = gzSinIn q.1 • (y.1.val q).1 +
      shiftWeight δ τ q • (gzSinOut τ q.1 • (y.2.val (stripShift τ q)).1) := by
    filter_upwards [Lp.coeFn_add (zInWrite ci P h.hPi y.1).val (zOutWrite R co P h.hPo h.hδ y.2).val,
      zInWrite_ae ci P h.hPi y.1, zOutWrite_ae R co P h.hPo h.hδ y.2] with q e0 e1 e2
    have e : (gzB₄₁ R h y).val q =
        ((zInWrite ci P h.hPi y.1).val + (zOutWrite R co P h.hPo h.hδ y.2).val : Lp _ 4 _) q := rfl
    rw [e, e0, Pi.add_apply, e1, e2, Prod.fst_add, sframe_jet_fst contDiff_gzSinIn, Prod.smul_fst,
      sframe_jet_fst (contDiff_gzSinOut τ)]
  have hT := ae_inputCap_of_ae_strip R i₁ (δ := δ) (h.hρ R) zero_le_one K₀in hB
  filter_upwards [gzBodyFwd_value R h hF (gzBodyWrite R h hF K₀in (gzB₄₁ R h y)), hac.ae_eq hW,
    hac.ae_le hT] with z e1 e2 e3
  change valueL ((gzBodyFwd R h hF (gzBodyWrite R h hF K₀in (gzB₄₁ R h y)) : gzX₃ R hF) : W) z = _
  rw [e1, discForwardValue_eq, e2, Prod.smul_fst, sframe_jet_fst (contDiff_gzBody τ)]
  split_ifs with hlt
  · obtain ⟨-, e3'⟩ := e3 hlt
    rw [e3']
    simp only [smul_add, smul_smul, map_add, map_smul, smul_apply]
    module
  · have hge : 2 < (Γ₁ z).1 := by linarith [h.hL, not_lt.1 hlt]
    rw [gzBody_of_ge (le_of_lt hge)]
    simp

include h in
/-- The value of `R.a₂₃ ∘ R.b₄₂`. -/
theorem gzA₂₃_gzB₄₂_value (y : gzX₄ ci co δ) :
    valueL ((gzA₂₃ R h hF (gzB₄₂ R γi γo h K₀in K₀out y) : gzX₃ R hF) : W) =ᵐ[discMeasure] fun z ↦
      (gzSigmaIn R z * ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ *
          excisionCos 1 (Γ₁ z).1) • (A : V →L[ℝ] (Fin rk → ℂ)) (y.1.val (Γ₁ z)).1 +
        (gzSigmaOut R z * ((Sout).weight z)⁻¹ *
          (outputCapStripRatio R (L := L') (δ := δ) (R.chartCoordinate 0 z))⁻¹ *
          excisionCos 1 (-(R.chartCoordinate 0 z).1)) •
            (A : V →L[ℝ] (Fin rk → ℂ)) (y.2.val (R.chartCoordinate 0 z)).1 := by
  have hacI : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  have hacO : discMeasure ≪ (Sout).measure := polygonVolume_absolutelyContinuous (gzSout_valid R h)
  change valueL (((gzInFwd R h hF (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1) +
      gzOutFwd R h hF (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2) : gzX₃ R hF) : W))
    =ᵐ[discMeasure] _
  rw [Submodule.coe_add, map_add]
  filter_upwards [Lp.coeFn_add
      (valueL ((gzInFwd R h hF (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1) :
        gzX₃ R hF) : W))
      (valueL ((gzOutFwd R h hF (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2) :
        gzX₃ R hF) : W)),
    gzInFwd_value R h hF (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1),
    gzOutFwd_value R h hF (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2),
    hacI.ae_eq (inputCapWriteX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1),
    hacO.ae_eq (outputCapWriteX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2)]
    with z e0 e1 e2 e3 e4
  rw [e0, Pi.add_apply, e1, e2, discForwardValue_eq, discForwardValue_eq, e3, e4, Prod.smul_fst,
    stripFibreJetField_fst, Prod.smul_fst, jetSign_fst, stripFibreJetField_fst]
  simp only [stripCosFrame, stripCosFrameRev, smul_apply, ContinuousLinearMap.id_apply,
    smul_smul, map_smul]
  module

include h in
/-- **`cross₃`**: `a₁₃ ∘ b₄₁ = a₂₃ ∘ b₄₂` (the two routes strips → glued disc agree). -/
theorem gzCross₃ :
    (gzA₁₃ R h hF K₀in).comp (gzB₄₁ R h) = (gzA₂₃ R h hF).comp (gzB₄₂ R γi γo h K₀in K₀out) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  apply Subtype.ext
  apply valueL_injective
  apply Lp.ext
  filter_upwards [gzA₁₃_gzB₄₁_value R h hF K₀in y, gzA₂₃_gzB₄₂_value R h hF K₀in K₀out y,
    ae_restrict_mem isOpen_ball.measurableSet] with z e1 e2 hz
  change valueL ((gzA₁₃ R h hF K₀in (gzB₄₁ R h y) : gzX₃ R hF) : W) z =
    valueL ((gzA₂₃ R h hF (gzB₄₂ R γi γo h K₀in K₀out y) : gzX₃ R hF) : W) z
  rw [e1, e2]
  have hzS := openDisc_subset_surface' (d := d) hz
  have hzP := openDisc_subset_pairSurface (d := d) (hn := hn) hz
  have hΓ0 : R.chartCoordinate 0 z = stripShift τ (Γ₁ z) := by
    rw [chartCoordinate_zero_eq R hzP]
    rfl
  rw [hΓ0, gzSigmaIn_eq R hzS, gzSigmaOut_eq R hzS]
  split_ifs with hlt
  · have hqC : Γ₁ z ∈ closedStrip := R.chartCoordinate_mem_closedStrip i₁ hzS
    have hzq : R.strip i₁ (Γ₁ z) = z := strip_chartCoordinate_of_openDisc R i₁ hz
    have hr := (capStripRatio_pos R i₁ (L := L) (δ := δ) hqC).ne'
    have hw := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
    have hw' := (gzSout_weight_pos R (L' := L') (δ := δ) hqC).ne'
    have hro := (outputCapStripRatio_pos R (L := L') (δ := δ) (stripShift_mem_closedStrip τ hqC)).ne'
    have key := gz_cross_ratio_out R (L := L) (L' := L') (δ := δ) hqC
    rw [hzq] at hw hw' key
    rw [gzChi_eq R hz]
    have c1 : gzChiS τ (Γ₁ z).1 * ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ *
        gzBody τ (Γ₁ z).1 * gzSinIn (Γ₁ z).1 = gzSinIn (Γ₁ z).1 * ((Sin).weight z)⁻¹ *
        (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * excisionCos 1 (Γ₁ z).1 := by
      have := gz_cross_in R (Γ₁ z).1
      simp only [gzCosIn] at this
      linear_combination ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * this
    have c2 : gzChiS τ (Γ₁ z).1 * ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ *
        gzBody τ (Γ₁ z).1 * shiftWeight δ τ (Γ₁ z) * gzSinOut τ (Γ₁ z).1 =
        gzSinOut τ (Γ₁ z).1 * ((Sout).weight z)⁻¹ *
          (outputCapStripRatio R (L := L') (δ := δ) (stripShift τ (Γ₁ z)))⁻¹ *
          excisionCos 1 (-(stripShift τ (Γ₁ z)).1) := by
      have e := gz_cross_out R (Γ₁ z).1
      have ecos : excisionCos 1 (-(stripShift τ (Γ₁ z)).1) = gzCosOut τ (Γ₁ z).1 := by
        rw [stripShift_apply, gzCosOut]
        ring_nf
      rw [ecos]
      have k2 : ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ *
          shiftWeight δ τ (Γ₁ z) = ((Sout).weight z)⁻¹ *
            (outputCapStripRatio R (L := L') (δ := δ) (stripShift τ (Γ₁ z)))⁻¹ := by
        have hsw : shiftWeight δ τ (Γ₁ z) = capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z) *
            ((Sin).weight z / (Sout).weight z) /
              outputCapStripRatio R (L := L') (δ := δ) (stripShift τ (Γ₁ z)) := by
          rw [key, mul_div_assoc, div_self hro, mul_one]
        rw [hsw]
        field_simp
      linear_combination (gzSinOut τ (Γ₁ z).1 * gzCosOut τ (Γ₁ z).1) * k2 +
        ((Sin).weight z)⁻¹ * (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ * shiftWeight δ τ (Γ₁ z) * e
    rw [c1, c2]
  · have hge : L + 1 ≤ (Γ₁ z).1 := not_lt.1 hlt
    rw [excisionCos_of_ge (show (1 : ℝ) + 1 ≤ (Γ₁ z).1 by linarith [h.hL]),
      gzSinOut_of_ge (show -1 - τ ≤ (Γ₁ z).1 by linarith [h.hL, (gzShift_pos R).le])]
    simp

end Disc

end JainFirst.Unconditional.Polygon.Caps.Degree
