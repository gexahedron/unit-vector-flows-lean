module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdOne

/-!
# The crossed identities `cross₁`, `cross₂` of GZ on sources (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9):

* `cross₁`: `b₃₁ a₂₃ = b₄₁ a₂₄` (caps → strip body): through the disc, the input cap jet is lifted by
  `β χ σ_in = cos θ_in sin θ_in`, the output cap jet (other datum: reflected frame, weight ratio
  `S_in.weight / S_out.weight`) by `β χ σ_out = cos θ_out sin θ_out`; through the strips the same products
  appear with the cap read ratios and the output translation, and the weights agree
  (`gz_cross_ratio_out`);
* `cross₂`: `b₃₂ a₁₃ = b₄₂ a₁₄` (strip body → caps), the transposed computation.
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

/-! ### Scalar identities of the cutoffs -/

section Scalar

theorem signedStripTailLength_false (p : Point) : signedStripTailLength false p = p.1 := by
  simp [signedStripTailLength]

theorem gz_cross_in (s : ℝ) : gzBody τ s * (gzChiS τ s * gzSinIn s) = gzSinIn s * gzCosIn s := by
  by_cases hs : s ≤ 1
  · rw [gzSinIn_of_le hs]; ring
  · have hτ := (gzShift_pos R).le
    rw [gzBody, gzCosOut_of_ge (show -1 - τ ≤ s by linarith),
      gzChiS_of_ge R (show -3 - τ ≤ s by linarith)]
    ring

theorem gz_cross_out (s : ℝ) :
    gzBody τ s * (gzChiS τ s * gzSinOut τ s) = gzSinOut τ s * gzCosOut τ s := by
  by_cases hs : -1 - τ ≤ s
  · rw [gzSinOut_of_ge hs]; ring
  · by_cases hs2 : s ≤ -2 - τ
    · rw [gzBody_of_le hs2, gzCosOut_of_le hs2]; ring
    · rw [gzBody, gzCosIn_of_le (show s ≤ 1 by linarith [(gzShift_pos R).le]),
        gzChiS_of_ge R (show -3 - τ ≤ s by linarith)]
      ring

theorem strip_zero_shift (q : Point) : R.strip 0 (stripShift τ q) = R.strip i₁ q := by
  rw [strip_zero_eq]
  congr 1
  ext <;> simp [stripShift]

end Scalar

/-! ### The two bridges to the chart form -/

section Bridge

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L L' δ : ℝ}

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ

/-- **Bridge on the input datum**: a cutoff which is `f(s)` near `z` lifts to the strip jet of `f`. -/
theorem gzSin_jetLift_bridge {σ : ℂ → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ}
    (hz : z ∈ Floer.openDisc) (hs : (Γ₁ z).1 ≤ L + 1) (hσ : σ =ᶠ[𝓝 z] fun y ↦ f (Γ₁ y).1) :
    jetLift (V := V) (Sin) (inputCapDomain d) σ z = stripFibreJetField (sframe f) (Γ₁ z) := by
  have hfr := gzSin_coord R (L := L) (δ := δ) hz hs
  have hg : DifferentiableAt ℝ (fun p : Point ↦ f (signedStripTailLength false p)) (Γ₁ z) :=
    (hf.comp (contDiff_signedStripTailLength false)).differentiable (by simp) _
  have hσ' : σ =ᶠ[𝓝 z] fun y ↦ (fun p : Point ↦ f (signedStripTailLength false p)) (Γ₁ y) := by
    filter_upwards [hσ] with y hy
    rw [hy, signedStripTailLength_false]
  exact jetLift_eq_stripFibreJetField (surface_mem_nhds_of_mem_openDisc _ hz)
    (differentiableAt_gzCoord R hz) hg hfr.1 hfr.2 hσ'

/-- **Bridge on the output datum** (reflected frame): `jetLift = jetSign ∘ jet(f) ∘ jetSign`. -/
theorem gzSout_jetLift_bridge {σ : ℂ → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ}
    (hz : z ∈ Floer.openDisc) (hd : R.endDepth 0 z ≤ L' + 1) (hσ : σ =ᶠ[𝓝 z] fun y ↦ f (Γ₁ y).1)
    (a : V × V × V) :
    jetLift (Sout) (outputCapDomain d hn) σ z a =
      jetSign (stripFibreJetField (sframe f) (Γ₁ z) (jetSign a)) := by
  have hfr := gzSout_coord R (L' := L') (δ := δ) hz hd
  have hg : DifferentiableAt ℝ (fun p : Point ↦ f (signedStripTailLength false p)) (Γ₁ z) :=
    (hf.comp (contDiff_signedStripTailLength false)).differentiable (by simp) _
  have hσ' : σ =ᶠ[𝓝 z] fun y ↦ (fun p : Point ↦ f (signedStripTailLength false p)) (Γ₁ y) := by
    filter_upwards [hσ] with y hy
    rw [hy, signedStripTailLength_false]
  exact jetLift_eq_stripFibreJetField_neg (surface_mem_nhds_of_mem_openDisc _ hz)
    (differentiableAt_gzCoord R hz) hg hfr.1 hfr.2 hσ' a

theorem gzChi_mul_germ (σ : ℂ → ℝ) (f : ℝ → ℝ) {z : ℂ} (hz : z ∈ Floer.openDisc)
    (hσ : σ =ᶠ[𝓝 z] fun y ↦ f (Γ₁ y).1) :
    (fun y ↦ gzChi R y * σ y) =ᶠ[𝓝 z] fun y ↦ (fun s ↦ gzChiS τ s * f s) (Γ₁ y).1 := by
  filter_upwards [gzChi_germ R hz, hσ] with y h1 h2
  rw [h1, h2]

theorem mul_gzChi_germ (σ : ℂ → ℝ) (f : ℝ → ℝ) {z : ℂ} (hz : z ∈ Floer.openDisc)
    (hσ : σ =ᶠ[𝓝 z] fun y ↦ f (Γ₁ y).1) :
    (fun y ↦ σ y * gzChi R y) =ᶠ[𝓝 z] fun y ↦ (fun s ↦ gzChiS τ s * f s) (Γ₁ y).1 := by
  filter_upwards [gzChi_germ R hz, hσ] with y h1 h2
  rw [h1, h2, mul_comm]

end Bridge

/-! ### The weight ratios -/

section Ratio

variable {L L' δ : ℝ}

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ

theorem gzSin_weight_pos {q : Point} (hq : q ∈ closedStrip) : 0 < (Sin).weight (R.strip i₁ q) := by
  rw [(inputCapSobolevData_on_strip R i₁ (L := L) (δ := δ) hq).2]
  positivity

theorem gzSout_weight_pos {q : Point} (hq : q ∈ closedStrip) : 0 < (Sout).weight (R.strip i₁ q) := by
  rw [← strip_zero_shift R q, outputCapStrip_weight R (stripShift_mem_closedStrip _ hq)]
  positivity

/-- **The output weight identity of `cross₁`**. -/
theorem gz_cross_ratio_out {q : Point} (hq : q ∈ closedStrip) :
    capStripRatio R i₁ (L := L) (δ := δ) q * ((Sin).weight (R.strip i₁ q) / (Sout).weight (R.strip i₁ q)) =
      shiftWeight δ τ q * outputCapStripRatio R (L := L') (δ := δ) (stripShift τ q) := by
  have h1 := gzSin_weight_pos R (L := L) (δ := δ) hq
  have h2 := gzSout_weight_pos R (L' := L') (δ := δ) hq
  rw [capStripRatio, outputCapStripRatio, strip_zero_shift, shiftWeight]
  have e : Real.exp (δ * (|q.1| - |q.1 + τ|)) * Real.exp (δ * |(stripShift τ q).1|) =
      Real.exp (δ * |q.1|) := by
    rw [← Real.exp_add]
    congr 1
    simp only [stripShift_apply]
    ring
  field_simp
  rw [mul_comm (Real.exp _), ← e]
  ring

/-- **The output weight identity of `cross₂`**. -/
theorem gz_cross_ratio_out' {q : Point} (hq : q ∈ closedStrip) :
    (Sout).weight (R.strip i₁ q) / (Sin).weight (R.strip i₁ q) * (capStripRatio R i₁ (L := L) (δ := δ) q)⁻¹ =
      (outputCapStripRatio R (L := L') (δ := δ) (stripShift τ q))⁻¹ *
        shiftWeight δ (-τ) (stripShift τ q) := by
  have h1 := gzSin_weight_pos R (L := L) (δ := δ) hq
  have h2 := gzSout_weight_pos R (L' := L') (δ := δ) hq
  rw [capStripRatio, outputCapStripRatio, strip_zero_shift, shiftWeight]
  have e : Real.exp (δ * (|(stripShift τ q).1| - |(stripShift τ q).1 + -τ|)) * Real.exp (δ * |q.1|) =
      Real.exp (δ * |(stripShift τ q).1|) := by
    rw [← Real.exp_add]
    congr 1
    simp only [stripShift_apply]
    ring_nf
  field_simp
  rw [← e]
  ring

end Ratio

/-! ### `cross₁` and `cross₂` -/

section Cross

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

omit [FiniteDimensional ℝ V] in
theorem jetSign_eq_neg_one (a : V × V × V) : (a.1, (-1 : ℝ) • a.2.1, (-1 : ℝ) • a.2.2) = jetSign a := by
  rw [jetSign_apply]
  simp

/-- `σ_out` vanishes near points of host depth `> −1 − τ`. -/
theorem gzSigmaOut_eventually_zero {z : ℂ} (hz : z ∈ Floer.openDisc) (hs : -1 - τ < (Γ₁ z).1) :
    gzSigmaOut R =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hc : ContinuousAt (fun y ↦ (Γ₁ y).1) z :=
    continuous_fst.continuousAt.comp (differentiableAt_gzCoord R hz).continuousAt
  filter_upwards [gzSigmaOut_germ R hz, hc.eventually (Ioi_mem_nhds hs)] with y h1 h2
  rw [h1]
  exact gzSinOut_of_ge (le_of_lt h2)

/-- `χ` vanishes near points of output depth `> 4`. -/
theorem gzChi_eventually_zero {z : ℂ} (hz : z ∈ Floer.openDisc) (hd : 4 < R.endDepth 0 z) :
    gzChi R =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hwS := openDisc_subset_surface' (d := d) hz
  filter_upwards [isOpen_ball.mem_nhds hz, (R.endDepth_contDiffAt 0 hwS).continuousAt.eventually
    (Ioi_mem_nhds hd)] with y hy hyd
  rw [gzChi_of_mem R (DiscBoundaryExpansion.openDisc_subset_surface _ hy),
    capCutoffOf_eq_one (openDisc_subset_surface' hy) (show (3 : ℝ) + 1 ≤ R.endDepth 0 y by
      change (4 : ℝ) < R.endDepth 0 y at hyd; linarith)]
  ring

include h in
/-- **The body backward of an output cap forward, pointwise**. -/
theorem gz_bodyBwd_outFwd {z : ℂ} (hz : z ∈ Floer.openDisc) (a : V × V × V) :
    discBackwardJet (Sin) (inputCapDomain d) (gzBodyFieldInv R (A := A)) z
        (discForwardValue (Sout) (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z a,
          discForwardDeriv (Sout) (outputCapDomain d hn)
            (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z a) =
      ((Sin).weight z / (Sout).weight z) •
        jetLift (Sin) (inputCapDomain d) (fun y ↦ gzChi R y * gzSigmaOut R y) z (jetSign a) := by
  have hΦ : DifferentiableAt ℝ (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z :=
    (differentiableAt_gzSigmaOut R hz).smul_const _
  have hΨ : DifferentiableAt ℝ (gzBodyFieldInv R (A := A)) z :=
    (differentiableAt_gzChi R hz).smul_const _
  by_cases hs : (Γ₁ z).1 ≤ L + 1
  · by_cases hd : R.endDepth 0 z ≤ L' + 1
    · obtain ⟨e1, e2⟩ := gzSout_eq_neg_Sin R (δ := δ) hz hs hd
      have f1 : (Sin).first z = (-1 : ℝ) • (Sout).first z := by rw [e1, neg_one_smul, neg_neg]
      have f2 : (Sin).second z = (-1 : ℝ) • (Sout).second z := by rw [e2, neg_one_smul, neg_neg]
      rw [discBackwardJet_forward_ratio (gzSout_valid R h) hz hΦ hΨ (-1) f1 f2, jetSign_eq_neg_one]
      congr 1
      have hf : (fun w ↦ (gzBodyFieldInv R (A := A) w).comp (gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ)))) =
          fun w ↦ (gzChi R w * gzSigmaOut R w) • ContinuousLinearMap.id ℝ V :=
        funext fun w ↦ gz_field_comp _ _ w
      rw [hf, jetMul_smul_id (χ := fun y ↦ gzChi R y * gzSigmaOut R y)
        (uniqueDiffWithinAt_of_mem_nhds (surface_mem_nhds_of_mem_openDisc _ hz))
        ((differentiableAt_gzChi R hz).mul (differentiableAt_gzSigmaOut R hz)).differentiableWithinAt]
    · have hχ := gzChi_eventually_zero R hz (by linarith [h.hL', not_le.1 hd])
      have h0 : (fun w ↦ (gzBodyFieldInv R (A := A) w).comp
          (gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ)))) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hχ] with w hw
        rw [gz_field_comp, hw, zero_mul, zero_smul]
      have h0' : (fun y ↦ gzChi R y * gzSigmaOut R y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hχ] with w hw
        rw [hw, zero_mul]
      rw [discBackwardJet_forward_eq_zero hz hΦ hΨ h0, jetLift_eq_zero h0', zero_apply, smul_zero]
  · have hσ := gzSigmaOut_eventually_zero R hz (by linarith [h.hL, not_le.1 hs, (gzShift_pos R).le])
    have h0 : (fun w ↦ (gzBodyFieldInv R (A := A) w).comp
        (gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ)))) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hσ] with w hw
      rw [gz_field_comp, hw, mul_zero, zero_smul]
    have h0' : (fun y ↦ gzChi R y * gzSigmaOut R y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hσ] with w hw
      rw [hw, mul_zero]
    rw [discBackwardJet_forward_eq_zero hz hΦ hΨ h0, jetLift_eq_zero h0', zero_apply, smul_zero]

/-- **`b₃₁ ∘ a₂₃`, a.e. on the strip** (the disc route from the caps). -/
theorem gzB₃₁_gzA₂₃_ae (η : gzX₂ R γi γo L L' δ) :
    ((gzB₃₁ R h hF K₀in (gzA₂₃ R h hF η)).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      capStripRatio R i₁ (L := L) (δ := δ) q •
        stripFibreJetField (sframe (fun s ↦ gzSinIn s * gzCosIn s)) q (η.1.val (R.strip i₁ q)) +
      (shiftWeight δ τ q * outputCapStripRatio R (L := L') (δ := δ) (stripShift τ q)) •
        stripFibreJetField (sframe (fun s ↦ gzSinOut τ s * gzCosOut τ s)) q
          (jetSign (η.2.val (R.strip i₁ q))) := by
  have hI := gz_bwd_fwd_same_ae (gzSin_valid R h)
    (Φ := fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ))) (Ψ := gzBodyFieldInv R (A := A))
    (fun z hz ↦ (differentiableAt_gzSigmaIn R hz).smul_const _)
    (fun z hz ↦ (differentiableAt_gzChi R hz).smul_const _)
    (gzInFwd_value R h hF) (gzInFwd_deriv R h hF) (gzBodyBwd_ae R h hF) η.1
  have hO := backward_forward_ae (gzOutFwd_value R h hF) (gzOutFwd_deriv R h hF)
    (gzBodyBwd_ae R h hF) η.2
  have hT := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    ((((Lp.coeFn_add (gzBodyBwd R h hF (gzInFwd R h hF η.1)).val
      (gzBodyBwd R h hF (gzOutFwd R h hF η.2)).val).and hI).and hO).and (ae_mem_polygonOpenDisc (Sin)))
  filter_upwards [bodyRead_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in
      (gzBodyBwd R h hF (gzA₂₃ R h hF η)), hT,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change ((gzBodyRead R h hF K₀in (gzBodyBwd R h hF (gzA₂₃ R h hF η))).val : Point → V × V × V) q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · obtain ⟨⟨⟨f0, f1⟩, f2⟩, hO'⟩ := e2 hlt
    have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
    have hsum : (gzBodyBwd R h hF (gzA₂₃ R h hF η)).val (R.strip i₁ q) =
        (gzBodyBwd R h hF (gzInFwd R h hF η.1)).val (R.strip i₁ q) +
          (gzBodyBwd R h hF (gzOutFwd R h hF η.2)).val (R.strip i₁ q) := by
      change ((gzBodyBwd R h hF (gzInFwd R h hF η.1 + gzOutFwd R h hF η.2)).val : ℂ → V × V × V) _ = _
      rw [map_add]
      exact f0.trans (Pi.add_apply _ _ _)
    rw [hsum, f1, f2, gz_bodyBwd_outFwd R h hO', map_add, map_smul]
    have hIn : jetMul (Sin) (inputCapDomain d)
        (fun w ↦ (gzBodyFieldInv R (A := A) w).comp (gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ))))
        (R.strip i₁ q) = stripFibreJetField (sframe (fun s ↦ gzChiS τ s * gzSinIn s)) q := by
      have hf : (fun w ↦ (gzBodyFieldInv R (A := A) w).comp (gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ)))) =
          fun w ↦ (gzChi R w * gzSigmaIn R w) • ContinuousLinearMap.id ℝ V :=
        funext fun w ↦ gz_field_comp _ _ w
      rw [hf, jetMul_smul_id (χ := fun y ↦ gzChi R y * gzSigmaIn R y)
        (uniqueDiffWithinAt_of_mem_nhds (surface_mem_nhds_of_mem_openDisc _ hO'))
        ((differentiableAt_gzChi R hO').mul (differentiableAt_gzSigmaIn R hO')).differentiableWithinAt,
        gzSin_jetLift_bridge R (contDiff_gzChiS τ |>.mul contDiff_gzSinIn) hO' (by rw [hΓ]; linarith)
          (gzChi_mul_germ R _ _ hO' (gzSigmaIn_germ R hO')), hΓ]
    have hOut : jetLift (V := V) (Sin) (inputCapDomain d) (fun y ↦ gzChi R y * gzSigmaOut R y) (R.strip i₁ q) =
        stripFibreJetField (sframe (fun s ↦ gzChiS τ s * gzSinOut τ s)) q := by
      rw [gzSin_jetLift_bridge R ((contDiff_gzChiS τ).mul (contDiff_gzSinOut τ)) hO' (by rw [hΓ]; linarith)
          (gzChi_mul_germ R _ _ hO' (gzSigmaOut_germ R hO')), hΓ]
    rw [hIn, hOut, smul_add, smul_smul, sframe_jet_mul (contDiff_gzBody τ)
        ((contDiff_gzChiS τ).mul contDiff_gzSinIn),
      sframe_jet_mul (contDiff_gzBody τ) ((contDiff_gzChiS τ).mul (contDiff_gzSinOut τ)),
      gz_cross_ratio_out R hqC]
    have k1 : (fun s ↦ gzBody τ s * (gzChiS τ s * gzSinIn s)) = fun s ↦ gzSinIn s * gzCosIn s :=
      funext (gz_cross_in R)
    have k2 : (fun s ↦ gzBody τ s * (gzChiS τ s * gzSinOut τ s)) = fun s ↦ gzSinOut τ s * gzCosOut τ s :=
      funext (gz_cross_out R)
    rw [k1, k2]
  · have hge : 2 < q.1 := by linarith [h.hL]
    have hz1 : stripFibreJetField (sframe (V := V) (fun s ↦ gzSinIn s * gzCosIn s)) q = 0 := by
      refine ContinuousLinearMap.ext fun j ↦ ?_
      have hev : (fun s ↦ gzSinIn s * gzCosIn s) =ᶠ[𝓝 q.1] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hge] with s hs
        rw [gzCosIn_of_ge (le_of_lt hs), mul_zero]
      rw [sframe_jet_of_eventually_const hev, zero_smul]
      rfl
    have hz2 : stripFibreJetField (sframe (V := V) (fun s ↦ gzSinOut τ s * gzCosOut τ s)) q = 0 := by
      refine ContinuousLinearMap.ext fun j ↦ ?_
      have hev : (fun s ↦ gzSinOut τ s * gzCosOut τ s) =ᶠ[𝓝 q.1] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds (show -1 - τ < q.1 by linarith [(gzShift_pos R).le])] with s hs
        rw [gzSinOut_of_ge (le_of_lt hs), zero_mul]
      rw [sframe_jet_of_eventually_const hev, zero_smul]
      rfl
    rw [sframe_gzBody_jet_eq_zero (V := V) hge, smul_zero, hz1, hz2, zero_apply, zero_apply, smul_zero,
      smul_zero, add_zero]

/-- **`b₄₁ ∘ a₂₄`, a.e. on the strip** (the strip route from the caps). -/
theorem gzB₄₁_gzA₂₄_ae (η : gzX₂ R γi γo L L' δ) :
    ((gzB₄₁ R h (gzA₂₄ R γi γo h K₀in K₀out η)).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      capStripRatio R i₁ (L := L) (δ := δ) q •
        stripFibreJetField (sframe (fun s ↦ gzSinIn s * gzCosIn s)) q (η.1.val (R.strip i₁ q)) +
      (shiftWeight δ τ q * outputCapStripRatio R (L := L') (δ := δ) (stripShift τ q)) •
        stripFibreJetField (sframe (fun s ↦ gzSinOut τ s * gzCosOut τ s)) q
          (jetSign (η.2.val (R.strip i₁ q))) := by
  change ((zInWrite ci P h.hPi (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1) +
    zOutWrite R co P h.hPo h.hδ (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)).val :
      Point → V × V × V) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (zInWrite ci P h.hPi
      (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1)).val
      (zOutWrite R co P h.hPo h.hδ (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)).val,
    zInWrite_ae ci P h.hPi (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1),
    inputCapReadX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1,
    zOutWrite_ae R co P h.hPo h.hδ (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2),
    ae_stripShift τ (outputCapReadX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)]
    with q h0 h1 h2 h3 h4
  change ((zInWrite ci P h.hPi (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1)).val +
    (zOutWrite R co P h.hPo h.hδ (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)).val :
      Lp _ 4 _) q = _
  have hcos : stripCosFrame (V := V) 1 = sframe gzCosIn := by
    rw [stripCosFrame_eq_windowFrame]
    rfl
  have hrev : stripFibreJetField (stripCosFrameRev (V := V) 1) (stripShift τ q) =
      stripFibreJetField (sframe (gzCosOut τ)) q := by
    rw [← stripFibreJetField_comp_shift]
    congr 1
    funext p
    change excisionCos 1 (-(stripShift τ p).1) • ContinuousLinearMap.id ℝ V =
      gzCosOut τ (signedStripTailLength false p) • ContinuousLinearMap.id ℝ V
    rw [signedStripTailLength_false, stripShift_apply, gzCosOut]
    congr 2
    ring
  rw [h0, Pi.add_apply, h1, h2, h3, h4, strip_zero_shift, map_smul, map_smul, smul_smul, hcos,
    sframe_jet_mul contDiff_gzSinIn contDiff_gzCosIn, hrev,
    sframe_jet_mul (contDiff_gzSinOut τ) (contDiff_gzCosOut τ)]

/-- **`cross₁`**: `b₃₁ ∘ a₂₃ = b₄₁ ∘ a₂₄` (the two routes caps → strip body agree). -/
theorem gzCross₁ :
    (gzB₃₁ R h hF K₀in).comp (gzA₂₃ R h hF) = (gzB₄₁ R h).comp (gzA₂₄ R γi γo h K₀in K₀out) := by
  refine ContinuousLinearMap.ext fun η ↦ ?_
  apply Subtype.ext
  apply Lp.ext
  exact (gzB₃₁_gzA₂₃_ae R h hF K₀in η).trans (gzB₄₁_gzA₂₄_ae R h K₀in K₀out η).symm

include h in
/-- **The output cap backward of the body forward, pointwise**. -/
theorem gz_outBwd_bodyFwd {z : ℂ} (hz : z ∈ Floer.openDisc) (a : V × V × V) :
    discBackwardJet (Sout) (outputCapDomain d hn)
        (fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) z
        (discForwardValue (Sin) (gzBodyField R (A := A)) z a,
          discForwardDeriv (Sin) (inputCapDomain d) (gzBodyField R (A := A)) z a) =
      ((Sout).weight z / (Sin).weight z) •
        jetLift (Sout) (outputCapDomain d hn) (fun y ↦ gzSigmaOut R y * gzChi R y) z (jetSign a) := by
  have hΦ : DifferentiableAt ℝ (gzBodyField R (A := A)) z :=
    (differentiableAt_gzChi R hz).smul_const _
  have hΨ : DifferentiableAt ℝ (fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) z :=
    (differentiableAt_gzSigmaOut R hz).smul_const _
  by_cases hs : (Γ₁ z).1 ≤ L + 1
  · by_cases hd : R.endDepth 0 z ≤ L' + 1
    · obtain ⟨e1, e2⟩ := gzSout_eq_neg_Sin R (δ := δ) hz hs hd
      have f1 : (Sout).first z = (-1 : ℝ) • (Sin).first z := by rw [e1, neg_one_smul]
      have f2 : (Sout).second z = (-1 : ℝ) • (Sin).second z := by rw [e2, neg_one_smul]
      rw [discBackwardJet_forward_ratio (gzSin_valid R h) hz hΦ hΨ (-1) f1 f2, jetSign_eq_neg_one]
      congr 1
      have hf : (fun w ↦ (gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp (gzBodyField R (A := A) w)) =
          fun w ↦ (gzSigmaOut R w * gzChi R w) • ContinuousLinearMap.id ℝ V :=
        funext fun w ↦ gz_field_comp _ _ w
      rw [hf, jetMul_smul_id (χ := fun y ↦ gzSigmaOut R y * gzChi R y)
        (uniqueDiffWithinAt_of_mem_nhds (surface_mem_nhds_of_mem_openDisc _ hz))
        ((differentiableAt_gzSigmaOut R hz).mul (differentiableAt_gzChi R hz)).differentiableWithinAt]
    · have hχ := gzChi_eventually_zero R hz (by linarith [h.hL', not_le.1 hd])
      have h0 : (fun w ↦ (gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
          (gzBodyField R (A := A) w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hχ] with w hw
        rw [gz_field_comp, hw, mul_zero, zero_smul]
      have h0' : (fun y ↦ gzSigmaOut R y * gzChi R y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hχ] with w hw
        rw [hw, mul_zero]
      rw [discBackwardJet_forward_eq_zero hz hΦ hΨ h0, jetLift_eq_zero h0', zero_apply, smul_zero]
  · have hσ := gzSigmaOut_eventually_zero R hz (by linarith [h.hL, not_le.1 hs, (gzShift_pos R).le])
    have h0 : (fun w ↦ (gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
        (gzBodyField R (A := A) w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hσ] with w hw
      rw [gz_field_comp, hw, zero_mul, zero_smul]
    have h0' : (fun y ↦ gzSigmaOut R y * gzChi R y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hσ] with w hw
      rw [hw, zero_mul]
    rw [discBackwardJet_forward_eq_zero hz hΦ hΨ h0, jetLift_eq_zero h0', zero_apply, smul_zero]

theorem gz_cross_in' (s : ℝ) : gzChiS τ s * gzSinIn s * gzBody τ s = gzCosIn s * gzSinIn s := by
  have := gz_cross_in R s
  calc gzChiS τ s * gzSinIn s * gzBody τ s = gzBody τ s * (gzChiS τ s * gzSinIn s) := by ring
    _ = gzSinIn s * gzCosIn s := this
    _ = gzCosIn s * gzSinIn s := by ring

theorem gz_cross_out' (s : ℝ) :
    gzChiS τ s * gzSinOut τ s * gzBody τ s = gzCosOut τ s * gzSinOut τ s := by
  have := gz_cross_out R s
  calc gzChiS τ s * gzSinOut τ s * gzBody τ s = gzBody τ s * (gzChiS τ s * gzSinOut τ s) := by ring
    _ = gzSinOut τ s * gzCosOut τ s := this
    _ = gzCosOut τ s * gzSinOut τ s := by ring

omit [FiniteDimensional ℝ V] in
theorem stripCosFrameRev_shift (q : Point) :
    stripFibreJetField (stripCosFrameRev (V := V) 1) (stripShift τ q) =
      stripFibreJetField (sframe (gzCosOut τ)) q := by
  rw [← stripFibreJetField_comp_shift]
  congr 1
  funext p
  change excisionCos 1 (-(stripShift τ p).1) • ContinuousLinearMap.id ℝ V =
    gzCosOut τ (signedStripTailLength false p) • ContinuousLinearMap.id ℝ V
  rw [signedStripTailLength_false, stripShift_apply, gzCosOut]
  congr 2
  ring

omit [FiniteDimensional ℝ V] in
theorem stripCosFrame_one : stripCosFrame (V := V) 1 = sframe gzCosIn := by
  rw [stripCosFrame_eq_windowFrame]
  rfl

/-- **`cross₂`**: `b₃₂ ∘ a₁₃ = b₄₂ ∘ a₁₄` (the two routes strip body → caps agree). -/
theorem gzCross₂ :
    (gzB₃₂ R h hF).comp (gzA₁₃ R h hF K₀in) = (gzB₄₂ R γi γo h K₀in K₀out).comp (gzA₁₄ R h) := by
  have hacIn : (Sout).measure ≪ (Sin).measure :=
    (polygonMeasure_absolutelyContinuous_disc _).trans
      (polygonVolume_absolutelyContinuous (gzSin_valid R h))
  refine ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_
  · apply Subtype.ext
    apply Lp.ext
    change ((gzInBwd R h hF (gzBodyFwd R h hF (gzBodyWrite R h hF K₀in x))).val : ℂ → V × V × V)
      =ᵐ[(Sin).measure] ((inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (zInRead ci P h.hPi x)).val : ℂ → V × V × V)
    have hS1 := gz_bwd_fwd_same_ae (gzSin_valid R h)
      (Φ := gzBodyField R (A := A))
      (Ψ := fun w ↦ gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
      (fun z hz ↦ (differentiableAt_gzChi R hz).smul_const _)
      (fun z hz ↦ (differentiableAt_gzSigmaIn R hz).smul_const _)
      (gzBodyFwd_value R h hF) (gzBodyFwd_deriv R h hF) (gzInBwd_ae R h hF) (gzBodyWrite R h hF K₀in x)
    filter_upwards [hS1, bodyWrite_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in x,
      inputCapWriteX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in (zInRead ci P h.hPi x),
      ae_inputCap_of_ae_strip R i₁ (h.hρ R) zero_le_one K₀in (zInRead_ae ci P h.hPi (δ := δ) x),
      ae_mem_polygonOpenDisc (Sin)] with z e1 e2 e3 e4 hz
    rw [e1, e3]
    by_cases hlt : (Γ₁ z).1 < L + 1
    · obtain ⟨-, e4'⟩ := e4 hlt
      have hf : (fun w ↦ (gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
          (gzBodyField R (A := A) w)) =
          fun w ↦ (gzSigmaIn R w * gzChi R w) • ContinuousLinearMap.id ℝ V :=
        funext fun w ↦ gz_field_comp _ _ w
      rw [e2, e4', hf, jetMul_smul_id (χ := fun y ↦ gzSigmaIn R y * gzChi R y) (uniqueDiffWithinAt_of_mem_nhds
          (surface_mem_nhds_of_mem_openDisc _ hz))
        ((differentiableAt_gzSigmaIn R hz).mul (differentiableAt_gzChi R hz)).differentiableWithinAt,
        gzSin_jetLift_bridge R ((contDiff_gzChiS τ).mul contDiff_gzSinIn) hz hlt.le
          (mul_gzChi_germ R _ _ hz (gzSigmaIn_germ R hz)),
        map_smul, sframe_jet_mul ((contDiff_gzChiS τ).mul contDiff_gzSinIn) (contDiff_gzBody τ),
        stripCosFrame_one, sframe_jet_mul contDiff_gzCosIn contDiff_gzSinIn]
      have k : (fun s ↦ gzChiS τ s * gzSinIn s * gzBody τ s) = fun s ↦ gzCosIn s * gzSinIn s :=
        funext (gz_cross_in' R)
      rw [k]
    · have hge : 2 < (Γ₁ z).1 := by linarith [h.hL]
      rw [e2, sframe_gzBody_jet_eq_zero (V := V) hge, smul_zero, map_zero,
        stripFibreJetField_stripCosFrame_eq_zero (by linarith), smul_zero]
  · apply Subtype.ext
    apply Lp.ext
    change ((gzOutBwd R h hF (gzBodyFwd R h hF (gzBodyWrite R h hF K₀in x))).val : ℂ → V × V × V)
      =ᵐ[(Sout).measure] ((outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
        (zOutRead R co P h.hPo h.hδ x)).val : ℂ → V × V × V)
    have hBF := backward_forward_ae (gzBodyFwd_value R h hF) (gzBodyFwd_deriv R h hF)
      (gzOutBwd_ae R h hF) (gzBodyWrite R h hF K₀in x)
    filter_upwards [hBF, hacIn.ae_eq (bodyWrite_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in x),
      outputCapWriteX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out (zOutRead R co P h.hPo h.hδ x),
      ae_outputCap_of_ae_strip R (h.hρ' R) zero_le_one K₀out (zOutRead_ae R co P h.hPo h.hδ x),
      ae_mem_polygonOpenDisc (Sout)] with z e1 e2 e3 e4 hz
    have hzP := openDisc_subset_pairSurface (d := d) (hn := hn) hz
    have hΓ0 : R.chartCoordinate 0 z = stripShift τ (Γ₁ z) := by
      rw [chartCoordinate_zero_eq R hzP]
      rfl
    rw [e1, e3, gz_outBwd_bodyFwd R h hz]
    by_cases hd : R.endDepth 0 z < L' + 1
    · have hlt : -(L' + 1) < (R.chartCoordinate 0 z).1 := by
        have := endDepth_zero_eq R hzP
        rw [hΓ0, stripShift_apply]
        simp only
        linarith
      obtain ⟨-, e4'⟩ := e4 hlt
      rw [e2, e4', hΓ0, gzSout_jetLift_bridge R ((contDiff_gzChiS τ).mul (contDiff_gzSinOut τ)) hz hd.le
          (mul_gzChi_germ R _ _ hz (gzSigmaOut_germ R hz)), jetSign_jetSign, stripShift_stripShift,
        ← sframe_gzSinOut_jet_shift τ (stripShift τ (Γ₁ z)), stripShift_stripShift,
        stripCosFrameRev_shift, map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul,
        sframe_jet_mul ((contDiff_gzChiS τ).mul (contDiff_gzSinOut τ)) (contDiff_gzBody τ),
        sframe_jet_mul (contDiff_gzCosOut τ) (contDiff_gzSinOut τ)]
      have k : (fun s ↦ gzChiS τ s * gzSinOut τ s * gzBody τ s) = fun s ↦ gzCosOut τ s * gzSinOut τ s :=
        funext (gz_cross_out' R)
      have hzq : R.strip i₁ (Γ₁ z) = z := strip_chartCoordinate_of_openDisc R i₁ hz
      have key := gz_cross_ratio_out' R (L := L) (L' := L') (δ := δ)
        (R.chartCoordinate_mem_closedStrip i₁ (openDisc_subset_surface' hz))
      rw [hzq] at key
      rw [k, key]
    · have hs : (Γ₁ z).1 < -2 - τ := by
        have := endDepth_zero_eq R hzP
        linarith [h.hL', not_lt.1 hd]
      have hge : (1 : ℝ) + 1 < -(R.chartCoordinate 0 z).1 := by
        have := endDepth_zero_eq R hzP
        rw [hΓ0, stripShift_apply]
        simp only
        linarith [h.hL', not_lt.1 hd]
      rw [e2, sframe_gzBody_jet_eq_zero_low R hs, smul_zero]
      simp only [map_zero, smul_zero, stripFibreJetField_stripCosFrameRev_eq_zero hge]

end Cross

end JainFirst.Unconditional.Polygon.Caps.Degree
