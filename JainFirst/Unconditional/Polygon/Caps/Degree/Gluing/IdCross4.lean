module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdDisc

/-!
# The identity `cross₄` of GZ on sources (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9):
`a₁₄ b₃₁ = a₂₄ b₃₂` (glued disc → strips). On each strip both routes are backward coefficients of the
input datum (the output cap one after the jet reflection with the weight ratio,
`gz_jetSign_discBackwardJet`), multiplied by strip frames; by the chain rule of the backward transplant
both are backward coefficients of composite fields, which agree near the point
(`sin θ_in β χ = cos θ_in σ_in`, `sin θ_out β χ = cos θ_out σ_out`); the weights agree.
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

section Cross₄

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
theorem gz_sframe_comp (f : ℝ → ℝ) (c : ℝ) (q : Point) :
    (sframe (V := V) f q).comp (c • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) =
      (f q.1 * c) • (A.symm : (Fin rk → ℂ) →L[ℝ] V) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [sframe_apply, smul_smul, mul_comm]

omit [FiniteDimensional ℝ V] in
/-- **The chain rule on the input datum in the host chart**. -/
theorem gz_chain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {Ψ : ℂ → (Fin rk → ℂ) →L[ℝ] V} {z : ℂ}
    (hz : z ∈ Floer.openDisc) (hs : (Γ₁ z).1 ≤ L + 1) (hΨ : DifferentiableAt ℝ Ψ z)
    (p : (Fin rk → ℂ) × (ℂ →L[ℝ] (Fin rk → ℂ))) :
    stripFibreJetField (sframe f) (Γ₁ z) (discBackwardJet (Sin) (inputCapDomain d) Ψ z p) =
      discBackwardJet (Sin) (inputCapDomain d) (fun y ↦ (sframe f (Γ₁ y)).comp (Ψ y)) z p := by
  have hfr := gzSin_coord R (L := L) (δ := δ) hz hs
  exact gz_stripFibreJetField_discBackwardJet (surface_mem_nhds_of_mem_openDisc _ hz)
    (differentiableAt_gzCoord R hz) ((differentiable_sframe hf) _) hΨ hfr.1 hfr.2 p

/-- **`cross₄`, input strip**. -/
theorem gzCross₄_in (u : gzX₃ R hF) :
    ((zInRead ci P h.hPi (gzBodyRead R h hF K₀in (gzBodyBwd R h hF u))).val : Point → V × V × V) =ᵐ[μ]
      (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in (gzInBwd R h hF u)).val := by
  have hT := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    (((gzBodyBwd_ae R h hF u).and (gzInBwd_ae R h hF u)).and (ae_mem_polygonOpenDisc (Sin)))
  filter_upwards [zInRead_ae ci P h.hPi (gzBodyRead R h hF K₀in (gzBodyBwd R h hF u)),
    bodyRead_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in (gzBodyBwd R h hF u),
    inputCapReadX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in (gzInBwd R h hF u), hT,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 e3 e4 hq
  rw [e1, e2, e3]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · obtain ⟨⟨f1, f2⟩, hz⟩ := e4 hlt
    have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
    rw [f1, f2, map_smul, sframe_jet_mul contDiff_gzSinIn (contDiff_gzBody τ), stripCosFrame_one]
    congr 1
    have hs : (Γ₁ (R.strip i₁ q)).1 ≤ L + 1 := by rw [hΓ]; linarith
    have c1 := gz_chain R (L := L) (δ := δ) (Ψ := gzBodyFieldInv R (A := A))
      (contDiff_gzSinIn.mul (contDiff_gzBody τ)) hz hs
      ((differentiableAt_gzChi R hz).smul_const _)
      (valueL (u : W) (R.strip i₁ q), derivativeL (u : W) (R.strip i₁ q))
    have c2 := gz_chain R (L := L) (δ := δ)
      (Ψ := fun w ↦ gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) contDiff_gzCosIn hz hs
      ((differentiableAt_gzSigmaIn R hz).smul_const _)
      (valueL (u : W) (R.strip i₁ q), derivativeL (u : W) (R.strip i₁ q))
    rw [hΓ] at c1 c2
    rw [c1, c2]
    have hfield : (fun y ↦ (sframe (V := V) (fun s ↦ gzSinIn s * gzBody τ s) (Γ₁ y)).comp
        (gzBodyFieldInv R (A := A) y)) =ᶠ[𝓝 (R.strip i₁ q)]
        fun y ↦ (sframe (V := V) gzCosIn (Γ₁ y)).comp
          (gzSigmaIn R y • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      rw [gz_sframe_comp, gz_sframe_comp, gzChi_eq R hy, gzSigmaIn_eq R (openDisc_subset_surface' hy)]
      congr 1
      have := gz_cross_in R (Γ₁ y).1
      linear_combination this
    rw [gz_discBackwardJet_congr hfield]
  · have hge : 2 < q.1 := by linarith [h.hL]
    rw [sframe_gzBody_jet_eq_zero (V := V) hge, smul_zero, map_zero,
      stripFibreJetField_stripCosFrame_eq_zero (by linarith), smul_zero]

set_option maxHeartbeats 6400000 in
/-- **`cross₄`, output strip** (output coordinates). -/
theorem gzCross₄_out (u : gzX₃ R hF) :
    ((zOutRead R co P h.hPo h.hδ (gzBodyRead R h hF K₀in (gzBodyBwd R h hF u))).val :
      Point → V × V × V) =ᵐ[μ]
      (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out (gzOutBwd R h hF u)).val := by
  have hTi := ae_stripShift (-τ) (ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    ((gzBodyBwd_ae R h hF u).and (ae_mem_polygonOpenDisc (Sin))))
  have hTo := ae_strip_of_ae_outputCap R (h.hρ' R) zero_le_one K₀out
    ((gzOutBwd_ae R h hF u).and (ae_mem_polygonOpenDisc (Sout)))
  filter_upwards [zOutRead_ae R co P h.hPo h.hδ (gzBodyRead R h hF K₀in (gzBodyBwd R h hF u)),
    ae_stripShift (-τ) (bodyRead_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in (gzBodyBwd R h hF u)),
    outputCapReadX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out (gzOutBwd R h hF u), hTi, hTo,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q' e1 e2 e3 e4 e5 hq'
  rw [e1, e2, e3]
  set q := stripShift (-τ) q' with hqdef
  have hq'C : q' ∈ closedStrip := Ioo_subset_Icc_self hq'
  have hqC : q ∈ closedStrip := stripShift_mem_closedStrip _ hq'C
  have hq'q : q' = stripShift τ q := (stripShift_neg_stripShift τ q').symm
  have h0q : R.strip 0 q' = R.strip i₁ q := by rw [hq'q, strip_zero_shift]
  have hq1 : q.1 = q'.1 - τ := by rw [hqdef, stripShift_apply]; ring
  rw [← sframe_gzSinOut_jet_shift τ q', h0q]
  by_cases hc : q'.1 ≤ -(L' + 1)
  · have hlow : q.1 < -2 - τ := by linarith [h.hL']
    rw [sframe_gzBody_jet_eq_zero_low R hlow, smul_zero, map_zero, smul_zero,
      stripFibreJetField_stripCosFrameRev_eq_zero (by linarith [h.hL']), smul_zero]
  push Not at hc
  obtain ⟨f5, hz⟩ := e5 hc
  rw [h0q] at f5 hz
  by_cases hlt : q.1 < L + 1
  · obtain ⟨f4, -⟩ := e4 hlt
    have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
    have hs : (Γ₁ (R.strip i₁ q)).1 ≤ L + 1 := by rw [hΓ]; linarith
    have hd : R.endDepth 0 (R.strip i₁ q) ≤ L' + 1 := by
      rw [endDepth_zero_eq R (openDisc_subset_pairSurface hz), hΓ]
      linarith
    obtain ⟨g1, g2⟩ := gzSout_eq_neg_Sin R (δ := δ) hz hs hd
    have hwI := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
    have hsign := gz_jetSign_discBackwardJet (S := Sin) (S' := Sout) (d := inputCapDomain d)
      (d' := outputCapDomain d hn)
      (Ψ := fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
      (surface_mem_nhds_of_mem_openDisc _ hz) (surface_mem_nhds_of_mem_openDisc _ hz) g1 g2 hwI
      (valueL (u : W) (R.strip i₁ q), derivativeL (u : W) (R.strip i₁ q))
    have hrev : stripFibreJetField (stripCosFrameRev (V := V) 1) q' =
        stripFibreJetField (sframe (gzCosOut τ)) q := by
      rw [hq'q]
      exact stripCosFrameRev_shift R q
    rw [f4]
    rw [f5]
    rw [hsign]
    rw [hrev]
    rw [map_smul, map_smul, smul_smul, smul_smul]
    rw [sframe_jet_mul (contDiff_gzSinOut τ) (contDiff_gzBody τ)]
    have c1 := gz_chain R (L := L) (δ := δ) (Ψ := gzBodyFieldInv R (A := A))
      ((contDiff_gzSinOut τ).mul (contDiff_gzBody τ)) hz hs
      ((differentiableAt_gzChi R hz).smul_const _)
      (valueL (u : W) (R.strip i₁ q), derivativeL (u : W) (R.strip i₁ q))
    have c2 := gz_chain R (L := L) (δ := δ)
      (Ψ := fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) (contDiff_gzCosOut τ) hz hs
      ((differentiableAt_gzSigmaOut R hz).smul_const _)
      (valueL (u : W) (R.strip i₁ q), derivativeL (u : W) (R.strip i₁ q))
    rw [hΓ] at c1 c2
    rw [c1, c2]
    have hfield : (fun y ↦ (sframe (V := V) (fun s ↦ gzSinOut τ s * gzBody τ s) (Γ₁ y)).comp
        (gzBodyFieldInv R (A := A) y)) =ᶠ[𝓝 (R.strip i₁ q)]
        fun y ↦ (sframe (V := V) (gzCosOut τ) (Γ₁ y)).comp
          (gzSigmaOut R y • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      rw [gz_sframe_comp, gz_sframe_comp, gzChi_eq R hy, gzSigmaOut_eq R (openDisc_subset_surface' hy)]
      congr 1
      have := gz_cross_out R (Γ₁ y).1
      linear_combination this
    rw [gz_discBackwardJet_congr hfield]
    congr 1
    have key := gz_cross_ratio_out R (L := L) (L' := L') (δ := δ) hqC
    have hw := shiftWeight_mul δ τ q
    rw [← hq'q] at hw
    have hr : capStripRatio R i₁ (L := L) (δ := δ) q = shiftWeight δ τ q *
        outputCapStripRatio R (L := L') (δ := δ) q' *
          ((Sout).weight (R.strip i₁ q) / (Sin).weight (R.strip i₁ q)) := by
      have hwO := (gzSout_weight_pos R (L' := L') (δ := δ) hqC).ne'
      rw [hq'q, ← key]
      field_simp
    rw [hr, ← mul_assoc, ← mul_assoc, hw, one_mul]
  · have hge : L + 1 ≤ q.1 := not_lt.1 hlt
    have hσ := gzSigmaOut_eventually_zero R hz (by
      rw [gzCoord_strip R hqC]; linarith [h.hL, (gzShift_pos R).le])
    have h0 : (fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) =ᶠ[𝓝 (R.strip i₁ q)]
        fun _ ↦ 0 := by
      filter_upwards [hσ] with w hw
      rw [hw, zero_smul]
    have hq2 : 2 < q.1 := by linarith [h.hL]
    rw [sframe_gzBody_jet_eq_zero (V := V) (q := q) hq2, smul_zero, map_zero, smul_zero, f5,
      gz_discBackwardJet_eq_zero h0, map_zero, map_zero, smul_zero]

/-- **`cross₄`**: `a₁₄ ∘ b₃₁ = a₂₄ ∘ b₃₂` (the two routes glued disc → strips agree). -/
theorem gzCross₄ :
    (gzA₁₄ R h).comp (gzB₃₁ R h hF K₀in) = (gzA₂₄ R γi γo h K₀in K₀out).comp (gzB₃₂ R h hF) := by
  refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ ?_
  · apply Subtype.ext
    apply Lp.ext
    exact gzCross₄_in R h hF K₀in u
  · apply Subtype.ext
    apply Lp.ext
    exact gzCross₄_out R h hF K₀in K₀out u

end Cross₄

end JainFirst.Unconditional.Polygon.Caps.Degree
