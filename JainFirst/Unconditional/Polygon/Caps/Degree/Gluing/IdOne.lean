module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Jets

/-!
# The partitions of unity `one₁`, `one₂` of GZ on sources (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9):

* `one₁`: `b₃₁ a₁₃ + b₄₁ a₁₄ = 1` on the strip body: the disc round trip of the body is the jet lift of
  `β²` (`χ = 1` on the support of `β`), the strip round trips are the jet lifts of `sin² θ_in`,
  `sin² θ_out` (the two output translations cancel), and `β² + sin² θ_in + sin² θ_out = 1`;
* `one₂`: `b₃₂ a₂₃ + b₄₂ a₂₄ = 1` on the caps: the disc round trip of a cap is the jet lift of `σ²`, the
  crossed cap terms vanish (`σ_in σ_out = 0`), the strip round trip is the jet lift of `cos² θ`, and
  `σ² + cos² θ = 1` in the chart form (frames of `gzSin_coord`, `gzSout` reflected frame).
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

/-! ### Generic: `backward ∘ forward` on one datum -/

section Generic

variable {V₁ V₂ E : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {n m : ℕ} {S S' : SobolevData} {d : Domain n} {d' : Domain m}
  {F₁ : Fin (n + 1) → ℂ → Submodule ℝ V₁} {F₂ : Fin (n + 1) → ℂ → Submodule ℝ V₂}
  {F₂' : Fin (m + 1) → ℂ → Submodule ℝ V₂}
  {Λ : Circle → Submodule ℝ E} {hp : (2 : ℝ≥0) < 4}

/-- **`backward ∘ forward` on one datum**: the jet lift of the composite field. -/
theorem gz_bwd_fwd_same_ae (hS : S.Valid d) {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₂}
    (hΦ : ∀ z ∈ Floer.openDisc, DifferentiableAt ℝ Φ z) (hΨ : ∀ z ∈ Floer.openDisc, DifferentiableAt ℝ Ψ z)
    {Ta : PolygonW1p S d F₁ 4 →L[ℝ] boundarySubmodule hp id Λ}
    {Tb : boundarySubmodule hp id Λ →L[ℝ] PolygonW1p S d F₂ 4}
    (hTa₁ : ∀ x : PolygonW1p S d F₁ 4,
      valueL ((Ta x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardValue S Φ z (x.val z))
    (hTa₂ : ∀ x : PolygonW1p S d F₁ 4,
      derivativeL ((Ta x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardDeriv S d Φ z (x.val z))
    (hTb : ∀ u : boundarySubmodule hp id Λ, ((Tb u).val : ℂ → V₂ × V₂ × V₂) =ᵐ[S.measure]
      fun z ↦ discBackwardJet S d Ψ z (valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z,
        derivativeL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z))
    (x : PolygonW1p S d F₁ 4) :
    ((Tb (Ta x)).val : ℂ → V₂ × V₂ × V₂) =ᵐ[S.measure] fun z ↦
      jetMul S d (fun w ↦ (Ψ w).comp (Φ w)) z (x.val z) := by
  filter_upwards [backward_forward_ae hTa₁ hTa₂ hTb x, ae_mem_polygonOpenDisc S] with z h1 hz
  rw [h1, discBackwardJet_forward hS hz (hΦ z hz) (hΨ z hz) 1 (one_smul _ _).symm
    (one_smul _ _).symm rfl]
  simp only [one_smul]

/-- **`backward ∘ forward` across two data whose composite field vanishes near every disc point.** -/
theorem gz_bwd_fwd_zero_ae {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₂}
    (hΦ : ∀ z ∈ Floer.openDisc, DifferentiableAt ℝ Φ z) (hΨ : ∀ z ∈ Floer.openDisc, DifferentiableAt ℝ Ψ z)
    (h0 : ∀ z ∈ Floer.openDisc, (fun w ↦ (Ψ w).comp (Φ w)) =ᶠ[𝓝 z] fun _ ↦ 0)
    {Ta : PolygonW1p S d F₁ 4 →L[ℝ] boundarySubmodule hp id Λ}
    {Tb : boundarySubmodule hp id Λ →L[ℝ] PolygonW1p S' d' F₂' 4}
    (hTa₁ : ∀ x : PolygonW1p S d F₁ 4,
      valueL ((Ta x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardValue S Φ z (x.val z))
    (hTa₂ : ∀ x : PolygonW1p S d F₁ 4,
      derivativeL ((Ta x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardDeriv S d Φ z (x.val z))
    (hTb : ∀ u : boundarySubmodule hp id Λ, ((Tb u).val : ℂ → V₂ × V₂ × V₂) =ᵐ[S'.measure]
      fun z ↦ discBackwardJet S' d' Ψ z (valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z,
        derivativeL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z))
    (x : PolygonW1p S d F₁ 4) :
    ((Tb (Ta x)).val : ℂ → V₂ × V₂ × V₂) =ᵐ[S'.measure] 0 := by
  filter_upwards [backward_forward_ae hTa₁ hTa₂ hTb x, ae_mem_polygonOpenDisc S'] with z h1 hz
  rw [h1, discBackwardJet_forward_eq_zero hz (hΦ z hz) (hΨ z hz) (h0 z hz)]
  rfl

end Generic

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

/-! ### Scalar facts -/

section Scalars

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem sframe_gzBody_jet_eq_zero_low {q : Point} (hq : q.1 < -2 - τ) (j : V × V × V) :
    stripFibreJetField (sframe (gzBody τ)) q j = 0 := by
  have h : gzBody τ =ᶠ[𝓝 q.1] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hq] with s hs
    exact gzBody_of_le (le_of_lt hs)
  rw [sframe_jet_of_eventually_const h, zero_smul]

/-- **The body round trip on the strip**: `β² + sin² θ_in + sin² θ_out = 1` on jets. -/
theorem sframe_gzBody_partition (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe (gzBody τ)) q (stripFibreJetField (sframe (gzBody τ)) q j) +
      (stripFibreJetField (sframe gzSinIn) q (stripFibreJetField (sframe gzSinIn) q j) +
        stripFibreJetField (sframe (gzSinOut τ)) q (stripFibreJetField (sframe (gzSinOut τ)) q j)) = j := by
  rw [sframe_jet_mul (contDiff_gzBody τ) (contDiff_gzBody τ),
    sframe_jet_mul contDiff_gzSinIn contDiff_gzSinIn,
    sframe_jet_mul (contDiff_gzSinOut τ) (contDiff_gzSinOut τ),
    sframe_jet_add (contDiff_gzSinIn.mul contDiff_gzSinIn)
      ((contDiff_gzSinOut τ).mul (contDiff_gzSinOut τ)),
    sframe_jet_add ((contDiff_gzBody τ).mul (contDiff_gzBody τ))
      ((contDiff_gzSinIn.mul contDiff_gzSinIn).add ((contDiff_gzSinOut τ).mul (contDiff_gzSinOut τ)))]
  have h1 : (fun s ↦ gzBody τ s * gzBody τ s + (gzSinIn s * gzSinIn s + gzSinOut τ s * gzSinOut τ s)) =
      fun _ ↦ (1 : ℝ) := by
    funext s
    have := gzBody_sq_add (gzShift_pos R).le s
    linear_combination this
  rw [h1, sframe_jet_one]

end Scalars

/-! ### `one₁` -/

section One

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

theorem differentiableAt_gzChi {z : ℂ} (hz : z ∈ Floer.openDisc) : DifferentiableAt ℝ (gzChi R) z :=
  ((contDiffOn_gzChi R).contDiffAt (surface_mem_nhds_of_mem_openDisc _ hz)).differentiableAt (by simp)

theorem differentiableAt_gzSigmaIn {z : ℂ} (hz : z ∈ Floer.openDisc) :
    DifferentiableAt ℝ (gzSigmaIn R) z :=
  (contDiffAt_capCutoffOf _ hz).differentiableAt (by simp)

theorem differentiableAt_gzSigmaOut {z : ℂ} (hz : z ∈ Floer.openDisc) :
    DifferentiableAt ℝ (gzSigmaOut R) z :=
  (contDiffAt_capCutoffOf _ hz).differentiableAt (by simp)

omit [FiniteDimensional ℝ V] in
theorem gz_field_comp (f g : ℂ → ℝ) (w : ℂ) :
    ((f w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp (g w • (A : V →L[ℝ] (Fin rk → ℂ)))) =
      (f w * g w) • ContinuousLinearMap.id ℝ V := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_smul, mul_comm]

omit [FiniteDimensional ℝ V] in
theorem jetMul_id {m : ℕ} {S : SobolevData} {dc : Domain m} (z : ℂ) (a : V × V × V) :
    jetMul S dc (fun _ ↦ ContinuousLinearMap.id ℝ V) z a = a := by
  rw [jetMul_apply, fderivWithin_const_apply]
  simp

omit [FiniteDimensional ℝ V] in
/-- **The disc round trip of the body is the identity on body jets** (`χ = 1` near the support of `β`). -/
theorem gz_body_jetMul {z : ℂ} (hz : z ∈ Floer.openDisc) (c : ℝ) (j : V × V × V) :
    jetMul (Sin) (inputCapDomain d)
        (fun w ↦ (gzBodyFieldInv R (A := A) w).comp (gzBodyField R (A := A) w)) z
        (c • stripFibreJetField (sframe (gzBody τ)) (Γ₁ z) j) =
      c • stripFibreJetField (sframe (gzBody τ)) (Γ₁ z) j := by
  have hzP := openDisc_subset_pairSurface (d := d) (hn := hn) hz
  by_cases h3 : R.endDepth 0 z < 3
  · have hone := gzChi_eventually_one R hz h3
    have hev : (fun w ↦ (gzBodyFieldInv R (A := A) w).comp (gzBodyField R (A := A) w)) =ᶠ[𝓝 z]
        fun _ ↦ ContinuousLinearMap.id ℝ V := by
      filter_upwards [hone] with w hw
      rw [gz_field_comp, hw, one_mul, one_smul]
    rw [jetMul_congr hev, jetMul_id]
  · have hs : (Γ₁ z).1 < -2 - τ := by
      have := endDepth_zero_eq R hzP
      linarith [not_lt.1 h3]
    rw [sframe_gzBody_jet_eq_zero_low R hs, smul_zero, map_zero]

/-- **`b₃₁ ∘ a₁₃` on the strip**: the jet lift of `β` applied twice. -/
theorem gzB₃₁_gzA₁₃_ae (x : StripW1p δ P 4) :
    ((gzB₃₁ R h hF K₀in (gzA₁₃ R h hF K₀in x)).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      stripFibreJetField (sframe (gzBody τ)) q (stripFibreJetField (sframe (gzBody τ)) q (x.val q)) := by
  set v := gzBodyWrite R h hF K₀in x
  have hBF := gz_bwd_fwd_same_ae (gzSin_valid R h)
    (Φ := gzBodyField R (A := A)) (Ψ := gzBodyFieldInv R (A := A))
    (fun z hz ↦ (differentiableAt_gzChi R hz).smul_const _)
    (fun z hz ↦ (differentiableAt_gzChi R hz).smul_const _)
    (gzBodyFwd_value R h hF) (gzBodyFwd_deriv R h hF) (gzBodyBwd_ae R h hF) v
  have hW := bodyWrite_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in x
  have hT := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    ((hBF.and hW).and (ae_mem_polygonOpenDisc (Sin)))
  filter_upwards [bodyRead_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in
      (gzBodyBwd R h hF (gzBodyFwd R h hF v)), hT,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change ((gzBodyRead R h hF K₀in (gzBodyBwd R h hF (gzBodyFwd R h hF v))).val :
    Point → V × V × V) q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · obtain ⟨⟨f1, f2⟩, hO⟩ := e2 hlt
    rw [f1, f2, gz_body_jetMul R hO, gzCoord_strip R hqC, map_smul, smul_smul,
      mul_inv_cancel₀ (capStripRatio_pos R i₁ hqC).ne', one_smul]
  · have hge : 2 < q.1 := by linarith [h.hL]
    rw [sframe_gzBody_jet_eq_zero (V := V) hge, smul_zero, sframe_gzBody_jet_eq_zero (V := V) hge]

/-- **`b₄₁ ∘ a₁₄` on the strip**: the jet lifts of `sin² θ_in` and `sin² θ_out`. -/
theorem gzB₄₁_gzA₁₄_ae (x : StripW1p δ P 4) :
    ((gzB₄₁ R h (gzA₁₄ R h x)).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      stripFibreJetField (sframe gzSinIn) q (stripFibreJetField (sframe gzSinIn) q (x.val q)) +
        stripFibreJetField (sframe (gzSinOut τ)) q
          (stripFibreJetField (sframe (gzSinOut τ)) q (x.val q)) := by
  change ((zInWrite ci P h.hPi (zInRead ci P h.hPi x) +
    zOutWrite R co P h.hPo h.hδ (zOutRead R co P h.hPo h.hδ x)).val : Point → V × V × V) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (zInWrite ci P h.hPi (zInRead ci P h.hPi x)).val
      (zOutWrite R co P h.hPo h.hδ (zOutRead R co P h.hPo h.hδ x)).val,
    zInWrite_ae ci P h.hPi (zInRead ci P h.hPi x), zInRead_ae ci P h.hPi (δ := δ) x,
    zOutWrite_ae R co P h.hPo h.hδ (zOutRead R co P h.hPo h.hδ x),
    ae_stripShift (gzShift R) (zOutRead_ae R co P h.hPo h.hδ x)] with q h0 h1 h2 h3 h4
  change ((zInWrite ci P h.hPi (zInRead ci P h.hPi x)).val +
    (zOutWrite R co P h.hPo h.hδ (zOutRead R co P h.hPo h.hδ x)).val : Lp _ 4 _) q = _
  have hw := shiftWeight_mul δ (gzShift R) q
  rw [mul_comm] at hw
  rw [h0, Pi.add_apply, h1, h2, h3, h4, stripShift_stripShift, map_smul, smul_smul, hw, one_smul,
    ← sframe_gzSinOut_jet_shift τ (stripShift τ q), stripShift_stripShift]

/-- **`one₁`**: `b₃₁ ∘ a₁₃ + b₄₁ ∘ a₁₄ = 1` on the strip body. -/
theorem gzOne₁ :
    (gzB₃₁ R h hF K₀in).comp (gzA₁₃ R h hF K₀in) + (gzB₄₁ R h).comp (gzA₁₄ R h) =
      ContinuousLinearMap.id ℝ (StripW1p δ P 4) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  apply Subtype.ext
  apply Lp.ext
  change ((gzB₃₁ R h hF K₀in (gzA₁₃ R h hF K₀in x)).val + (gzB₄₁ R h (gzA₁₄ R h x)).val :
    Lp _ 4 _) =ᵐ[μ] x.val
  filter_upwards [Lp.coeFn_add (gzB₃₁ R h hF K₀in (gzA₁₃ R h hF K₀in x)).val
      (gzB₄₁ R h (gzA₁₄ R h x)).val, gzB₃₁_gzA₁₃_ae R h hF K₀in x, gzB₄₁_gzA₁₄_ae R h x]
    with q h0 h1 h2
  rw [h0, Pi.add_apply, h1, h2]
  exact sframe_gzBody_partition R q (x.val q)

/-! ### `one₂` -/

theorem gzSigmaIn_mul_out {z : ℂ} (hz : z ∈ d.surface) : gzSigmaIn R z * gzSigmaOut R z = 0 := by
  rw [gzSigmaIn_eq R hz, gzSigmaOut_eq R hz]
  exact gzSinIn_mul_sinOut (gzShift_pos R).le _

omit [FiniteDimensional ℝ V] in
theorem gz_inOut_germ_zero {z : ℂ} (hz : z ∈ Floer.openDisc) :
    (fun w ↦ (gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
      (gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ)))) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [gz_field_comp, gzSigmaIn_mul_out R (openDisc_subset_surface' hw), zero_smul]

omit [FiniteDimensional ℝ V] in
theorem gz_outIn_germ_zero {z : ℂ} (hz : z ∈ Floer.openDisc) :
    (fun w ↦ (gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
      (gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ)))) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [gz_field_comp, mul_comm, gzSigmaIn_mul_out R (openDisc_subset_surface' hw), zero_smul]

/-- **`b₄₂ ∘ a₂₄` on the input cap**: the jet lift of `cos² θ(s)`. -/
theorem gzCapIn_write_read_ae (η : inputCapW R γi i₁ L δ) :
    ((inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η)).val : ℂ → V × V × V)
      =ᵐ[(Sin).measure] fun w ↦
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) (Γ₁ w) (η.val w) := by
  filter_upwards [inputCapWriteX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η),
    ae_inputCap_of_ae_strip R i₁ (h.hρ R) zero_le_one K₀in
      (inputCapReadX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η),
    ae_mem_polygonOpenDisc (Sin)] with w e1 e2 hw
  rw [e1]
  by_cases hlt : (Γ₁ w).1 < L + 1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc R i₁ hw, map_smul, smul_smul,
      inv_mul_cancel₀ (capStripRatio_pos R i₁ (Ioo_subset_Icc_self hO)).ne', one_smul,
      stripCosFrame_eq_windowFrame, stripFibreJetField_windowFrame_sq false (contDiff_excisionCos _)]
  · have hge : (1 : ℝ) + 1 < (Γ₁ w).1 := by linarith [h.hL]
    rw [stripFibreJetField_stripCosFrame_eq_zero hge, smul_zero,
      stripFibreJetField_cos_sq_eq_zero false (by simpa [signedStripTailLength] using hge)]

/-- **`b₄₂ ∘ a₂₄` on the output cap**: the reflected jet lift of `cos² θ(−s)`. -/
theorem gzCapOut_write_read_ae (η : outputCapW R γo L' δ) :
    ((outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η)).val : ℂ → V × V × V)
      =ᵐ[(Sout).measure] fun w ↦
      jetSign (stripFibreJetField (windowFrame true (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) (R.chartCoordinate 0 w) (jetSign (η.val w))) := by
  filter_upwards [outputCapWriteX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η),
    ae_outputCap_of_ae_strip R (h.hρ' R) zero_le_one K₀out
      (outputCapReadX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out η),
    ae_mem_polygonOpenDisc (Sout)] with w e1 e2 hw
  rw [e1]
  by_cases hlt : -(L' + 1) < (R.chartCoordinate 0 w).1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc R 0 hw, map_smul, map_smul, smul_smul,
      inv_mul_cancel₀ (outputCapStripRatio_pos R (Ioo_subset_Icc_self hO)).ne', one_smul,
      stripCosFrameRev_eq_windowFrame, stripFibreJetField_windowFrame_sq true (contDiff_excisionCos _)]
  · have hge : (1 : ℝ) + 1 < -(R.chartCoordinate 0 w).1 := by linarith [h.hL']
    rw [stripFibreJetField_stripCosFrameRev_eq_zero hge, map_zero, smul_zero,
      stripFibreJetField_cos_sq_eq_zero true (by simpa [signedStripTailLength] using hge), map_zero]

include h in
/-- The input cap cutoff `σ_in² + cos² θ(s) = 1` in the chart form. -/
theorem gzOne₂In_bridge {w : ℂ} (hw : w ∈ Floer.openDisc) (a : V × V × V) :
    jetLift (Sin) (inputCapDomain d) (fun y ↦ gzSigmaIn R y ^ 2) w a +
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) (Γ₁ w) a = a := by
  have hwS := openDisc_subset_surface' (d := d) hw
  have hns : (inputCapDomain d).surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  have hdep : ∀ y, R.endDepth i₁ y = signedStripTailLength false (Γ₁ y) :=
    fun y ↦ by rw [endDepth_firstInput_eq]; simp [signedStripTailLength]
  by_cases hL : (Γ₁ w).1 < L
  · have hgerm : (fun y ↦ gzSigmaIn R y ^ 2) =ᶠ[𝓝 w] fun y ↦
        (fun p : Point ↦ excisionSin 1 (signedStripTailLength false p) ^ 2) (Γ₁ y) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      rw [show gzSigmaIn R y = excisionSin 1 (R.endDepth i₁ y) from
        capCutoffOf_of_mem _ (openDisc_subset_surface' hy), hdep]
    have hfr := gzSin_coord R (L := L) (δ := δ) hw (by linarith)
    have hg : DifferentiableAt ℝ (fun p : Point ↦ excisionSin 1
        (signedStripTailLength false p) ^ 2) (Γ₁ w) :=
      ((((contDiff_excisionSin (ρ := 1)).pow 2).comp
        (contDiff_signedStripTailLength _)).differentiable (by simp) _)
    rw [jetLift_eq_stripFibreJetField hns (differentiableAt_gzCoord R hw) hg hfr.1 hfr.2 hgerm, add_comm]
    exact (add_apply _ _ _).symm.trans (congrArg (fun T : (V × V × V) →L[ℝ] (V × V × V) ↦ T a)
      (stripFibreJetField_cos_add_sin false 1 (Γ₁ w)))
  · have hd : (1 : ℝ) + 1 < R.endDepth i₁ w := by
      rw [hdep]
      simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte]
      linarith [h.hL, not_lt.1 hL]
    have hone : (fun y ↦ gzSigmaIn R y ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw, (R.endDepth_contDiffAt i₁ hwS).continuousAt.eventually
        (Ioi_mem_nhds hd)] with y hy hyd
      rw [show gzSigmaIn R y = 1 from capCutoffOf_eq_one (openDisc_subset_surface' hy) hyd.le, one_pow]
    rw [jetLift_eq_id hone, stripFibreJetField_windowFrame_eq_zero false _ (fun h' ↦ by
      have := tsupport_excisionCos_sq_subset 1 h'
      rw [← hdep] at this
      exact absurd (mem_Iic.1 this) (not_le.2 hd)), add_zero]
    rfl

omit [FiniteDimensional ℝ V] in
theorem gz_jetMul_sq {m : ℕ} {S : SobolevData} {dc : Domain m} (σ : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ Floer.openDisc) (hσ : DifferentiableAt ℝ σ z) :
    jetMul S dc (fun w ↦ (σ w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
      (σ w • (A : V →L[ℝ] (Fin rk → ℂ)))) z = jetLift S dc (fun y ↦ σ y ^ 2) z := by
  have hf : (fun w ↦ (σ w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)).comp
      (σ w • (A : V →L[ℝ] (Fin rk → ℂ)))) = fun w ↦ (σ w ^ 2) • ContinuousLinearMap.id ℝ V :=
    funext fun w ↦ by rw [gz_field_comp, sq]
  rw [hf, jetMul_smul_id (χ := fun y ↦ σ y ^ 2)
    (uniqueDiffWithinAt_of_mem_nhds (surface_mem_nhds_of_mem_openDisc dc hz))
    (hσ.pow 2).differentiableWithinAt]

omit [FiniteDimensional ℝ V] in
/-- On the output cap, at an open-disc point of depth `≤ L' + 1`, the inverse chart `Γ₀` reads the cap
frame as MINUS the strip frame. -/
theorem gz_outputCap_frame {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hp : -(R.chartCoordinate 0 w).1 ≤ L' + 1) :
    fderiv ℝ (R.chartCoordinate 0) w ((Sout).first w) = -(1, 0) ∧
      fderiv ℝ (R.chartCoordinate 0) w ((Sout).second w) = -(0, 1) := by
  have hwS := openDisc_subset_surface' (d := d) hw
  set p := R.chartCoordinate 0 w with hpdef
  have hpC : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip 0 hwS
  have hsw : R.strip 0 p = w := strip_chartCoordinate_of_openDisc R 0 hw
  have hp' : ((-p.1, 1 - p.2) : Point) ∈ closedStrip := ⟨by linarith [hpC.2], by linarith [hpC.1]⟩
  have hpp : ((-(-p.1, 1 - p.2).1, 1 - (-p.1, 1 - p.2).2) : Point) = p := by
    ext <;> simp
  have hfirst : (Sout).first w = -fderiv ℝ (R.strip 0) p (1, 0) := by
    have h := (outputCapSobolevData_on_strip R (L := L') (δ := δ) hp').1 hp
    rw [hpp, hsw] at h
    rw [h, strip_fderiv_apply R 0 hpC, hsw, Complex.equivRealProdCLM_symm_apply]
    simp
  have hsecond : (Sout).second w = -fderiv ℝ (R.strip 0) p (0, 1) := by
    rw [outputCapSobolevData_second, hfirst, strip_fderiv_apply R 0 hpC,
      strip_fderiv_apply R 0 hpC, Complex.equivRealProdCLM_symm_apply,
      Complex.equivRealProdCLM_symm_apply]
    simp
  exact ⟨by rw [hfirst, map_neg, gz_fderiv_chartCoordinate_strip R 0 hw],
    by rw [hsecond, map_neg, gz_fderiv_chartCoordinate_strip R 0 hw]⟩

include h in
/-- The output cap cutoff `σ_out² + cos² θ(−s) = 1` in the reflected chart form. -/
theorem gzOne₂Out_bridge {w : ℂ} (hw : w ∈ Floer.openDisc) (a : V × V × V) :
    jetLift (Sout) (outputCapDomain d hn) (fun y ↦ gzSigmaOut R y ^ 2) w a +
      jetSign (stripFibreJetField (windowFrame true (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) (R.chartCoordinate 0 w) (jetSign a)) = a := by
  have hwS := openDisc_subset_surface' (d := d) hw
  have hns : (outputCapDomain d hn).surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  have hdep : ∀ y, R.endDepth 0 y = signedStripTailLength true (R.chartCoordinate 0 y) :=
    fun y ↦ by unfold AffineEndRadii.endDepth; simp [signedStripTailLength]
  have hss : ∀ b : V × V × V, jetSign (jetSign b) = b := fun b ↦ jetSign_jetSign b
  by_cases hL : -(R.chartCoordinate 0 w).1 < L'
  · have hgerm : (fun y ↦ gzSigmaOut R y ^ 2) =ᶠ[𝓝 w] fun y ↦
        (fun p : Point ↦ excisionSin 1 (signedStripTailLength true p) ^ 2) (R.chartCoordinate 0 y) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      rw [show gzSigmaOut R y = excisionSin 1 (R.endDepth 0 y) from
        capCutoffOf_of_mem _ (openDisc_subset_surface' hy), hdep]
    have hfr := gz_outputCap_frame R (L' := L') (δ := δ) hw (by linarith)
    have hg : DifferentiableAt ℝ (fun p : Point ↦ excisionSin 1
        (signedStripTailLength true p) ^ 2) (R.chartCoordinate 0 w) :=
      ((((contDiff_excisionSin (ρ := 1)).pow 2).comp
        (contDiff_signedStripTailLength _)).differentiable (by simp) _)
    rw [jetLift_eq_stripFibreJetField_neg hns
      ((R.chartCoordinate_contDiffAt 0 hwS).differentiableAt (by simp)) hg hfr.1 hfr.2 hgerm,
      ← map_add, add_comm]
    have h' := congrArg (fun T : (V × V × V) →L[ℝ] (V × V × V) ↦ jetSign (T (jetSign a)))
      (stripFibreJetField_cos_add_sin true 1 (R.chartCoordinate 0 w))
    simp only [add_apply, ContinuousLinearMap.id_apply, hss] at h'
    exact h'
  · have hd : (1 : ℝ) + 1 < R.endDepth 0 w := by
      rw [hdep]
      simp only [signedStripTailLength, ↓reduceIte]
      linarith [h.hL', not_lt.1 hL]
    have hone : (fun y ↦ gzSigmaOut R y ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw, (R.endDepth_contDiffAt 0 hwS).continuousAt.eventually
        (Ioi_mem_nhds hd)] with y hy hyd
      rw [show gzSigmaOut R y = 1 from capCutoffOf_eq_one (openDisc_subset_surface' hy) hyd.le, one_pow]
    rw [jetLift_eq_id hone, stripFibreJetField_windowFrame_eq_zero true _ (fun h' ↦ by
      have := tsupport_excisionCos_sq_subset 1 h'
      rw [← hdep] at this
      exact absurd (mem_Iic.1 this) (not_le.2 hd)), map_zero, add_zero]
    rfl

/-- **`one₂`**: `b₃₂ ∘ a₂₃ + b₄₂ ∘ a₂₄ = 1` on the two caps. -/
theorem gzOne₂ :
    (gzB₃₂ R h hF).comp (gzA₂₃ R h hF) +
        (gzB₄₂ R γi γo h K₀in K₀out).comp (gzA₂₄ R γi γo h K₀in K₀out) =
      ContinuousLinearMap.id ℝ (gzX₂ R γi γo L L' δ) := by
  refine ContinuousLinearMap.ext fun η ↦ Prod.ext ?_ ?_
  · apply Subtype.ext
    apply Lp.ext
    change ((gzInBwd R h hF (gzInFwd R h hF η.1 + gzOutFwd R h hF η.2)).val +
      (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1)).val : Lp _ 4 _)
      =ᵐ[(Sin).measure] η.1.val
    rw [map_add]
    have hS1 := gz_bwd_fwd_same_ae (gzSin_valid R h)
      (Φ := fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ)))
      (Ψ := fun w ↦ gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
      (fun z hz ↦ (differentiableAt_gzSigmaIn R hz).smul_const _)
      (fun z hz ↦ (differentiableAt_gzSigmaIn R hz).smul_const _)
      (gzInFwd_value R h hF) (gzInFwd_deriv R h hF) (gzInBwd_ae R h hF) η.1
    have hZ := gz_bwd_fwd_zero_ae
      (Φ := fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ)))
      (Ψ := fun w ↦ gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
      (fun z hz ↦ (differentiableAt_gzSigmaOut R hz).smul_const _)
      (fun z hz ↦ (differentiableAt_gzSigmaIn R hz).smul_const _)
      (fun z hz ↦ gz_inOut_germ_zero R hz)
      (gzOutFwd_value R h hF) (gzOutFwd_deriv R h hF) (gzInBwd_ae R h hF) η.2
    filter_upwards [Lp.coeFn_add ((gzInBwd R h hF (gzInFwd R h hF η.1)).val +
        (gzInBwd R h hF (gzOutFwd R h hF η.2)).val)
        (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
          (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1)).val,
      Lp.coeFn_add (gzInBwd R h hF (gzInFwd R h hF η.1)).val
        (gzInBwd R h hF (gzOutFwd R h hF η.2)).val,
      hS1, hZ, gzCapIn_write_read_ae R h K₀in η.1, ae_mem_polygonOpenDisc (Sin)] with z h0 h1 h2 h3 h4 hz
    change ((gzInBwd R h hF (gzInFwd R h hF η.1)).val + (gzInBwd R h hF (gzOutFwd R h hF η.2)).val +
      (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in η.1)).val : Lp _ 4 _) z = _
    rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, Pi.zero_apply, add_zero,
      gz_jetMul_sq (σ := gzSigmaIn R) hz (differentiableAt_gzSigmaIn R hz)]
    exact gzOne₂In_bridge R h hz _
  · apply Subtype.ext
    apply Lp.ext
    change ((gzOutBwd R h hF (gzInFwd R h hF η.1 + gzOutFwd R h hF η.2)).val +
      (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
        (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)).val : Lp _ 4 _)
      =ᵐ[(Sout).measure] η.2.val
    rw [map_add]
    have hS1 := gz_bwd_fwd_same_ae (gzSout_valid R h)
      (Φ := fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ)))
      (Ψ := fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
      (fun z hz ↦ (differentiableAt_gzSigmaOut R hz).smul_const _)
      (fun z hz ↦ (differentiableAt_gzSigmaOut R hz).smul_const _)
      (gzOutFwd_value R h hF) (gzOutFwd_deriv R h hF) (gzOutBwd_ae R h hF) η.2
    have hZ := gz_bwd_fwd_zero_ae
      (Φ := fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ)))
      (Ψ := fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
      (fun z hz ↦ (differentiableAt_gzSigmaIn R hz).smul_const _)
      (fun z hz ↦ (differentiableAt_gzSigmaOut R hz).smul_const _)
      (fun z hz ↦ gz_outIn_germ_zero R hz)
      (gzInFwd_value R h hF) (gzInFwd_deriv R h hF) (gzOutBwd_ae R h hF) η.1
    filter_upwards [Lp.coeFn_add ((gzOutBwd R h hF (gzInFwd R h hF η.1)).val +
        (gzOutBwd R h hF (gzOutFwd R h hF η.2)).val)
        (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
          (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)).val,
      Lp.coeFn_add (gzOutBwd R h hF (gzInFwd R h hF η.1)).val
        (gzOutBwd R h hF (gzOutFwd R h hF η.2)).val,
      hS1, hZ, gzCapOut_write_read_ae R h K₀out η.2, ae_mem_polygonOpenDisc (Sout)]
      with z h0 h1 h2 h3 h4 hz
    change ((gzOutBwd R h hF (gzInFwd R h hF η.1)).val + (gzOutBwd R h hF (gzOutFwd R h hF η.2)).val +
      (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
        (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out η.2)).val : Lp _ 4 _) z = _
    rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, Pi.zero_apply, zero_add,
      gz_jetMul_sq (σ := gzSigmaOut R) hz (differentiableAt_gzSigmaOut R hz)]
    exact gzOne₂Out_bridge R h hz _

end One

end JainFirst.Unconditional.Polygon.Caps.Degree
