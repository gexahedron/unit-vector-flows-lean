module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.DiscMaps
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.StripMaps
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripIdentities
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapCommutator
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripHalves

/-!
# The strip problem `X₄` of GZ and the identity `one₄` (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the strip
problem is the pair of constant strips of the two end models, `X₄ = StripW1p δ ci.planes 4 × StripW1p δ co.planes 4`
(the input strip in the coordinates of `R.strip i₁`, the output strip in those of `R.strip 0`).

* `gzA₁₄ x = (sin θ_in · x, T₋τ (sin θ_out · x))`, `gzB₄₁ (y, y') = sin θ_in · y + sin θ_out · T_τ y'`;
* `gzA₂₄ = inputCapReadX × outputCapReadX`, `gzB₄₂ = inputCapWriteX × outputCapWriteX` (cut `ρ = 1`, the
  generic cap maps of `linear-excision`, verbatim);
* the target versions;
* `one₄`: `a₁₄ b₄₁ + a₂₄ b₄₂ = 1` on sources and targets (`sin² + cos² = 1` on jets, the two output neck
  translations cancel by `shiftWeight_mul`, the crossed terms vanish since `sin θ_in · sin θ_out = 0`).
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
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripFibreFieldTransport
  stripFibreFieldTransport_ae stripConstantPrincipal)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R

section StripGen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


theorem sframe_sinIn_sq (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe gzSinIn) q (stripFibreJetField (sframe gzSinIn) q j) =
      stripFibreJetField (sframe (V := V) (fun s ↦ gzSinIn s ^ 2)) q j := by
  rw [sframe_jet_mul contDiff_gzSinIn contDiff_gzSinIn]
  congr 3
  funext s
  ring

theorem sframe_sinIn_sinOut (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe gzSinIn) q (stripFibreJetField (sframe (gzSinOut τ)) q j) = 0 := by
  rw [sframe_jet_mul contDiff_gzSinIn (contDiff_gzSinOut τ)]
  have h0 : (fun s ↦ gzSinIn s * gzSinOut τ s) = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ gzSinIn_mul_sinOut (gzShift_pos R).le s
  rw [h0, sframe_jet contDiff_const]
  simp

theorem sframe_sinOut_sinIn (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe (gzSinOut τ)) q (stripFibreJetField (sframe gzSinIn) q j) = 0 := by
  rw [sframe_jet_mul (contDiff_gzSinOut τ) contDiff_gzSinIn]
  have h0 : (fun s ↦ gzSinOut τ s * gzSinIn s) = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ by rw [mul_comm]; exact gzSinIn_mul_sinOut (gzShift_pos R).le s
  rw [h0, sframe_jet contDiff_const]
  simp

end StripGen

section Strip

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  (γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane)
  (γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane)
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

include h in
theorem GZHyp.hρ : (1 : ℝ) + 1 < L := by linarith [h.hL]

include h in
theorem GZHyp.hρ' : (1 : ℝ) + 1 < L' := by linarith [h.hL']

/-! ### The spaces -/

/-- **The broken cap problem `X₂`**: the input cap of `i₁` and the output cap. -/
abbrev gzX₂ (L L' δ : ℝ) := inputCapW R γi i₁ L δ × outputCapW R γo L' δ

/-- The cap targets `Y₂`. -/
abbrev gzY₂ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (L L' δ : ℝ) :=
  inputCapY (V := V) R i₁ L δ × outputCapY (V := V) R L' δ

/-- **The strip problem `X₄`**: the constant strips of the two end models. -/
abbrev gzX₄ (ci co : StripTransverseModel V) (δ : ℝ) := StripW1p δ ci.planes 4 × StripW1p δ co.planes 4

/-- The strip targets `Y₄`. -/
abbrev gzY₄ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := StripLp (E := V) 4 × StripLp (E := V) 4

/-! ### The maps -/

/-- **`R.a₁₄`**: the strip body to the two strips. -/
@[expose] def gzA₁₄ : StripW1p δ P 4 →L[ℝ] gzX₄ ci co δ :=
  (zInRead ci P h.hPi).prod (zOutRead R co P h.hPo h.hδ)

/-- **`R.b₄₁`**: the two strips to the strip body. -/
@[expose] def gzB₄₁ : gzX₄ ci co δ →L[ℝ] StripW1p δ P 4 :=
  (zInWrite ci P h.hPi).coprod (zOutWrite R co P h.hPo h.hδ)

/-- **`R.a₂₄`**: the two caps read into the two strips. -/
@[expose] def gzA₂₄ : gzX₂ R γi γo L L' δ →L[ℝ] gzX₄ ci co δ :=
  (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in).prodMap
    (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out)

/-- **`R.b₄₂`**: the two strips written into the two caps. -/
@[expose] def gzB₄₂ : gzX₄ ci co δ →L[ℝ] gzX₂ R γi γo L L' δ :=
  (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in).prodMap
    (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out)

/-- **`Q.a₁₄`**. -/
@[expose] def gzA₁₄Y : StripLp (E := V) 4 →L[ℝ] gzY₄ V :=
  (zInReadY (V := V)).prod (zOutReadY R h.hδ)

/-- **`Q.b₄₁`**. -/
@[expose] def gzB₄₁Y : gzY₄ V →L[ℝ] StripLp (E := V) 4 :=
  (zInReadY (V := V)).coprod (zOutWriteY R h.hδ)

/-- **`Q.a₂₄`**. -/
@[expose] def gzA₂₄Y : gzY₂ R V L L' δ →L[ℝ] gzY₄ V :=
  (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in).prodMap
    (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out)

/-- **`Q.b₄₂`**. -/
@[expose] def gzB₄₂Y : gzY₄ V →L[ℝ] gzY₂ R V L L' δ :=
  (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in).prodMap
    (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out)

/-! ### `one₄` on sources -/

theorem zInRead_zInWrite_ae (y : StripW1p δ ci.planes 4) :
    ((zInRead ci P h.hPi (zInWrite ci P h.hPi y)).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      stripFibreJetField (sframe (V := V) (fun s ↦ gzSinIn s ^ 2)) q (y.val q) := by
  filter_upwards [zInRead_ae ci P h.hPi (zInWrite ci P h.hPi y), zInWrite_ae ci P h.hPi y] with q e1 e2
  rw [e1, e2, sframe_sinIn_sq]

theorem zInRead_zOutWrite_ae (y : StripW1p δ co.planes 4) :
    ((zInRead ci P h.hPi (zOutWrite R co P h.hPo h.hδ y)).val : Point → V × V × V) =ᵐ[μ] 0 := by
  filter_upwards [zInRead_ae ci P h.hPi (zOutWrite R co P h.hPo h.hδ y),
    zOutWrite_ae R co P h.hPo h.hδ y] with q e1 e2
  rw [e1, e2, map_smul, sframe_sinIn_sinOut, smul_zero]
  rfl

theorem zOutRead_zOutWrite_ae (y : StripW1p δ co.planes 4) :
    ((zOutRead R co P h.hPo h.hδ (zOutWrite R co P h.hPo h.hδ y)).val : Point → V × V × V) =ᵐ[μ]
      fun q ↦ stripFibreJetField (windowFrame true (fun s ↦ excisionSin 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q (y.val q) := by
  filter_upwards [zOutRead_ae R co P h.hPo h.hδ (zOutWrite R co P h.hPo h.hδ y),
    ae_stripShift (-τ) (zOutWrite_ae R co P h.hPo h.hδ y)] with q e1 e2
  rw [e1, e2, stripShift_neg_stripShift, map_smul, sframe_gzSinOut_jet_shift, smul_smul,
    stripFibreJetField_windowFrame_sq true (contDiff_excisionSin 1)]
  have hw : shiftWeight δ (-τ) q * shiftWeight δ τ (stripShift (-τ) q) = 1 := by
    have := shiftWeight_mul δ (-τ) q
    rw [neg_neg] at this
    rw [mul_comm]
    exact this
  rw [hw, one_smul]

theorem zOutRead_zInWrite_ae (y : StripW1p δ ci.planes 4) :
    ((zOutRead R co P h.hPo h.hδ (zInWrite ci P h.hPi y)).val : Point → V × V × V) =ᵐ[μ] 0 := by
  filter_upwards [zOutRead_ae R co P h.hPo h.hδ (zInWrite ci P h.hPi y),
    ae_stripShift (-τ) (zInWrite_ae ci P h.hPi y)] with q e1 e2
  rw [e1, e2, ← sframe_gzSinOut_jet_shift τ, sframe_sinOut_sinIn, smul_zero]
  rfl

theorem gzCapIn_read_write_ae (y : StripW1p δ ci.planes 4) :
    ((inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y)).val : Point → V × V × V) =ᵐ[μ]
      fun q ↦ stripFibreJetField (windowFrame false (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q (y.val q) := by
  have h2 := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    (inputCapWriteX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y)
  filter_upwards [inputCapReadX_ae R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · rw [e2 hlt, chartCoordinate_strip' R i₁ hqC, map_smul, smul_smul,
      mul_inv_cancel₀ (capStripRatio_pos R i₁ hqC).ne', one_smul,
      stripCosFrame_eq_windowFrame, stripFibreJetField_windowFrame_sq false (contDiff_excisionCos _)]
  · have hge : (1 : ℝ) + 1 < q.1 := by linarith [h.hL]
    rw [stripFibreJetField_stripCosFrame_eq_zero hge, smul_zero,
      stripFibreJetField_cos_sq_eq_zero false (by simpa [signedStripTailLength] using hge)]

theorem gzCapOut_read_write_ae (y : StripW1p δ co.planes 4) :
    ((outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y)).val : Point → V × V × V) =ᵐ[μ]
      fun q ↦ stripFibreJetField (windowFrame true (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q (y.val q) := by
  have h2 := ae_strip_of_ae_outputCap R (h.hρ' R) zero_le_one K₀out
    (outputCapWriteX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out y)
  filter_upwards [outputCapReadX_ae R co γo (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : -(L' + 1) < q.1
  · rw [e2 hlt, chartCoordinate_strip' R 0 hqC, map_smul, jetSign_jetSign, map_smul, smul_smul,
      mul_inv_cancel₀ (outputCapStripRatio_pos R hqC).ne', one_smul,
      stripCosFrameRev_eq_windowFrame, stripFibreJetField_windowFrame_sq true (contDiff_excisionCos _)]
  · have hge : (1 : ℝ) + 1 < -q.1 := by linarith [h.hL']
    rw [stripFibreJetField_stripCosFrameRev_eq_zero hge, smul_zero,
      stripFibreJetField_cos_sq_eq_zero true (by simpa [signedStripTailLength] using hge)]

theorem gzSinIn_sq_eq (s : ℝ) : gzSinIn s ^ 2 = excisionSin 1 s ^ 2 := rfl

/-- **`one₄`, sources**: `a₁₄ ∘ b₄₁ + a₂₄ ∘ b₄₂ = 1` on `X₄`. -/
theorem gzOne₄ :
    (gzA₁₄ R h).comp (gzB₄₁ R h) + (gzA₂₄ R γi γo h K₀in K₀out).comp (gzB₄₂ R γi γo h K₀in K₀out) =
      ContinuousLinearMap.id ℝ (gzX₄ ci co δ) := by
  refine ContinuousLinearMap.ext fun y ↦ Prod.ext ?_ ?_
  · apply Subtype.ext
    apply Lp.ext
    change ((zInRead ci P h.hPi (zInWrite ci P h.hPi y.1 + zOutWrite R co P h.hPo h.hδ y.2)).val +
      (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1)).val : Lp _ 4 _) =ᵐ[μ] y.1.val
    rw [map_add]
    filter_upwards [Lp.coeFn_add ((zInRead ci P h.hPi (zInWrite ci P h.hPi y.1)).val +
        (zInRead ci P h.hPi (zOutWrite R co P h.hPo h.hδ y.2)).val)
        (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
          (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1)).val,
      Lp.coeFn_add (zInRead ci P h.hPi (zInWrite ci P h.hPi y.1)).val
        (zInRead ci P h.hPi (zOutWrite R co P h.hPo h.hδ y.2)).val,
      zInRead_zInWrite_ae R h y.1, zInRead_zOutWrite_ae R h y.2,
      gzCapIn_read_write_ae R γi h K₀in y.1] with q h0 h1 h2 h3 h4
    change ((zInRead ci P h.hPi (zInWrite ci P h.hPi y.1)).val +
        (zInRead ci P h.hPi (zOutWrite R co P h.hPo h.hδ y.2)).val +
      (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (inputCapWriteX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1)).val : Lp _ 4 _) q = _
    rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, Pi.zero_apply, add_zero]
    exact stripFibreJetField_sin_sq_add_cos_sq false 1 q (y.1.val q)
  · apply Subtype.ext
    apply Lp.ext
    change ((zOutRead R co P h.hPo h.hδ (zInWrite ci P h.hPi y.1 + zOutWrite R co P h.hPo h.hδ y.2)).val +
      (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
        (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2)).val : Lp _ 4 _) =ᵐ[μ] y.2.val
    rw [map_add]
    filter_upwards [Lp.coeFn_add ((zOutRead R co P h.hPo h.hδ (zInWrite ci P h.hPi y.1)).val +
        (zOutRead R co P h.hPo h.hδ (zOutWrite R co P h.hPo h.hδ y.2)).val)
        (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
          (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2)).val,
      Lp.coeFn_add (zOutRead R co P h.hPo h.hδ (zInWrite ci P h.hPi y.1)).val
        (zOutRead R co P h.hPo h.hδ (zOutWrite R co P h.hPo h.hδ y.2)).val,
      zOutRead_zInWrite_ae R h y.1, zOutRead_zOutWrite_ae R h y.2,
      gzCapOut_read_write_ae R γo h K₀out y.2] with q h0 h1 h2 h3 h4
    change ((zOutRead R co P h.hPo h.hδ (zInWrite ci P h.hPi y.1)).val +
        (zOutRead R co P h.hPo h.hδ (zOutWrite R co P h.hPo h.hδ y.2)).val +
      (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out
        (outputCapWriteX R co γo (h.hρ' R) zero_le_one h.hδ K₀out y.2)).val : Lp _ 4 _) q = _
    rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, Pi.zero_apply, zero_add]
    exact stripFibreJetField_sin_sq_add_cos_sq true 1 q (y.2.val q)

/-! ### `one₄` on targets -/

theorem gzCapIn_read_writeY_ae (y : StripLp (E := V) 4) :
    (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y) : Point → V) =ᵐ[μ]
      fun q ↦ excisionCos 1 q.1 ^ 2 • y q := by
  have h2 := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    (inputCapWriteY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in y)
  filter_upwards [inputCapReadY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in
      (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · rw [e2 hlt, chartCoordinate_strip' R i₁ hqC, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [(capStripRatio_pos R i₁ (L := L) (δ := δ) hqC).ne']
  · have hge : (1 : ℝ) + 1 ≤ q.1 := by linarith [h.hL]
    rw [excisionCos_of_ge hge]
    simp

theorem gzCapOut_read_writeY_ae (y : StripLp (E := V) 4) :
    (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y) : Point → V) =ᵐ[μ]
      fun q ↦ excisionCos 1 (-q.1) ^ 2 • y q := by
  have h2 := ae_strip_of_ae_outputCap R (h.hρ' R) zero_le_one K₀out
    (outputCapWriteY_ae R (h.hρ' R) zero_le_one h.hδ K₀out y)
  filter_upwards [outputCapReadY_ae R (h.hρ' R) zero_le_one h.hδ K₀out
      (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : -(L' + 1) < q.1
  · rw [e2 hlt, chartCoordinate_strip' R 0 hqC, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul,
      smul_smul]
    congr 1
    field_simp [(outputCapStripRatio_pos R (L := L') (δ := δ) hqC).ne']
  · have hge : (1 : ℝ) + 1 ≤ -q.1 := by linarith [h.hL']
    rw [excisionCos_of_ge hge]
    simp

/-- **`one₄`, targets**: `Q.a₁₄ ∘ Q.b₄₁ + Q.a₂₄ ∘ Q.b₄₂ = 1` on `Y₄`. -/
theorem gzOne₄Y :
    (gzA₁₄Y R h).comp (gzB₄₁Y R h) + (gzA₂₄Y R h K₀in K₀out).comp (gzB₄₂Y R h K₀in K₀out) =
      ContinuousLinearMap.id ℝ (gzY₄ V) := by
  refine ContinuousLinearMap.ext fun y ↦ Prod.ext ?_ ?_
  · apply Lp.ext
    change (zInReadY (V := V) (zInReadY (V := V) y.1 + zOutWriteY R h.hδ y.2) +
      inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in
        (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1) : StripLp (E := V) 4)
      =ᵐ[μ] y.1
    rw [map_add]
    filter_upwards [Lp.coeFn_add (zInReadY (V := V) (zInReadY (V := V) y.1) +
        zInReadY (V := V) (zOutWriteY R h.hδ y.2))
        (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in
          (inputCapWriteY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1)),
      Lp.coeFn_add (zInReadY (V := V) (zInReadY (V := V) y.1)) (zInReadY (V := V) (zOutWriteY R h.hδ y.2)),
      zInReadY_ae (zInReadY (V := V) y.1), zInReadY_ae (V := V) y.1,
      zInReadY_ae (zOutWriteY R h.hδ y.2), zOutWriteY_ae R h.hδ y.2,
      gzCapIn_read_writeY_ae R h K₀in y.1] with q h0 h1 h2 h3 h4 h5 h6
    rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, h5, h6]
    have t1 : gzSinIn q.1 • (gzSinOut τ q.1 • (shiftWeight δ τ q • y.2 (stripShift τ q))) = 0 := by
      rw [smul_smul, gzSinIn_mul_sinOut (gzShift_pos R).le, zero_smul]
    have t2 : gzSinIn q.1 • (gzSinIn q.1 • y.1 q) + excisionCos 1 q.1 ^ 2 • y.1 q = y.1 q := by
      rw [smul_smul, ← add_smul]
      have := excisionCos_sq_add_sin_sq (ρ := 1) q.1
      have e : gzSinIn q.1 * gzSinIn q.1 + excisionCos 1 q.1 ^ 2 = 1 := by
        simp only [gzSinIn]
        linear_combination this
      rw [e, one_smul]
    rw [t1, add_zero, t2]
  · apply Lp.ext
    change (zOutReadY R h.hδ (zInReadY (V := V) y.1 + zOutWriteY R h.hδ y.2) +
      outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out
        (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2) : StripLp (E := V) 4)
      =ᵐ[μ] y.2
    rw [map_add]
    filter_upwards [Lp.coeFn_add (zOutReadY R h.hδ (zInReadY (V := V) y.1) +
        zOutReadY R h.hδ (zOutWriteY R h.hδ y.2))
        (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out
          (outputCapWriteY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2)),
      Lp.coeFn_add (zOutReadY R h.hδ (zInReadY (V := V) y.1)) (zOutReadY R h.hδ (zOutWriteY R h.hδ y.2)),
      zOutReadY_ae R h.hδ (zInReadY (V := V) y.1), ae_stripShift (-τ) (zInReadY_ae (V := V) y.1),
      zOutReadY_ae R h.hδ (zOutWriteY R h.hδ y.2), ae_stripShift (-τ) (zOutWriteY_ae R h.hδ y.2),
      gzCapOut_read_writeY_ae R h K₀out y.2] with q h0 h1 h2 h3 h4 h5 h6
    rw [h0, Pi.add_apply, h1, Pi.add_apply, h2, h3, h4, h5, h6, stripShift_neg_stripShift]
    have hw : shiftWeight δ (-τ) q * shiftWeight δ τ (stripShift (-τ) q) = 1 := by
      have := shiftWeight_mul δ (-τ) q
      rw [neg_neg] at this
      rw [mul_comm]
      exact this
    have h0' : gzSinOut τ (stripShift (-τ) q).1 * gzSinIn (stripShift (-τ) q).1 = 0 := by
      rw [mul_comm]
      exact gzSinIn_mul_sinOut (gzShift_pos R).le _
    have hS : gzSinOut τ (stripShift (-τ) q).1 = excisionSin 1 (-q.1) := by
      simp only [gzSinOut, stripShift_apply]
      ring_nf
    have t1 : shiftWeight δ (-τ) q • (gzSinOut τ (stripShift (-τ) q).1 •
        (gzSinIn (stripShift (-τ) q).1 • y.1 (stripShift (-τ) q))) = 0 := by
      rw [smul_smul (gzSinOut τ _), h0', zero_smul, smul_zero]
    have t2 : shiftWeight δ (-τ) q • (gzSinOut τ (stripShift (-τ) q).1 •
        (gzSinOut τ (stripShift (-τ) q).1 • (shiftWeight δ τ (stripShift (-τ) q) • y.2 q))) =
        excisionSin 1 (-q.1) ^ 2 • y.2 q := by
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      rw [hS]
      linear_combination (excisionSin 1 (-q.1)) ^ 2 * hw
    rw [t1, zero_add, t2, ← add_smul]
    have : excisionSin 1 (-q.1) ^ 2 + excisionCos 1 (-q.1) ^ 2 = 1 := by
      have := excisionCos_sq_add_sin_sq (ρ := 1) (-q.1)
      linarith
    rw [this, one_smul]

end Strip

end JainFirst.Unconditional.Polygon.Caps.Degree
