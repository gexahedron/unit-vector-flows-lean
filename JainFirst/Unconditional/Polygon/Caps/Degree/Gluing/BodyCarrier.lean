module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.BodyFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Setup
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapCommutator

/-!
# The strip body written into the input cap carrier (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the part of the
strip body `Z` on which the body cutoff `gzBody τ` lives (`−2 − τ ≤ s ≤ 2` in the coordinates of `R.strip i₁`)
is moved to the glued disc. It is first written, by the body cutoff, into the input cap CARRIER
`PolygonW1p (inputCapSobolevData R i₁ L δ) (inputCapDomain d) F 4` (`F` any plane field of the cap domain
which is the body plane `P b s` at the chart point `R.strip i₁ (s, t_b)` wherever `gzBody τ s ≠ 0`), through the
input cap end shifted by `σ = L + 1`, exactly as `inputCapWriteX` / `inputCapReadX` do with the cap cutoff
`cos θ`: translation `translateW` by `σ`, the end insertion `writeEndW1pInv` / end read `readEndW1p` on
`capPerturbation K₀ (shiftedInputCapEnd R i₁ σ)` with the frame `capBodyFrame` (`p ↦ gzBody τ (p.1 + σ) • 1`),
and the weight change between `shiftedInputCapData` and the cap datum.

* `bodyWrite : StripW1p δ P 4 →L carrier`, `bodyRead : carrier →L StripW1p δ P 4` with the a.e. formulas
  `bodyWrite_ae` (`z ↦ capStripRatio(q)⁻¹ • jet(gzBody)(q) (x q)`, `q = Γ₁ z`) and `bodyRead_ae`
  (`q ↦ capStripRatio(q) • jet(gzBody)(q) (η (R.strip i₁ q))`);
* the targets `bodyWriteY`, `bodyReadY` with `bodyWriteY_ae`, `bodyReadY_ae`.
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
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### The shifted body frame -/

section Frame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The body cutoff as a function of the depth `x = −p.1` of the shifted cap end: `x ↦ gzBody τ (σ − x)`. -/
@[expose] def bodyCut (τ σ : ℝ) (x : ℝ) : ℝ := gzBody τ (σ - x)

/-- **The shifted body frame** `p ↦ gzBody τ (p.1 + σ) • 1`. -/
@[expose] def capBodyFrame (τ σ : ℝ) : Point → V →L[ℝ] V :=
  windowFrame true (bodyCut τ σ) (fun _ ↦ ContinuousLinearMap.id ℝ V)

theorem capBodyFrame_eq (τ σ : ℝ) (p : Point) :
    capBodyFrame (V := V) τ σ p = sframe (gzBody τ) (stripShift σ p) := by
  simp only [capBodyFrame, windowFrame, bodyCut, stripShift, signedStripTailLength, ↓reduceIte,
    Bool.false_eq_true, sub_neg_eq_add, add_comm σ]

theorem capBodyFrame_comp (τ σ : ℝ) :
    capBodyFrame (V := V) τ σ = sframe (gzBody τ) ∘ stripShift σ :=
  funext fun p ↦ capBodyFrame_eq τ σ p

/-- The jet of the shifted frame is the jet of the strip frame at the translated point. -/
theorem stripFibreJetField_capBodyFrame (τ σ : ℝ) (p : Point) (j : V × V × V) :
    stripFibreJetField (capBodyFrame τ σ) p j =
      stripFibreJetField (sframe (gzBody τ)) (stripShift σ p) j := by
  have hD : fderiv ℝ (capBodyFrame (V := V) τ σ) p =
      fderiv ℝ (sframe (V := V) (gzBody τ)) (stripShift σ p) := by
    rw [capBodyFrame_comp, stripShift_eq_add]
    exact fderiv_comp_add_right ((σ, 0) : ℝ × ℝ)
  rw [stripFibreJetField_apply, stripFibreJetField_apply, hD, capBodyFrame_eq]

/-- The strip body frame vanishes near points beyond `2`. -/
theorem sframe_gzBody_jet_eq_zero {τ : ℝ} {q : Point} (hq : 2 < q.1) (j : V × V × V) :
    stripFibreJetField (sframe (gzBody τ)) q j = 0 := by
  have h : gzBody τ =ᶠ[𝓝 q.1] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hq] with s hs
    exact gzBody_of_ge (le_of_lt hs)
  rw [sframe_jet_of_eventually_const h, zero_smul]

theorem hasCompactSupport_bodyCut (τ σ : ℝ) : HasCompactSupport (bodyCut τ σ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := σ - 2) (b := σ + 2 + τ)) fun x hx ↦ ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact gzBody_of_ge (by linarith)
  · exact gzBody_of_le (by linarith)

theorem tsupport_bodyCut_subset (τ σ : ℝ) : tsupport (bodyCut τ σ) ⊆ Ici (σ - 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
  by_contra h
  simp only [mem_Ici, not_le] at h
  exact hx (gzBody_of_ge (by linarith))

theorem contDiff_bodyCut (τ σ : ℝ) : ContDiff ℝ ∞ (bodyCut τ σ) :=
  (contDiff_gzBody τ).comp (contDiff_const.sub contDiff_id)

/-- **The tail-frame properties of the shifted body frame** (`3 < σ`). -/
theorem capBodyFrame_spec (τ : ℝ) {σ : ℝ} (hσ : 3 < σ) :
    ContDiffOn ℝ ∞ (capBodyFrame (V := V) τ σ) closedStrip ∧
      (∃ c ≥ (0 : ℝ), ∀ q ∈ openStrip,
        ‖capBodyFrame (V := V) τ σ q‖ + ‖fderiv ℝ (capBodyFrame (V := V) τ σ) q‖ ≤ c) ∧
      (∀ q, signedStripTailLength true q ≤ 1 → capBodyFrame (V := V) τ σ q = 0) := by
  have hsupp : tsupport (bodyCut τ σ) ⊆ Ioi 1 :=
    (tsupport_bodyCut_subset τ σ).trans fun x hx ↦ by
      simp only [mem_Ici] at hx
      simp only [mem_Ioi]
      linarith
  obtain ⟨K, hK⟩ := ((contDiff_bodyCut τ σ).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hasCompactSupport_bodyCut τ σ).fderiv (𝕜 := ℝ))
  have hIdB : ∀ q ∈ openStrip, 0 < signedStripTailLength true q →
      ‖(fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ +
        ‖fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ ≤ 1 := by
    intro q _ _
    have h0 : fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q = 0 := fderiv_const_apply _
    have h1 : ‖(0 : Point →L[ℝ] (V →L[ℝ] V))‖ = 0 := ContinuousLinearMap.opNorm_zero
    show ‖ContinuousLinearMap.id ℝ V‖ +
      ‖fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ ≤ 1
    rw [h0, h1, add_zero]
    exact ContinuousLinearMap.norm_id_le
  exact exists_bounded_tailFrame true (start := 0) zero_lt_one (contDiff_bodyCut τ σ) hsupp
    (fun x ↦ abs_gzBody_le _) hK (fun _ ↦ ContinuousLinearMap.id ℝ V) contDiffOn_const zero_le_one hIdB

theorem memLp_top_capBodyFrame (τ : ℝ) {σ : ℝ} (hσ : 3 < σ) :
    MemLp (capBodyFrame (V := V) τ σ) ∞ μ := by
  obtain ⟨h1, ⟨C, _, hC⟩, -⟩ := capBodyFrame_spec (V := V) τ hσ
  have hO : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  refine memLp_top_of_bound ((h1.continuousOn.mono fun _ h ↦ Ioo_subset_Icc_self h).aestronglyMeasurable
    hO) C ?_
  filter_upwards [ae_restrict_mem hO] with q hq
  exact (le_add_of_nonneg_right (by positivity)).trans (hC q hq)

end Frame

/-! ### The body maps -/

section Body

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F : Fin 1 → ℂ → Submodule ℝ V) (P : Bool → ℝ → Submodule ℝ V)
  (hPF : ∀ b s, gzBody (gzShift R) s ≠ 0 →
    F 0 (R.strip (firstInput hn) (s, if b then 1 else 0)) = P b s)
  {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (inputCapDomain d))

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "a'" => shiftedInputCapEnd R i₁ (L + 1)
local notation "Kc" => capPerturbation K₀ (shiftedInputCapEnd R i₁ (L + 1))
local notation "Sc" => inputCapSobolevData R i₁ L δ
local notation "S'" => shiftedInputCapData R i₁ L δ (L + 1)
local notation "Gc" => CapDisplacement.endInverse (shiftedInputCapDisplacement R i₁ (L + 1))
local notation "Γ" => R.chartCoordinate i₁

/-- The body planes in the coordinates of the shifted end. -/
@[expose] def shiftPlanes (σ : ℝ) : Bool → ℝ → Submodule ℝ V := fun b s ↦ P b (s + σ)

/-- The carrier of the strip body: the input cap completion with the plane field `F`. -/
abbrev bodyCarrier : Submodule ℝ (Lp (V × V × V) 4 (Sc).measure) :=
  PolygonW1p (Sc) (inputCapDomain d) F 4

theorem body_hρ (hL : 3 ≤ L) : (1 : ℝ) + 1 < L := by linarith

theorem body_shift_gt (hL : 3 ≤ L) : (3 : ℝ) < L + 1 := by linarith

include hPF in
theorem bodyFrame_maps (b : Bool) (s : ℝ) :
    MapsTo (capBodyFrame (V := V) τ (L + 1) (s, if b then 1 else 0))
      (shiftPlanes P (L + 1) b s) (F 0 ((a').toFun (s, if b then 1 else 0))) ∧
    MapsTo (capBodyFrame (V := V) τ (L + 1) (s, if b then 1 else 0))
      (F 0 ((a').toFun (s, if b then 1 else 0))) (shiftPlanes P (L + 1) b s) := by
  have hpC : ((s, if b then 1 else 0) : Point) ∈ closedStrip := by
    cases b <;> simp [closedStrip]
  rw [capBodyFrame_eq]
  by_cases h0 : gzBody τ (s + (L + 1)) = 0
  · refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩ <;>
    · simp only [sframe_apply, stripShift_apply, h0, zero_smul, SetLike.mem_coe]
      exact Submodule.zero_mem _
  · have hplane : F 0 ((a').toFun (s, if b then 1 else 0)) = shiftPlanes P (L + 1) b s := by
      rw [shiftedInputCapEnd_apply R i₁ (L + 1) hpC]
      exact hPF b _ h0
    rw [hplane]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;>
    · simp only [sframe_apply, stripShift_apply, SetLike.mem_coe]
      exact Submodule.smul_mem _ _ hv

theorem bodyFrame_zero (hL : 3 ≤ L) :
    ∀ q ∈ closedStrip, signedEndLength (0 : Fin (0 + 1)) q ≤ 1 →
      capBodyFrame (V := V) τ (L + 1) q = 0 := by
  intro q _ hq
  rw [signedEndLength_eq_signedStripTailLength] at hq
  exact (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.2 q (by simpa using hq)

include hPF hL in
/-- The read of the shifted cap end by the body frame (weight-changed datum `S'`). -/
@[expose] def bodyShiftRead :
    PolygonW1p (S') (inputCapDomain d) F 4 →L[ℝ] StripW1p δ (shiftPlanes P (L + 1)) 4 :=
  readEndW1p (Kc) 0 (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
    (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 4 F (shiftPlanes P (L + 1))
    (capBodyFrame τ (L + 1)) (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).1
    (Classical.choose (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1)
    (Classical.choose_spec (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1).2 one_pos
    (bodyFrame_zero R hL) (fun _ ↦ 0) (inputCapSide R i₁ K₀)
    (fun b s _ ↦ (bodyFrame_maps R F P hPF b s).2)

include hPF hL in
/-- The insertion into the shifted cap end by the body frame (weight-changed datum `S'`). -/
@[expose] def bodyShiftWrite :
    StripW1p δ (shiftPlanes P (L + 1)) 4 →L[ℝ] PolygonW1p (S') (inputCapDomain d) F 4 :=
  writeEndW1pInv (Kc) 0 (Gc) (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
    (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 4 F (shiftPlanes P (L + 1))
    (capBodyFrame τ (L + 1)) (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).1
    (Classical.choose (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1)
    (Classical.choose_spec (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1).2 one_pos
    (bodyFrame_zero R hL) (fun _ ↦ 0) (inputCapSide R i₁ K₀)
    (fun b s _ ↦ (bodyFrame_maps R F P hPF b s).1)

theorem shiftPlanes_shift (σ : ℝ) : ∀ b s, shiftPlanes P σ b s = P b (s + σ) := fun _ _ ↦ rfl

theorem shiftPlanes_unshift (σ : ℝ) : ∀ b s, P b s = shiftPlanes P σ b (s + -σ) := by
  intro b s
  simp [shiftPlanes]

include hPF hL hδ in
/-- **The strip body written into the input cap carrier** by the body cutoff. -/
@[expose] def bodyWrite : StripW1p δ P 4 →L[ℝ] bodyCarrier R F (L := L) (δ := δ) :=
  (weightChange F (memLp_inputCapRatioInv R i₁ (body_hρ hL) zero_le_one)
    (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))).comp
    ((bodyShiftWrite R F P hPF hL K₀).comp (translateW hδ (L + 1) (shiftPlanes_shift P (L + 1))))

include hPF hL hδ in
/-- **The input cap carrier read back into the strip body** by the body cutoff. -/
@[expose] def bodyRead : bodyCarrier R F (L := L) (δ := δ) →L[ℝ] StripW1p δ P 4 :=
  (translateW hδ (-(L + 1)) (shiftPlanes_unshift P (L + 1))).comp
    ((bodyShiftRead R F P hPF hL K₀).comp
      (weightChange F (memLp_inputCapRatio R i₁ (body_hρ hL) zero_le_one)
        (inputCapSobolevData_valid R i₁ (by linarith) δ)))

/-! ### Almost-everywhere formulas -/

include hPF hL in
theorem bodyShiftRead_ae (x : PolygonW1p (S') (inputCapDomain d) F 4) :
    ((bodyShiftRead R F P hPF hL K₀ x).val : Point → V × V × V) =ᵐ[μ]
      (endInterior (0 : Fin (0 + 1))).indicator (fun p ↦ stripFibreJetField (capBodyFrame τ (L + 1)) p
        (x.val ((shiftedInputCapEnd R i₁ (L + 1)).toFun p))) :=
  (readEndW1p_ae (Kc) 0 (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
    (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 4 F (shiftPlanes P (L + 1))
    (capBodyFrame τ (L + 1)) (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).1
    (Classical.choose (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1)
    (Classical.choose_spec (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1).2 one_pos
    (bodyFrame_zero R hL) (fun _ ↦ 0) (inputCapSide R i₁ K₀)
    (fun b s _ ↦ (bodyFrame_maps R F P hPF b s).2) x).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]; rfl))

include hPF hL in
theorem bodyShiftWrite_ae (w : StripW1p δ (shiftPlanes P (L + 1)) 4) :
    ((bodyShiftWrite R F P hPF hL K₀ w).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
      (endImage (shiftedInputCapEnd R i₁ (L + 1))).indicator (fun z ↦
        stripFibreJetField (capBodyFrame τ (L + 1)) ((Gc).toFun z) (w.val ((Gc).toFun z))) :=
  (writeEndW1pInv_ae (Kc) 0 (Gc) (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
    (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 4 F (shiftPlanes P (L + 1))
    (capBodyFrame τ (L + 1)) (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).1
    (Classical.choose (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1)
    (Classical.choose_spec (capBodyFrame_spec (V := V) τ (body_shift_gt hL)).2.1).2 one_pos
    (bodyFrame_zero R hL) (fun _ ↦ 0) (inputCapSide R i₁ K₀)
    (fun b s _ ↦ (bodyFrame_maps R F P hPF b s).1) w).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]; rfl))

include hPF hL hδ in
/-- **The body read, a.e. formula**: `q ↦ capStripRatio q • jet(gzBody)(q) (η (R.strip i₁ q))`. -/
theorem bodyRead_ae (η : bodyCarrier R F (L := L) (δ := δ)) :
    ((bodyRead R F P hPF hL hδ K₀ η).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      capStripRatio R i₁ (L := L) (δ := δ) q •
        stripFibreJetField (sframe (gzBody τ)) q (η.val (R.strip i₁ q)) := by
  have h₀ : ((weightChange F (memLp_inputCapRatio R i₁ (body_hρ hL) zero_le_one)
      (inputCapSobolevData_valid R i₁ (by linarith) δ) η).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
      fun z ↦ ((S').weight z / (Sc).weight z) • η.val z :=
    weightChange_ae F (memLp_inputCapRatio R i₁ (body_hρ hL) zero_le_one)
      (inputCapSobolevData_valid R i₁ (by linarith) δ) η
  have h₀' := ae_endInterior_of_ae (Kc) (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
    (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 0 h₀
  have h₁ := bodyShiftRead_ae R F P hPF hL K₀ (weightChange F (memLp_inputCapRatio R i₁ (body_hρ hL)
    zero_le_one) (inputCapSobolevData_valid R i₁ (by linarith) δ) η)
  have h₂ := translateW_ae hδ (-(L + 1)) (shiftPlanes_unshift P (L + 1))
    (bodyShiftRead R F P hPF hL K₀ (weightChange F (memLp_inputCapRatio R i₁ (body_hρ hL)
      zero_le_one) (inputCapSobolevData_valid R i₁ (by linarith) δ) η))
  filter_upwards [h₂, ae_stripShift (-(L + 1)) h₁, ae_stripShift (-(L + 1)) h₀',
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e2 e1 e0 hq
  change ((translateW hδ (-(L + 1)) (shiftPlanes_unshift P (L + 1))
    (bodyShiftRead R F P hPF hL K₀ (weightChange F (memLp_inputCapRatio R i₁ (body_hρ hL)
      zero_le_one) (inputCapSobolevData_valid R i₁ (by linarith) δ) η))).val :
    Point → V × V × V) q = _
  rw [e2, e1]
  by_cases hlt : q.1 < L + 1
  · have hI := mem_endInterior_stripShift hq hlt
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have e0' := e0 hI
    rw [capPerturbation_endChart] at e0'
    rw [indicator_of_mem hI, e0']
    change shiftWeight δ (-(L + 1)) q • stripFibreJetField (capBodyFrame τ (L + 1)) _
      (((S').weight ((a').toFun (stripShift (-(L + 1)) q)) /
        (Sc).weight ((a').toFun (stripShift (-(L + 1)) q))) •
        η.val ((a').toFun (stripShift (-(L + 1)) q))) = _
    rw [shiftedInputCapEnd_shift R i₁ (L + 1) hqC, map_smul, stripFibreJetField_capBodyFrame,
      stripShift_neg_stripShift, smul_smul, inputCapRead_ratio R i₁ hqC hlt]
  · have hge : L + 1 ≤ q.1 := le_of_not_gt hlt
    rw [indicator_of_notMem (notMem_endInterior_stripShift hge), smul_zero,
      sframe_gzBody_jet_eq_zero (by linarith), smul_zero]

include hPF hL hδ in
/-- **The body write, a.e. formula**: at the cap point `z` with `q = Γ₁ z`,
`capStripRatio(q)⁻¹ • jet(gzBody)(q) (x q)`. -/
theorem bodyWrite_ae (x : StripW1p δ P 4) :
    ((bodyWrite R F P hPF hL hδ K₀ x).val : ℂ → V × V × V) =ᵐ[(Sc).measure] fun z ↦
      (capStripRatio R i₁ (L := L) (δ := δ) (Γ z))⁻¹ •
        stripFibreJetField (sframe (gzBody τ)) (Γ z) (x.val (Γ z)) := by
  set w₂ := translateW hδ (L + 1) (shiftPlanes_shift P (L + 1)) x
  have h₂ : (w₂.val : Point → V × V × V) =ᵐ[μ] fun p ↦ shiftWeight δ (L + 1) p • x.val (stripShift (L + 1) p) :=
    translateW_ae hδ (L + 1) (shiftPlanes_shift P (L + 1)) x
  have h₂' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc)
    (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
    (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) h₂
  have h₁ := bodyShiftWrite_ae R F P hPF hL K₀ w₂
  have h₀ : ((weightChange F (memLp_inputCapRatioInv R i₁ (body_hρ hL) zero_le_one)
      (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
      (bodyShiftWrite R F P hPF hL K₀ w₂)).val : ℂ → V × V × V) =ᵐ[(Sc).measure] fun z ↦
        ((Sc).weight z / (S').weight z) • (bodyShiftWrite R F P hPF hL K₀ w₂).val z :=
    weightChange_ae F (memLp_inputCapRatioInv R i₁ (body_hρ hL) zero_le_one)
      (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith)) _
  filter_upwards [h₀, h₁, h₂', ae_mem_polygonOpenDisc (Sc)] with z e0 e1 e2 hz
  change ((weightChange F (memLp_inputCapRatioInv R i₁ (body_hρ hL) zero_le_one)
      (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
      (bodyShiftWrite R F P hPF hL K₀ w₂)).val : ℂ → V × V × V) z = _
  rw [e0, e1]
  by_cases hE : z ∈ endImage (shiftedInputCapEnd R i₁ (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedInputCapEnd R i₁ (L + 1)).toFun ((Gc).toFun z) = z at hback
    rw [indicator_of_mem hE, hx]
    have hpC : (Gc).toFun z ∈ closedStrip :=
      Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hΓ := shiftedInputCap_chartCoordinate R i₁ hI hback
    have hz' : z = R.strip i₁ (stripShift (L + 1) ((Gc).toFun z)) := by
      conv_lhs => rw [← hback]
      rw [shiftedInputCapEnd_apply R i₁ (L + 1) hpC]
      rfl
    rw [hΓ, map_smul, stripFibreJetField_capBodyFrame, smul_smul]
    congr 1
    have key := inputCapWrite_ratio R i₁ (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    exact key
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : L + 1 ≤ (Γ z).1 :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedInputCapEnd R i₁ hz h)
    rw [sframe_gzBody_jet_eq_zero (by linarith), smul_zero]

/-! ### Targets -/

include hL hδ in
/-- **The body read on targets**: `y ↦ (q ↦ capStripRatio q • gzBody τ q.1 • y (R.strip i₁ q))`. -/
@[expose] def bodyReadY : inputCapY (V := V) R i₁ L δ →L[ℝ] StripLp (E := V) 4 :=
  (Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (-(L + 1))).toLp _)).comp
    ((translateLp (E := V) (-(L + 1)) 4).toLinearIsometry.toContinuousLinearMap.comp
      ((Lp.operatorMultiplication 4 ((memLp_top_capBodyFrame (V := V) τ (body_shift_gt hL)).toLp _)).comp
        ((readEndLp (Kc) (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
          (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 0 4).comp
          (Lp.operatorMultiplication 4 ((memLp_inputCapRatioV R i₁ (body_hρ hL) zero_le_one).toLp _)))))

include hL hδ in
/-- **The body write on targets**: `y ↦ (z ↦ capStripRatio(q)⁻¹ • gzBody τ q.1 • y q)`, `q = Γ₁ z`. -/
@[expose] def bodyWriteY : StripLp (E := V) 4 →L[ℝ] inputCapY (V := V) R i₁ L δ :=
  (Lp.operatorMultiplication 4 ((memLp_inputCapRatioInvV R i₁ (body_hρ hL) zero_le_one).toLp _)).comp
    ((writeEndLp (Kc) (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
      (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 0 4 (Gc).toFun
      (shiftedInputCapInverse_continuousOn R i₁ K₀) (Gc).inv).comp
      ((Lp.operatorMultiplication 4 ((memLp_top_capBodyFrame (V := V) τ (body_shift_gt hL)).toLp _)).comp
        ((Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _)).comp
          (translateLp (E := V) (L + 1) 4).toLinearIsometry.toContinuousLinearMap)))

include hL hδ in
theorem bodyReadY_ae (y : inputCapY (V := V) R i₁ L δ) :
    (bodyReadY R hL hδ K₀ y : Point → V) =ᵐ[μ] fun q ↦
      capStripRatio R i₁ (L := L) (δ := δ) q • (gzBody τ q.1 • y (R.strip i₁ q)) := by
  have hS' := shiftedInputCapData_valid' R i₁ (δ := δ) (L := L) (by linarith)
  have hC' := shiftedInputCapData_cylindrical' R i₁ (L := L) (δ := δ) K₀
  set m1 := Lp.operatorMultiplication 4 ((memLp_inputCapRatioV R i₁ (body_hρ hL) zero_le_one).toLp _) y
  set r := readEndLp (Kc) hS' hC' 0 4 m1
  set f := Lp.operatorMultiplication 4 ((memLp_top_capBodyFrame (V := V) τ (body_shift_gt hL)).toLp
    (capBodyFrame (V := V) τ (L + 1))) r
  set t := translateLp (E := V) (-(L + 1)) 4 f
  have e1 : (m1 : ℂ → V) =ᵐ[(Sc).measure] fun z ↦ ((S').weight z / (Sc).weight z) • y z := by
    filter_upwards [opMul_ae (memLp_inputCapRatioV R i₁ (body_hρ hL) zero_le_one) y] with z hz
    rw [hz]
    rfl
  have e1' := ae_endInterior_of_ae (Kc) hS' hC' 0 e1
  have e2 := readEndLp_ae (Kc) hS' hC' 0 4 m1
  have e3 := opMul_ae (memLp_top_capBodyFrame (V := V) τ (body_shift_gt hL)) r
  have e4 := translateLp_ae (-(L + 1)) 4 f
  have e5 := opMul_ae (memLp_top_shiftWeight (E := V) hδ (-(L + 1))) t
  filter_upwards [e5, e4, ae_stripShift (-(L + 1)) e3, ae_stripShift (-(L + 1)) e2,
    ae_stripShift (-(L + 1)) e1', ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with q h5 h4 h3 h2 h1 hq
  change (Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (-(L + 1))).toLp _) t :
    Point → V) q = _
  rw [h5, h4, h3, h2]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  by_cases hlt : q.1 < L + 1
  · have hI := mem_endInterior_stripShift hq hlt
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have h1' := h1 hI
    rw [capPerturbation_endChart] at h1'
    rw [indicator_of_mem hI, capPerturbation_endChart, h1', shiftedInputCapEnd_shift R i₁ (L + 1) hqC,
      capBodyFrame_eq, stripShift_neg_stripShift]
    simp only [sframe_apply, smul_smul]
    rw [← inputCapRead_ratio R i₁ hqC hlt]
    congr 1
    ring
  · rw [indicator_of_notMem (notMem_endInterior_stripShift (le_of_not_gt hlt)), map_zero, smul_zero,
      gzBody_of_ge (by linarith), zero_smul, smul_zero]

include hL hδ in
theorem bodyWriteY_ae (y : StripLp (E := V) 4) :
    (bodyWriteY R hL hδ K₀ y : ℂ → V) =ᵐ[(Sc).measure] fun z ↦
      (capStripRatio R i₁ (L := L) (δ := δ) (Γ z))⁻¹ • (gzBody τ (Γ z).1 • y (Γ z)) := by
  have hS' := shiftedInputCapData_valid' R i₁ (δ := δ) (L := L) (by linarith)
  have hC' := shiftedInputCapData_cylindrical' R i₁ (L := L) (δ := δ) K₀
  set t := translateLp (E := V) (L + 1) 4 y
  set m := Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _) t
  set v := Lp.operatorMultiplication 4 ((memLp_top_capBodyFrame (V := V) τ (body_shift_gt hL)).toLp
    (capBodyFrame (V := V) τ (L + 1))) m
  set wv := writeEndLp (Kc) hS' hC' 0 4 (Gc).toFun (shiftedInputCapInverse_continuousOn R i₁ K₀) (Gc).inv v
  have hv : ∀ᵐ p ∂μ, (v : Point → V) p =
      capBodyFrame τ (L + 1) p (shiftWeight δ (L + 1) p • y (stripShift (L + 1) p)) := by
    filter_upwards [opMul_ae (memLp_top_capBodyFrame (V := V) τ (body_shift_gt hL)) m,
      opMul_ae (memLp_top_shiftWeight (E := V) hδ (L + 1)) t, translateLp_ae (L + 1) 4 y] with p e1 e2 e3
    rw [e1, e2, e3]
    rfl
  have hv' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc) hS' hC' hv
  filter_upwards [opMul_ae (memLp_inputCapRatioInvV R i₁ (body_hρ hL) zero_le_one) wv,
    writeEndLp_ae (Kc) hS' hC' 0 4 (Gc).toFun (shiftedInputCapInverse_continuousOn R i₁ K₀) (Gc).inv v,
    hv', ae_mem_polygonOpenDisc (Sc)] with z e0 e1 e2 hz
  change (Lp.operatorMultiplication 4 ((memLp_inputCapRatioInvV R i₁ (body_hρ hL) zero_le_one).toLp _)
    wv : ℂ → V) z = _
  rw [e0, e1]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  change z ∈ endImage (shiftedInputCapEnd R i₁ (L + 1)) → _ at e2
  change _ • (endImage (shiftedInputCapEnd R i₁ (L + 1))).indicator _ z = _
  by_cases hE : z ∈ endImage (shiftedInputCapEnd R i₁ (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedInputCapEnd R i₁ (L + 1)).toFun ((Gc).toFun z) = z at hback
    have hpC : (Gc).toFun z ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hz' : z = R.strip i₁ (stripShift (L + 1) ((Gc).toFun z)) := by
      conv_lhs => rw [← hback]
      rw [shiftedInputCapEnd_apply R i₁ (L + 1) hpC]
      rfl
    rw [indicator_of_mem hE, hx, shiftedInputCap_chartCoordinate R i₁ hI hback, capBodyFrame_eq]
    simp only [sframe_apply, smul_smul]
    have key := inputCapWrite_ratio R i₁ (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    rw [← key]
    congr 1
    ring
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : L + 1 ≤ (Γ z).1 :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedInputCapEnd R i₁ hz h)
    rw [gzBody_of_ge (by linarith), zero_smul, smul_zero]

end Body

end JainFirst.Unconditional.Polygon.Caps.Degree
