module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapData
public import JainFirst.Unconditional.Polygon.Caps.CapEndMaps

/-!
# Input cap ↔ full strip with the `cos θ` cutoff (node `linear-excision`, maps `a₂₄`, `b₄₂`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9) with the half plane `H`
of §11g: the cap of an input end `i` is read into the full strip of the end, in the polygon's end coordinates
`(s, t)`, by `cos θ(s)` (`θ = excisionAngle ρ`), over `{s ≤ ρ + 1}` (the cap's own end and a window of its core), and
written back by the transpose. The cap fibre coordinates are the model coordinates, so no frame enters; the cap
weight `e^{δ capProfile L s}` and the strip weight `e^{δ|s|}` differ on `0 < s < 1` by the bounded factor
`capStripRatio`.

Route (`research/agents/excision_strips/STATE.md` §4): the weight change `S_cap → S'` (`withWeight`), the end read
`readEndW1p` / insertion `writeEndW1pInv` on the cap end shifted by `σ = L + 1` (`shiftedInputCapEnd`), and the strip
translation by `σ` (`translateW`).

For `ρ + 1 < L`, `0 ≤ δ`:
* `inputCapReadX : inputCapW R γ i L δ →L StripW1p δ c.planes 4`, `inputCapWriteX` (transpose),
  `inputCapReadY : inputCapY R i L δ →L StripLp 4`, `inputCapWriteY`;
* their almost-everywhere formulas, with `z = R.strip i q` resp. `q = R.chartCoordinate i z`:
  `inputCapReadX_ae : (readX η) q = capStripRatio q • jet(cos θ · 1)(q) (η z)`,
  `inputCapWriteX_ae : (writeX w) z = capStripRatio⁻¹ • jet(cos θ · 1)(q) (w q)`,
  `inputCapReadY_ae : (readY y) q = cos θ(q.1) • y z`, `inputCapWriteY_ae : (writeY y) z = cos θ(q.1) • y q`.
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
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### The `cos θ` frames -/

section Frames

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cap cutoff as a function of the depth `−p.1` of the shifted cap end: `x ↦ cos θ(σ − x)`. -/
@[expose] def capCosCutoff (ρ σ : ℝ) (x : ℝ) : ℝ := excisionCos ρ (σ - x)

/-- **The `cos θ` frame of the shifted cap end**, `p ↦ cos θ(p.1 + σ) • 1`. -/
@[expose] def capCosFrame (ρ σ : ℝ) : Point → V →L[ℝ] V :=
  windowFrame true (capCosCutoff ρ σ) (fun _ ↦ ContinuousLinearMap.id ℝ V)

/-- **The `cos θ` frame of the strip**, `q ↦ cos θ(q.1) • 1`. -/
@[expose] def stripCosFrame (ρ : ℝ) : Point → V →L[ℝ] V :=
  fun q ↦ excisionCos ρ q.1 • ContinuousLinearMap.id ℝ V

theorem capCosFrame_eq (ρ σ : ℝ) (p : Point) :
    capCosFrame (V := V) ρ σ p = stripCosFrame ρ (stripShift σ p) := by
  simp only [capCosFrame, windowFrame, capCosCutoff, stripCosFrame, stripShift,
    signedStripTailLength, ↓reduceIte, sub_neg_eq_add, add_comm σ]

theorem capCosFrame_comp (ρ σ : ℝ) : capCosFrame (V := V) ρ σ = stripCosFrame ρ ∘ stripShift σ :=
  funext fun p ↦ capCosFrame_eq ρ σ p

theorem contDiff_stripCosFrame (ρ : ℝ) : ContDiff ℝ ∞ (stripCosFrame (V := V) ρ) :=
  ((contDiff_excisionCos ρ).comp contDiff_fst).smul contDiff_const

/-- The jet of the shifted cap frame is the jet of the strip frame at the translated point. -/
theorem stripFibreJetField_capCosFrame (ρ σ : ℝ) (p : Point) (j : V × V × V) :
    stripFibreJetField (capCosFrame ρ σ) p j = stripFibreJetField (stripCosFrame ρ) (stripShift σ p) j := by
  have hD : fderiv ℝ (capCosFrame (V := V) ρ σ) p = fderiv ℝ (stripCosFrame ρ) (stripShift σ p) := by
    rw [capCosFrame_comp, stripShift_eq_add]
    exact fderiv_comp_add_right ((σ, 0) : ℝ × ℝ)
  rw [stripFibreJetField_apply, stripFibreJetField_apply, hD, capCosFrame_eq]

/-- The strip frame vanishes near points beyond `ρ + 1`. -/
theorem stripCosFrame_eventually_zero {ρ : ℝ} {q : Point} (hq : ρ + 1 < q.1) :
    stripCosFrame (V := V) ρ =ᶠ[𝓝 q] fun _ ↦ 0 := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq)] with r hr
  simp only [stripCosFrame, excisionCos_of_ge (le_of_lt (show ρ + 1 < r.1 from hr)), zero_smul]

theorem stripFibreJetField_stripCosFrame_eq_zero {ρ : ℝ} {q : Point} (hq : ρ + 1 < q.1)
    (j : V × V × V) : stripFibreJetField (stripCosFrame ρ) q j = 0 := by
  have h0 := stripCosFrame_eventually_zero (V := V) hq
  rw [stripFibreJetField_apply, h0.self_of_nhds, h0.fderiv_eq]
  simp

/-- The tail-frame properties of the shifted cap frame (smooth, bounded, zero on `{−p.1 ≤ 1}`). -/
theorem capCosFrame_spec {ρ σ : ℝ} (hρσ : ρ + 2 < σ) :
    ContDiffOn ℝ ∞ (capCosFrame (V := V) ρ σ) closedStrip ∧
      (∃ c ≥ (0 : ℝ), ∀ q ∈ openStrip,
        ‖capCosFrame (V := V) ρ σ q‖ + ‖fderiv ℝ (capCosFrame (V := V) ρ σ) q‖ ≤ c) ∧
      (∀ q, signedStripTailLength true q ≤ 1 → capCosFrame (V := V) ρ σ q = 0) := by
  have hsupp : tsupport (capCosCutoff ρ σ) ⊆ Ioi 1 := by
    refine (closure_minimal (s := support (capCosCutoff ρ σ)) (t := Ici (σ - ρ - 1))
      (fun x hx ↦ ?_) isClosed_Ici).trans fun x hx ↦ ?_
    · by_contra h
      apply hx
      simp only [capCosCutoff]
      exact excisionCos_of_ge (by simp only [mem_Ici, not_le] at h; linarith)
    · simp only [mem_Ici] at hx
      simp only [mem_Ioi]
      linarith
  obtain ⟨K, hK0, hK⟩ := exists_bound_fderiv_excision ρ
  have hd : ∀ x, ‖fderiv ℝ (capCosCutoff ρ σ) x‖ ≤ K := by
    intro x
    have h1 : HasFDerivAt (fun x : ℝ ↦ σ - x) (-(ContinuousLinearMap.id ℝ ℝ)) x :=
      (hasFDerivAt_id x).const_sub σ
    have h2 := ((contDiff_excisionCos ρ).differentiable (by simp) (σ - x)).hasFDerivAt.comp x h1
    change ‖fderiv ℝ (excisionCos ρ ∘ fun x ↦ σ - x) x‖ ≤ K
    rw [h2.fderiv]
    calc _ ≤ ‖fderiv ℝ (excisionCos ρ) (σ - x)‖ * ‖-(ContinuousLinearMap.id ℝ ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * 1 := mul_le_mul (hK _).1 (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
          (norm_nonneg _) hK0
      _ = K := mul_one K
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
  exact exists_bounded_tailFrame true (start := 0) zero_lt_one
    ((contDiff_excisionCos ρ).comp (contDiff_const.sub contDiff_id)) hsupp
    (fun x ↦ abs_excisionCos_le_one (σ - x)) hd (fun _ ↦ ContinuousLinearMap.id ℝ V) contDiffOn_const
    zero_le_one hIdB

theorem memLp_top_capCosFrame {ρ σ : ℝ} (hρσ : ρ + 2 < σ) :
    MemLp (capCosFrame (V := V) ρ σ) ∞ μ := by
  obtain ⟨h1, ⟨C, _, hC⟩, -⟩ := capCosFrame_spec (V := V) hρσ
  have hO : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  refine memLp_top_of_bound ((h1.continuousOn.mono fun _ h ↦ Ioo_subset_Icc_self h).aestronglyMeasurable
    hO) C ?_
  filter_upwards [ae_restrict_mem hO] with q hq
  exact (le_add_of_nonneg_right (by positivity)).trans (hC q hq)

end Frames

/-! ### The input cap maps -/

section Input

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (c : StripTransverseModel V) (γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane)
  (i : Fin (n + 1)) {L δ ρ : ℝ} (hρ : ρ + 1 < L) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (inputCapDomain d))

local notation "a'" => shiftedInputCapEnd R i (L + 1)
local notation "Kc" => capPerturbation K₀ (shiftedInputCapEnd R i (L + 1))
local notation "Sc" => inputCapSobolevData R i L δ
local notation "S'" => shiftedInputCapData R i L δ (L + 1)
local notation "Fc" => inputCapPlanes R γ i L
local notation "Gc" => CapDisplacement.endInverse (shiftedInputCapDisplacement R i (L + 1))
local notation "Γ" => R.chartCoordinate i

/-- **The weight ratio of the cap transplant**: the strip weight over the cap weight at `R.strip i q`. -/
@[expose] def capStripRatio (q : Point) : ℝ :=
  Real.exp (δ * |q.1|) / (inputCapSobolevData R i L δ).weight (R.strip i q)

include hρ hρ0 in
theorem inputCap_L_nonneg : 0 ≤ L := by linarith

include hρ in
theorem inputCap_shift_gt : ρ + 2 < L + 1 := by linarith

theorem shiftedInputCapData_valid' (hL : 0 ≤ L) : (S').Valid (inputCapDomain d) :=
  shiftedInputCapData_valid R i hL δ (L + 1)

theorem shiftedInputCapData_cylindrical' : CylindricalOnEnds (Kc) (S') δ :=
  shiftedInputCapData_cylindrical R K₀ i le_rfl δ

include hρ hρ0 in
theorem memLp_inputCapRatio :
    MemLp (fun z ↦ ((S').weight z / (Sc).weight z) • ContinuousLinearMap.id ℝ (V × V × V)) ∞
      (Sc).measure :=
  memLp_top_weightRatio (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ)
    (shiftedInputCapWeight_contDiffOn R i δ (L + 1)).continuousOn
    fun z hz ↦ (inputCapWeight_ratio_le R i (inputCap_L_nonneg hρ hρ0) (by linarith) hz).1

include hρ hρ0 in
theorem memLp_inputCapRatioInv :
    MemLp (fun z ↦ ((Sc).weight z / (S').weight z) • ContinuousLinearMap.id ℝ (V × V × V)) ∞
      (S').measure :=
  memLp_top_weightRatio (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ).2.2.1.continuousOn
    fun z hz ↦ (inputCapWeight_ratio_le R i (inputCap_L_nonneg hρ hρ0) (by linarith) hz).2

theorem inputCapSide : ∀ (b : Bool) (s : ℝ), (s, if b then 1 else 0) ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) →
    ((Kc).endChart 0).toFun (s, if b then 1 else 0) ∈ (inputCapDomain d).side 0 := by
  intro b s hp
  exact mem_capSide_of_mem_surface ((a').mapsTo_surface hp) ((a').boundary _ hp (by cases b <;> simp))

include hρ in
theorem inputCapFrame_maps (b : Bool) (s : ℝ)
    (hp : (s, if b then 1 else 0) ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0))) :
    MapsTo (capCosFrame (V := V) ρ (L + 1) (s, if b then 1 else 0))
      ((Fc) 0 (((Kc).endChart 0).toFun (s, if b then 1 else 0))) (c.planes b s) ∧
    MapsTo (capCosFrame (V := V) ρ (L + 1) (s, if b then 1 else 0)) (c.planes b s)
      ((Fc) 0 (((Kc).endChart 0).toFun (s, if b then 1 else 0))) := by
  have hpC : ((s, if b then 1 else 0) : Point) ∈ closedStrip := hp.2
  rw [capCosFrame_eq]
  by_cases h0 : excisionCos ρ (s + (L + 1)) = 0
  · refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩ <;>
    · simp only [stripCosFrame, stripShift_apply, h0, zero_smul, SetLike.mem_coe,
        zero_apply]
      exact Submodule.zero_mem _
  · have hlt : s + (L + 1) < ρ + 1 := by
      by_contra h
      exact h0 (excisionCos_of_ge (le_of_not_gt h))
    have hplane : (Fc) 0 (((Kc).endChart 0).toFun (s, if b then 1 else 0)) = c.planes b s := by
      change (Fc) 0 ((a').toFun (s, if b then 1 else 0)) = _
      rw [shiftedInputCapEnd_apply R i (L + 1) hpC]
      exact (inputCapPlanes_strip_model R c γ i (L := L) (s := s + (L + 1)) (by linarith) b 0).trans
        rfl
    rw [hplane]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;>
    · simp only [stripCosFrame, SetLike.mem_coe, smul_apply,
        ContinuousLinearMap.id_apply]
      exact Submodule.smul_mem _ _ hv

theorem inputCapFrame_zero (hρσ : ρ + 2 < L + 1) :
    ∀ q ∈ closedStrip, signedEndLength (0 : Fin (0 + 1)) q ≤ 1 →
      capCosFrame (V := V) ρ (L + 1) q = 0 := by
  intro q _ hq
  rw [signedEndLength_eq_signedStripTailLength] at hq
  exact (capCosFrame_spec (V := V) hρσ).2.2 q (by simpa using hq)

include hρ hρ0 in
/-- The read of the shifted cap end by the `cos θ` frame (weight-changed datum `S'`). -/
@[expose] def inputCapShiftRead :
    PolygonW1p (S') (inputCapDomain d) (Fc) 4 →L[ℝ] StripW1p δ c.planes 4 :=
  readEndW1p (Kc) 0 (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 4 (Fc) c.planes (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (inputCapSide R i K₀)
    (fun b s hp ↦ (inputCapFrame_maps R c γ i hρ K₀ b s hp).1)

include hρ hρ0 in
/-- The insertion into the shifted cap end by the `cos θ` frame (weight-changed datum `S'`). -/
@[expose] def inputCapShiftWrite :
    StripW1p δ c.planes 4 →L[ℝ] PolygonW1p (S') (inputCapDomain d) (Fc) 4 :=
  writeEndW1pInv (Kc) 0 (Gc) (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 4 (Fc) c.planes (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (inputCapSide R i K₀)
    (fun b s hp ↦ (inputCapFrame_maps R c γ i hρ K₀ b s hp).2)

include hρ hρ0 in
/-- The weight change `S_cap → S'`. -/
@[expose] def inputCapToShift : inputCapW R γ i L δ →L[ℝ] PolygonW1p (S') (inputCapDomain d) (Fc) 4 :=
  weightChange (Fc) (memLp_inputCapRatio R i hρ hρ0)
    (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ)

include hρ hρ0 in
/-- The weight change `S' → S_cap`. -/
@[expose] def inputCapFromShift : PolygonW1p (S') (inputCapDomain d) (Fc) 4 →L[ℝ] inputCapW R γ i L δ :=
  weightChange (Fc) (memLp_inputCapRatioInv R i hρ hρ0)
    (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))

include hρ hρ0 hδ in
/-- **`a₂₄` on an input cap, sources**: the cap read into the full strip of its end by `cos θ`. -/
@[expose] def inputCapReadX : inputCapW R γ i L δ →L[ℝ] StripW1p δ c.planes 4 :=
  (translateW (P := c.planes) (P' := c.planes) hδ (-(L + 1)) (fun _ _ ↦ rfl)).comp
    ((inputCapShiftRead R c γ i hρ hρ0 K₀).comp (inputCapToShift R c γ i hρ hρ0))

include hρ hρ0 hδ in
/-- **`b₄₂` on an input cap, sources**: the strip written back into the cap by `cos θ`. -/
@[expose] def inputCapWriteX : StripW1p δ c.planes 4 →L[ℝ] inputCapW R γ i L δ :=
  (inputCapFromShift R c γ i hρ hρ0).comp ((inputCapShiftWrite R c γ i hρ hρ0 K₀).comp
    (translateW (P := c.planes) (P' := c.planes) hδ (L + 1) (fun _ _ ↦ rfl)))

/-! ### Geometry of the shifted end -/

theorem shiftedInputCapEnd_shift (σ : ℝ) {q : Point} (hq : q ∈ closedStrip) :
    (shiftedInputCapEnd R i σ).toFun (stripShift (-σ) q) = R.strip i q := by
  rw [shiftedInputCapEnd_apply R i σ (stripShift_mem_closedStrip (-σ) hq)]
  congr 1
  ext
  · simp [stripShift]
  · rfl

theorem mem_endInterior_stripShift {σ : ℝ} {q : Point} (hq : q ∈ openStrip) (h : q.1 < σ) :
    stripShift (-σ) q ∈ endInterior (0 : Fin (0 + 1)) := by
  rw [mem_endInterior_iff]
  simp only [↓reduceIte, stripShift_apply]
  exact ⟨by linarith, hq⟩

theorem notMem_endInterior_stripShift {σ : ℝ} {q : Point} (h : σ ≤ q.1) :
    stripShift (-σ) q ∉ endInterior (0 : Fin (0 + 1)) := by
  rw [mem_endInterior_iff]
  simp only [↓reduceIte, stripShift_apply, not_and]
  intro h'
  linarith

theorem strip_chartCoordinate_of_openDisc {z : ℂ} (hz : z ∈ openDisc) :
    R.strip i (R.chartCoordinate i z) = z := by
  have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hz
  exact (R.chart_apply i (R.chartCoordinate_mem_closedStrip i hzs)).symm.trans
    (R.chart_chartCoordinate i hzs)

theorem chartCoordinate_strip' {q : Point} (hq : q ∈ closedStrip) :
    R.chartCoordinate i (R.strip i q) = q := by
  rw [← R.chart_apply i hq]
  exact R.chartCoordinate_chart i hq

/-- Points of the open disc with depth `< σ` lie in the image of the shifted end. -/
theorem mem_endImage_shiftedInputCapEnd {σ : ℝ} {z : ℂ} (hz : z ∈ openDisc)
    (h : (R.chartCoordinate i z).1 < σ) : z ∈ endImage (shiftedInputCapEnd R i σ) := by
  have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hz
  set p := stripShift (-σ) (R.chartCoordinate i z)
  have hqC : R.chartCoordinate i z ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hzs
  have hpz : (shiftedInputCapEnd R i σ).toFun p = z :=
    (shiftedInputCapEnd_shift R i σ hqC).trans (strip_chartCoordinate_of_openDisc R i hz)
  have hpH : p ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    refine ⟨?_, hqC⟩
    simp only [decide_true, ↓reduceIte, p, stripShift_apply]
    linarith
  have hpO : p.2 ∈ Ioo (0 : ℝ) 1 := by
    have ht : p.2 ∈ Icc (0 : ℝ) 1 := hqC
    refine ⟨lt_of_le_of_ne ht.1 fun h0 ↦ ?_, lt_of_le_of_ne ht.2 fun h1 ↦ ?_⟩
    · have hb := (shiftedInputCapEnd R i σ).boundary p hpH (Or.inl h0.symm)
      rw [hpz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
    · have hb := (shiftedInputCapEnd R i σ).boundary p hpH (Or.inr h1)
      rw [hpz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
  rw [endImage_eq_image]
  refine ⟨p, ?_, hpz⟩
  rw [mem_endInterior_iff]
  simp only [↓reduceIte]
  exact ⟨by simp only [p, stripShift_apply]; linarith, hpO⟩

/-- The ratio identity of the read: `shiftWeight · S'/S_cap = capStripRatio`. -/
theorem inputCapRead_ratio {q : Point} (hq : q ∈ closedStrip) (h : q.1 < L + 1) :
    shiftWeight δ (-(L + 1)) q * ((S').weight (R.strip i q) / (Sc).weight (R.strip i q)) =
      capStripRatio R i (L := L) (δ := δ) q := by
  change shiftWeight δ (-(L + 1)) q * (shiftedInputCapWeight R i δ (L + 1) (R.strip i q) /
    (Sc).weight (R.strip i q)) = _
  rw [shiftedInputCapWeight_strip R i δ (L + 1) hq, capProfile_of_nonpos le_rfl (by linarith),
    capStripRatio, shiftWeight, mul_div_assoc', ← Real.exp_add]
  congr 2
  rw [show q.1 + -(L + 1) = q.1 - (L + 1) by ring]
  ring

/-- The ratio identity of the write: `S_cap/S' · shiftWeight = capStripRatio⁻¹`. -/
theorem inputCapWrite_ratio {p : Point} (hp : p ∈ closedStrip) (h : p.1 < 0) :
    (Sc).weight (R.strip i (stripShift (L + 1) p)) / (S').weight (R.strip i (stripShift (L + 1) p)) *
        shiftWeight δ (L + 1) p = (capStripRatio R i (L := L) (δ := δ) (stripShift (L + 1) p))⁻¹ := by
  change (Sc).weight _ / shiftedInputCapWeight R i δ (L + 1) _ * _ = _
  rw [shiftedInputCapWeight_strip R i δ (L + 1) (stripShift_mem_closedStrip _ hp)]
  have hs : (stripShift (L + 1) p).1 - (L + 1) = p.1 := by simp [stripShift]
  rw [hs, capProfile_of_nonpos le_rfl h.le, capStripRatio, shiftWeight, inv_div, mul_sub,
    Real.exp_sub]
  have h1 := Real.exp_pos (δ * |p.1|)
  have h2 := Real.exp_pos (δ * |(stripShift (L + 1) p).1|)
  have h3 : |p.1 + (L + 1)| = |(stripShift (L + 1) p).1| := rfl
  rw [h3]
  field_simp

/-! ### Almost-everywhere formulas -/

include hρ hρ0 in
theorem inputCapShiftRead_ae (x : PolygonW1p (S') (inputCapDomain d) (Fc) 4) :
    ((inputCapShiftRead R c γ i hρ hρ0 K₀ x).val : Point → V × V × V) =ᵐ[μ]
      (endInterior (0 : Fin (0 + 1))).indicator (fun p ↦ stripFibreJetField (capCosFrame ρ (L + 1)) p
        (x.val ((shiftedInputCapEnd R i (L + 1)).toFun p))) :=
  (readEndW1p_ae (Kc) 0 (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 4 (Fc) c.planes (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (inputCapSide R i K₀)
    (fun b s hp ↦ (inputCapFrame_maps R c γ i hρ K₀ b s hp).1) x).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]; rfl))

include hρ hρ0 in
theorem inputCapShiftWrite_ae (w : StripW1p δ c.planes 4) :
    ((inputCapShiftWrite R c γ i hρ hρ0 K₀ w).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
      (endImage (shiftedInputCapEnd R i (L + 1))).indicator (fun z ↦
        stripFibreJetField (capCosFrame ρ (L + 1)) ((Gc).toFun z) (w.val ((Gc).toFun z))) :=
  (writeEndW1pInv_ae (Kc) 0 (Gc) (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 4 (Fc) c.planes (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (inputCapSide R i K₀)
    (fun b s hp ↦ (inputCapFrame_maps R c γ i hρ K₀ b s hp).2) w).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]; rfl))

include hρ hρ0 hδ in
/-- **`a₂₄` on an input cap, a.e. formula**: at the strip point `q`, the cap jet at `R.strip i q` lifted by the
`cos θ(q.1)` jet field and multiplied by the weight ratio `capStripRatio q = e^{δ|q.1|} / S_cap.weight`. -/
theorem inputCapReadX_ae (η : inputCapW R γ i L δ) :
    ((inputCapReadX R c γ i hρ hρ0 hδ K₀ η).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      capStripRatio R i (L := L) (δ := δ) q •
        stripFibreJetField (stripCosFrame ρ) q (η.val (R.strip i q)) := by
  have h₀ : ((inputCapToShift R c γ i hρ hρ0 η).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
      fun z ↦ ((S').weight z / (Sc).weight z) • η.val z :=
    weightChange_ae (Fc) (memLp_inputCapRatio R i hρ hρ0)
      (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ) η
  have h₀' := ae_endInterior_of_ae (Kc) (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 0 h₀
  have h₁ := inputCapShiftRead_ae R c γ i hρ hρ0 K₀ (inputCapToShift R c γ i hρ hρ0 η)
  have h₂ := translateW_ae (P := c.planes) (P' := c.planes) hδ (-(L + 1)) (fun _ _ ↦ rfl)
    (inputCapShiftRead R c γ i hρ hρ0 K₀ (inputCapToShift R c γ i hρ hρ0 η))
  filter_upwards [h₂, ae_stripShift (-(L + 1)) h₁, ae_stripShift (-(L + 1)) h₀',
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e2 e1 e0 hq
  change ((translateW (P := c.planes) (P' := c.planes) hδ (-(L + 1)) (fun _ _ ↦ rfl)
    (inputCapShiftRead R c γ i hρ hρ0 K₀ (inputCapToShift R c γ i hρ hρ0 η))).val :
    Point → V × V × V) q = _
  rw [e2, e1]
  by_cases hlt : q.1 < L + 1
  · have hI := mem_endInterior_stripShift hq hlt
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have e0' := e0 hI
    rw [capPerturbation_endChart] at e0'
    rw [indicator_of_mem hI, e0']
    change shiftWeight δ (-(L + 1)) q • stripFibreJetField (capCosFrame ρ (L + 1)) _
      (((S').weight ((a').toFun (stripShift (-(L + 1)) q)) /
        (Sc).weight ((a').toFun (stripShift (-(L + 1)) q))) •
        η.val ((a').toFun (stripShift (-(L + 1)) q))) = _
    rw [shiftedInputCapEnd_shift R i (L + 1) hqC, map_smul, stripFibreJetField_capCosFrame,
      stripShift_neg_stripShift, smul_smul, inputCapRead_ratio R i hqC hlt]
  · have hge : L + 1 ≤ q.1 := le_of_not_gt hlt
    rw [indicator_of_notMem (notMem_endInterior_stripShift hge), smul_zero,
      stripFibreJetField_stripCosFrame_eq_zero (by linarith), smul_zero]

theorem shiftedInputCap_chartCoordinate {σ : ℝ} {z : ℂ} {p : Point}
    (hp : p ∈ endInterior (0 : Fin (0 + 1))) (hback : (shiftedInputCapEnd R i σ).toFun p = z) :
    R.chartCoordinate i z = stripShift σ p := by
  have hpC : p ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hp)
  rw [← hback, shiftedInputCapEnd_apply R i σ hpC]
  exact chartCoordinate_strip' R i (stripShift_mem_closedStrip σ hpC)

include hρ hρ0 hδ in
/-- **`b₄₂` on an input cap, a.e. formula**: at the cap point `z` with strip coordinate
`q = R.chartCoordinate i z`, the strip jet at `q` lifted by the `cos θ(q.1)` jet field and multiplied by the
inverse weight ratio `capStripRatio q⁻¹`. -/
theorem inputCapWriteX_ae (w : StripW1p δ c.planes 4) :
    ((inputCapWriteX R c γ i hρ hρ0 hδ K₀ w).val : ℂ → V × V × V) =ᵐ[(Sc).measure] fun z ↦
      (capStripRatio R i (L := L) (δ := δ) (R.chartCoordinate i z))⁻¹ •
        stripFibreJetField (stripCosFrame ρ) (R.chartCoordinate i z)
          (w.val (R.chartCoordinate i z)) := by
  set w₂ := translateW (P := c.planes) (P' := c.planes) hδ (L + 1) (fun _ _ ↦ rfl) w
  have h₂ : (w₂.val : Point → V × V × V) =ᵐ[μ] fun p ↦ shiftWeight δ (L + 1) p • w.val (stripShift (L + 1) p) :=
    translateW_ae (P := c.planes) (P' := c.planes) hδ (L + 1) (fun _ _ ↦ rfl) w
  have h₂' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc)
    (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0)) (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) h₂
  have h₁ := inputCapShiftWrite_ae R c γ i hρ hρ0 K₀ w₂
  have h₀ : ((inputCapFromShift R c γ i hρ hρ0 (inputCapShiftWrite R c γ i hρ hρ0 K₀ w₂)).val :
      ℂ → V × V × V) =ᵐ[(Sc).measure] fun z ↦ ((Sc).weight z / (S').weight z) •
        (inputCapShiftWrite R c γ i hρ hρ0 K₀ w₂).val z :=
    weightChange_ae (Fc) (memLp_inputCapRatioInv R i hρ hρ0)
      (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0)) _
  filter_upwards [h₀, h₁, h₂', ae_mem_polygonOpenDisc (Sc)] with z e0 e1 e2 hz
  change ((inputCapFromShift R c γ i hρ hρ0 (inputCapShiftWrite R c γ i hρ hρ0 K₀ w₂)).val :
    ℂ → V × V × V) z = _
  rw [e0, e1]
  by_cases hE : z ∈ endImage (shiftedInputCapEnd R i (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedInputCapEnd R i (L + 1)).toFun ((Gc).toFun z) = z at hback
    rw [indicator_of_mem hE, hx]
    have hpC : (Gc).toFun z ∈ closedStrip :=
      Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hΓ := shiftedInputCap_chartCoordinate R i hI hback
    have hz' : z = R.strip i (stripShift (L + 1) ((Gc).toFun z)) := by
      conv_lhs => rw [← hback]
      rw [shiftedInputCapEnd_apply R i (L + 1) hpC]
      rfl
    rw [hΓ, map_smul, stripFibreJetField_capCosFrame, smul_smul]
    congr 1
    have key := inputCapWrite_ratio R i (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    exact key
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : L + 1 ≤ (R.chartCoordinate i z).1 :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedInputCapEnd R i hz h)
    rw [stripFibreJetField_stripCosFrame_eq_zero (by linarith), smul_zero]

/-! ### Targets -/

theorem shiftedInputCapInverse_continuousOn :
    ContinuousOn (Gc).toFun (endImage ((Kc).endChart 0)) := fun _ hz ↦
  ((Gc).smooth _ (DiscBoundaryExpansion.openDisc_subset_surface (inputCapDomain d)
    (endImage_subset_openDisc ((Kc).endChart 0) hz))).continuousAt.continuousWithinAt

include hρ hρ0 in
theorem memLp_inputCapRatioV :
    MemLp (fun z ↦ ((S').weight z / (Sc).weight z) • ContinuousLinearMap.id ℝ V) ∞ (Sc).measure :=
  memLp_top_weightRatio (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ)
    (shiftedInputCapWeight_contDiffOn R i δ (L + 1)).continuousOn
    fun z hz ↦ (inputCapWeight_ratio_le R i (inputCap_L_nonneg hρ hρ0) (by linarith) hz).1

include hρ hρ0 in
theorem memLp_inputCapRatioInvV :
    MemLp (fun z ↦ ((Sc).weight z / (S').weight z) • ContinuousLinearMap.id ℝ V) ∞ (S').measure :=
  memLp_top_weightRatio (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (inputCapSobolevData_valid R i (inputCap_L_nonneg hρ hρ0) δ).2.2.1.continuousOn
    fun z hz ↦ (inputCapWeight_ratio_le R i (inputCap_L_nonneg hρ hρ0) (by linarith) hz).2

include hρ hρ0 hδ in
/-- **`a₂₄` on an input cap, targets**: `y ↦ (q ↦ capStripRatio q • cos θ(q.1) • y (R.strip i q))`; the weight
ratio makes the strip operator and the cap operator agree exactly where `cos θ ≠ 0`. -/
@[expose] def inputCapReadY : inputCapY (V := V) R i L δ →L[ℝ] StripLp (E := V) 4 :=
  (Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (-(L + 1))).toLp _)).comp
    ((translateLp (E := V) (-(L + 1)) 4).toLinearIsometry.toContinuousLinearMap.comp
      ((Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp _)).comp
        ((readEndLp (Kc) (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
          (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 0 4).comp
          (Lp.operatorMultiplication 4 ((memLp_inputCapRatioV R i hρ hρ0).toLp _)))))

include hρ hρ0 hδ in
/-- **`b₄₂` on an input cap, targets**: `y ↦ (z ↦ capStripRatio q⁻¹ • cos θ(q.1) • y q)`,
`q = R.chartCoordinate i z`. -/
@[expose] def inputCapWriteY : StripLp (E := V) 4 →L[ℝ] inputCapY (V := V) R i L δ :=
  (Lp.operatorMultiplication 4 ((memLp_inputCapRatioInvV R i hρ hρ0).toLp _)).comp
    ((writeEndLp (Kc) (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
      (shiftedInputCapData_cylindrical' R i (δ := δ) K₀) 0 4 (Gc).toFun
      (shiftedInputCapInverse_continuousOn R i K₀) (Gc).inv).comp
      ((Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp _)).comp
        ((Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _)).comp
          (translateLp (E := V) (L + 1) 4).toLinearIsometry.toContinuousLinearMap)))

theorem opMul_ae {X : Type*} [MeasurableSpace X] {ν : Measure X} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : X → W →L[ℝ] W} (hf : MemLp f ∞ ν) (y : Lp W 4 ν) :
    (Lp.operatorMultiplication 4 (hf.toLp f) y : X → W) =ᵐ[ν] fun x ↦ f x (y x) := by
  filter_upwards [Lp.operatorMultiplication_ae (hf.toLp f) y, hf.coeFn_toLp] with x e1 e2
  rw [e1, e2]

include hρ hρ0 hδ in
theorem inputCapReadY_ae (y : inputCapY (V := V) R i L δ) :
    (inputCapReadY R i hρ hρ0 hδ K₀ y : Point → V) =ᵐ[μ] fun q ↦
      capStripRatio R i (L := L) (δ := δ) q • (excisionCos ρ q.1 • y (R.strip i q)) := by
  have hS' := shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedInputCapData_cylindrical' R i (L := L) (δ := δ) K₀
  set m1 := Lp.operatorMultiplication 4 ((memLp_inputCapRatioV R i hρ hρ0).toLp _) y
  set r := readEndLp (Kc) hS' hC' 0 4 m1
  set f := Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp
    (capCosFrame (V := V) ρ (L + 1))) r
  set t := translateLp (E := V) (-(L + 1)) 4 f
  have e1 : (m1 : ℂ → V) =ᵐ[(Sc).measure] fun z ↦ ((S').weight z / (Sc).weight z) • y z := by
    filter_upwards [opMul_ae (memLp_inputCapRatioV R i hρ hρ0) y] with z hz
    rw [hz]
    rfl
  have e1' := ae_endInterior_of_ae (Kc) hS' hC' 0 e1
  have e2 := readEndLp_ae (Kc) hS' hC' 0 4 m1
  have e3 := opMul_ae (memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)) r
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
    rw [indicator_of_mem hI, capPerturbation_endChart, h1', shiftedInputCapEnd_shift R i (L + 1) hqC,
      capCosFrame_eq, stripShift_neg_stripShift]
    simp only [stripCosFrame, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [← inputCapRead_ratio R i hqC hlt]
    congr 1
    ring
  · rw [indicator_of_notMem (notMem_endInterior_stripShift (le_of_not_gt hlt)), map_zero, smul_zero,
      excisionCos_of_ge (by linarith), zero_smul, smul_zero]

include hρ hρ0 hδ in
theorem inputCapWriteY_ae (y : StripLp (E := V) 4) :
    (inputCapWriteY R i (δ := δ) hρ hρ0 hδ K₀ y : ℂ → V) =ᵐ[(Sc).measure] fun z ↦
      (capStripRatio R i (L := L) (δ := δ) (R.chartCoordinate i z))⁻¹ •
        (excisionCos ρ (R.chartCoordinate i z).1 • y (R.chartCoordinate i z)) := by
  have hS' := shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedInputCapData_cylindrical' R i (L := L) (δ := δ) K₀
  set t := translateLp (E := V) (L + 1) 4 y
  set m := Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _) t
  set v := Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp
    (capCosFrame (V := V) ρ (L + 1))) m
  set wv := writeEndLp (Kc) hS' hC' 0 4 (Gc).toFun (shiftedInputCapInverse_continuousOn R i K₀) (Gc).inv v
  have hv : ∀ᵐ p ∂μ, (v : Point → V) p =
      capCosFrame ρ (L + 1) p (shiftWeight δ (L + 1) p • y (stripShift (L + 1) p)) := by
    filter_upwards [opMul_ae (memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)) m,
      opMul_ae (memLp_top_shiftWeight (E := V) hδ (L + 1)) t, translateLp_ae (L + 1) 4 y] with p e1 e2 e3
    rw [e1, e2, e3]
    rfl
  have hv' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc) hS' hC' hv
  filter_upwards [opMul_ae (memLp_inputCapRatioInvV R i hρ hρ0) wv,
    writeEndLp_ae (Kc) hS' hC' 0 4 (Gc).toFun (shiftedInputCapInverse_continuousOn R i K₀) (Gc).inv v,
    hv', ae_mem_polygonOpenDisc (Sc)] with z e0 e1 e2 hz
  change (Lp.operatorMultiplication 4 ((memLp_inputCapRatioInvV R i hρ hρ0).toLp _) wv : ℂ → V) z = _
  rw [e0, e1]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  change z ∈ endImage (shiftedInputCapEnd R i (L + 1)) → _ at e2
  change _ • (endImage (shiftedInputCapEnd R i (L + 1))).indicator _ z = _
  by_cases hE : z ∈ endImage (shiftedInputCapEnd R i (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedInputCapEnd R i (L + 1)).toFun ((Gc).toFun z) = z at hback
    have hpC : (Gc).toFun z ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hz' : z = R.strip i (stripShift (L + 1) ((Gc).toFun z)) := by
      conv_lhs => rw [← hback]
      rw [shiftedInputCapEnd_apply R i (L + 1) hpC]
      rfl
    rw [indicator_of_mem hE, hx, shiftedInputCap_chartCoordinate R i hI hback, capCosFrame_eq]
    simp only [stripCosFrame, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    have key := inputCapWrite_ratio R i (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    rw [← key]
    congr 1
    ring
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : L + 1 ≤ (R.chartCoordinate i z).1 :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedInputCapEnd R i hz h)
    rw [excisionCos_of_ge (by linarith), zero_smul, smul_zero]

end Input

end JainFirst.Unconditional.Polygon.Caps.Excision
