module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapInput

/-!
# Output cap ↔ full strip with the `cos θ` cutoff (node `linear-excision`, maps `a₂₄`, `b₄₂` at end `0`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9) with the half plane `H`
of §11g. The output end is read in the polygon's end coordinates `(s, t)` (`dep = −s`); the output cap reads its end in
reflected coordinates `(−s, 1 − t)` (`outputCapEnd`), so the transplant carries the jet reflection `jetSign` on source
jets and the factor `−1` on targets, as the neck maps `selectedOutputNeck…` of `cap-end-identification`.

Route as for the input caps (`StripCapInput.lean`): weight change `S_cap → S'`, the end read / insertion on the output cap
end shifted by `σ = L + 1` (`shiftedOutputCapEnd`, planes of `swapModel c`), the strip reflection `reflectW` and the
translation `translateW`.

For `ρ + 1 < L`, `0 ≤ ρ`, `0 ≤ δ`, with `outputCapStripRatio q = e^{δ|q.1|} / S_cap.weight (R.strip 0 q)` and
`stripCosFrameRev ρ q = cos θ(−q.1) • 1`:
* `outputCapReadX_ae : (readX η) q = ratio q • jet(cos θ(−s))(q) (jetSign (η (R.strip 0 q)))`;
* `outputCapWriteX_ae : (writeX w) z = ratio q⁻¹ • jetSign (jet(cos θ(−s))(q) (w q))`, `q = R.chartCoordinate 0 z`;
* `outputCapReadY_ae : (readY y) q = −(ratio q • (cos θ(−q.1) • y (R.strip 0 q)))`;
* `outputCapWriteY_ae : (writeY y) z = −(ratio q⁻¹ • (cos θ(−q.1) • y q))`.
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

section Frames

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The reversed `cos θ` frame of the output strip**, `q ↦ cos θ(−q.1) • 1`. -/
@[expose] def stripCosFrameRev (ρ : ℝ) : Point → V →L[ℝ] V :=
  fun q ↦ excisionCos ρ (-q.1) • ContinuousLinearMap.id ℝ V

theorem stripCosFrameRev_eq (ρ : ℝ) : stripCosFrameRev (V := V) ρ = stripCosFrame ρ ∘ stripReflect := by
  funext q
  simp [stripCosFrameRev, stripCosFrame]

/-- **The reflection of the `cos θ` jet field**: `jetSign ∘ jet(cos θ)(reflect q) = jet(cos θ(−s))(q) ∘ jetSign`. -/
theorem jetSign_stripFibreJetField_reflect (ρ : ℝ) (q : Point) (j : V × V × V) :
    jetSign (stripFibreJetField (stripCosFrame ρ) (stripReflect q) j) =
      stripFibreJetField (stripCosFrameRev ρ) q (jetSign j) := by
  have hd : DifferentiableAt ℝ (stripCosFrame (V := V) ρ) (stripReflect q) :=
    (contDiff_stripCosFrame ρ).differentiable (by simp) _
  have hD : ∀ v, fderiv ℝ (stripCosFrameRev (V := V) ρ) q v =
      -fderiv ℝ (stripCosFrame ρ) (stripReflect q) v := by
    intro v
    rw [stripCosFrameRev_eq, fderiv_comp q hd (contDiff_stripReflect.differentiable (by simp) q),
      ContinuousLinearMap.comp_apply, fderiv_stripReflect,
      show ((-v.1, -v.2) : ℝ × ℝ) = -v from rfl, map_neg]
  have hB : stripCosFrameRev (V := V) ρ q = stripCosFrame ρ (stripReflect q) := by
    rw [stripCosFrameRev_eq]
    rfl
  rw [stripFibreJetField_apply, stripFibreJetField_apply, jetSign_apply, jetSign_apply, hD, hD, hB]
  simp only [map_neg, neg_apply, neg_add]

theorem stripFibreJetField_stripCosFrameRev_eq_zero {ρ : ℝ} {q : Point} (hq : ρ + 1 < -q.1)
    (j : V × V × V) : stripFibreJetField (stripCosFrameRev ρ) q j = 0 := by
  have h0 : stripCosFrameRev (V := V) ρ =ᶠ[𝓝 q] fun _ ↦ 0 := by
    filter_upwards [continuous_fst.neg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq)] with r hr
    simp only [stripCosFrameRev, excisionCos_of_ge (le_of_lt (show ρ + 1 < -r.1 from hr)), zero_smul]
  rw [stripFibreJetField_apply, h0.self_of_nhds, h0.fderiv_eq]
  simp

end Frames

/-! ### The output cap maps -/

section Output

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (c : StripTransverseModel V) (γ : CapPath c.form c.complexStructure c.upperPlane c.lowerPlane)
  {L δ ρ : ℝ} (hρ : ρ + 1 < L) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (outputCapDomain d hn))

local notation "a'" => shiftedOutputCapEnd R (L + 1)
local notation "Kc" => capPerturbation K₀ (shiftedOutputCapEnd R (L + 1))
local notation "Sc" => outputCapSobolevData R L δ
local notation "S'" => shiftedOutputCapData R L δ (L + 1)
local notation "Fc" => outputCapPlanes R γ L
local notation "Gc" => CapDisplacement.endInverse (shiftedOutputCapDisplacement R (L + 1))

/-- **The weight ratio of the output cap transplant**. -/
@[expose] def outputCapStripRatio (q : Point) : ℝ :=
  Real.exp (δ * |q.1|) / (outputCapSobolevData R L δ).weight (R.strip 0 q)

theorem shiftedOutputCapData_valid' (hL : 0 ≤ L) : (S').Valid (outputCapDomain d hn) :=
  shiftedOutputCapData_valid R hL δ (L + 1)

theorem shiftedOutputCapData_cylindrical' : CylindricalOnEnds (Kc) (S') δ :=
  shiftedOutputCapData_cylindrical R K₀ le_rfl δ

include hρ hρ0 in
theorem memLp_outputCapRatio {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    MemLp (fun z ↦ ((S').weight z / (Sc).weight z) • ContinuousLinearMap.id ℝ W) ∞ (Sc).measure :=
  memLp_top_weightRatio (outputCapSobolevData_valid R (inputCap_L_nonneg hρ hρ0) δ)
    (shiftedOutputCapWeight_contDiffOn R δ (L + 1)).continuousOn
    fun z hz ↦ (outputCapWeight_ratio_le R (inputCap_L_nonneg hρ hρ0) (by linarith) hz).1

include hρ hρ0 in
theorem memLp_outputCapRatioInv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    MemLp (fun z ↦ ((Sc).weight z / (S').weight z) • ContinuousLinearMap.id ℝ W) ∞ (S').measure :=
  memLp_top_weightRatio (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (outputCapSobolevData_valid R (inputCap_L_nonneg hρ hρ0) δ).2.2.1.continuousOn
    fun z hz ↦ (outputCapWeight_ratio_le R (inputCap_L_nonneg hρ hρ0) (by linarith) hz).2

theorem outputCapSide : ∀ (b : Bool) (s : ℝ), (s, if b then 1 else 0) ∈
    endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) →
    ((Kc).endChart 0).toFun (s, if b then 1 else 0) ∈ (outputCapDomain d hn).side 0 := by
  intro b s hp
  exact mem_capSide_of_mem_surface ((a').mapsTo_surface hp) ((a').boundary _ hp (by cases b <;> simp))

include hρ in
theorem outputCapFrame_maps (b : Bool) (s : ℝ)
    (hp : (s, if b then 1 else 0) ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0))) :
    MapsTo (capCosFrame (V := V) ρ (L + 1) (s, if b then 1 else 0))
      ((Fc) 0 (((Kc).endChart 0).toFun (s, if b then 1 else 0))) ((swapModel c).planes b s) ∧
    MapsTo (capCosFrame (V := V) ρ (L + 1) (s, if b then 1 else 0)) ((swapModel c).planes b s)
      ((Fc) 0 (((Kc).endChart 0).toFun (s, if b then 1 else 0))) := by
  have hpC : ((s, if b then 1 else 0) : Point) ∈ closedStrip := hp.2
  rw [capCosFrame_eq]
  by_cases h0 : excisionCos ρ (s + (L + 1)) = 0
  · refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩ <;>
    · simp only [stripCosFrame, stripShift_apply, h0, zero_smul, SetLike.mem_coe, zero_apply]
      exact Submodule.zero_mem _
  · have hlt : s + (L + 1) < ρ + 1 := by
      by_contra h
      exact h0 (excisionCos_of_ge (le_of_not_gt h))
    have hplane : (Fc) 0 (((Kc).endChart 0).toFun (s, if b then 1 else 0)) =
        (swapModel c).planes b s := by
      change (Fc) 0 ((a').toFun (s, if b then 1 else 0)) = _
      rw [shiftedOutputCapEnd_apply R (L + 1) hpC, swapModel_planes]
      have hpt : ((-(s, if b then (1 : ℝ) else 0).1 - (L + 1), 1 - (s, if b then (1 : ℝ) else 0).2) :
          Point) = (-(s + (L + 1)), 1 - if b then 1 else 0) := by
        ext
        · simp only
          ring
        · rfl
      rw [hpt]
      exact (outputCapPlanes_strip_model R c γ (L := L) (s := s + (L + 1)) (by linarith) b 0).trans rfl
    rw [hplane]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;>
    · simp only [stripCosFrame, SetLike.mem_coe, smul_apply, ContinuousLinearMap.id_apply]
      exact Submodule.smul_mem _ _ hv

include hρ hρ0 in
@[expose] def outputCapShiftRead :
    PolygonW1p (S') (outputCapDomain d hn) (Fc) 4 →L[ℝ] StripW1p δ (swapModel c).planes 4 :=
  readEndW1p (Kc) 0 (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 4 (Fc) (swapModel c).planes
    (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (outputCapSide R K₀)
    (fun b s hp ↦ (outputCapFrame_maps R c γ hρ K₀ b s hp).1)

include hρ hρ0 in
@[expose] def outputCapShiftWrite :
    StripW1p δ (swapModel c).planes 4 →L[ℝ] PolygonW1p (S') (outputCapDomain d hn) (Fc) 4 :=
  writeEndW1pInv (Kc) 0 (Gc) (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 4 (Fc) (swapModel c).planes
    (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (outputCapSide R K₀)
    (fun b s hp ↦ (outputCapFrame_maps R c γ hρ K₀ b s hp).2)

include hρ hρ0 in
@[expose] def outputCapToShift :
    outputCapW R γ L δ →L[ℝ] PolygonW1p (S') (outputCapDomain d hn) (Fc) 4 :=
  weightChange (Fc) (memLp_outputCapRatio R hρ hρ0)
    (outputCapSobolevData_valid R (inputCap_L_nonneg hρ hρ0) δ)

include hρ hρ0 in
@[expose] def outputCapFromShift :
    PolygonW1p (S') (outputCapDomain d hn) (Fc) 4 →L[ℝ] outputCapW R γ L δ :=
  weightChange (Fc) (memLp_outputCapRatioInv R hρ hρ0)
    (shiftedOutputCapData_valid' R (inputCap_L_nonneg hρ hρ0))

theorem swap_reflect_planes : ∀ b s, c.planes b s = (swapModel c).planes (!b) (-s) := by
  intro b s
  rw [swapModel_planes, Bool.not_not]
  rfl

theorem reflect_swap_planes : ∀ b s, (swapModel c).planes b s = c.planes (!b) (-s) := by
  intro b s
  rw [swapModel_planes]
  rfl

include hρ hρ0 hδ in
/-- **`a₂₄` on the output cap, sources**. -/
@[expose] def outputCapReadX : outputCapW R γ L δ →L[ℝ] StripW1p δ c.planes 4 :=
  (translateW (P := c.planes) (P' := c.planes) hδ (L + 1) (fun _ _ ↦ rfl)).comp
    ((reflectW (δ := δ) (P := (swapModel c).planes) (P' := c.planes) (swap_reflect_planes c)).comp
      ((outputCapShiftRead R c γ hρ hρ0 K₀).comp (outputCapToShift R c γ hρ hρ0)))

include hρ hρ0 hδ in
/-- **`b₄₂` on the output cap, sources**. -/
@[expose] def outputCapWriteX : StripW1p δ c.planes 4 →L[ℝ] outputCapW R γ L δ :=
  (outputCapFromShift R c γ hρ hρ0).comp ((outputCapShiftWrite R c γ hρ hρ0 K₀).comp
    ((reflectW (δ := δ) (P := c.planes) (P' := (swapModel c).planes) (reflect_swap_planes c)).comp
      (translateW (P := c.planes) (P' := c.planes) hδ (-(L + 1)) (fun _ _ ↦ rfl))))

/-! ### Geometry and ratios -/

theorem stripReflectShift_apply (σ : ℝ) (q : Point) :
    stripReflect (stripShift σ q) = (-(q.1 + σ), 1 - q.2) := rfl

theorem shiftedOutputCapEnd_pt (σ : ℝ) {q : Point} (hq : q ∈ closedStrip) :
    (shiftedOutputCapEnd R σ).toFun (stripReflect (stripShift σ q)) = R.strip 0 q := by
  rw [shiftedOutputCapEnd_apply R σ (stripReflect_mem_closedStrip (stripShift_mem_closedStrip σ hq))]
  congr 1
  ext
  · simp [stripShift]
  · simp [stripShift]

theorem stripShift_reflect_reflectShift (σ : ℝ) (q : Point) :
    stripShift σ (stripReflect (stripShift σ q)) = stripReflect q := by
  ext
  · simp [stripShift]
  · simp [stripShift]

theorem mem_endInterior_reflectShift {σ : ℝ} {q : Point} (hq : q ∈ openStrip) (h : -σ < q.1) :
    stripReflect (stripShift σ q) ∈ endInterior (0 : Fin (0 + 1)) := by
  rw [mem_endInterior_iff]
  simp only [↓reduceIte, stripReflectShift_apply]
  exact ⟨by linarith, by have := hq.1; have := hq.2; constructor <;> linarith⟩

theorem notMem_endInterior_reflectShift {σ : ℝ} {q : Point} (h : q.1 ≤ -σ) :
    stripReflect (stripShift σ q) ∉ endInterior (0 : Fin (0 + 1)) := by
  rw [mem_endInterior_iff]
  simp only [↓reduceIte, stripReflectShift_apply, not_and]
  intro h'
  linarith

theorem shiftedOutputCap_chartCoordinate {σ : ℝ} {z : ℂ} {p : Point}
    (hp : p ∈ endInterior (0 : Fin (0 + 1))) (hback : (shiftedOutputCapEnd R σ).toFun p = z) :
    R.chartCoordinate 0 z = stripShift (-σ) (stripReflect p) := by
  have hpC : p ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hp)
  rw [← hback, shiftedOutputCapEnd_apply R σ hpC]
  have hq : ((-p.1 - σ, 1 - p.2) : Point) ∈ closedStrip :=
    ⟨by linarith [hpC.2], by linarith [hpC.1]⟩
  rw [chartCoordinate_strip' R 0 hq]
  ext
  · simp [stripShift]
    ring
  · simp [stripShift]

theorem mem_endImage_shiftedOutputCapEnd {σ : ℝ} {z : ℂ} (hz : z ∈ openDisc)
    (h : -σ < (R.chartCoordinate 0 z).1) : z ∈ endImage (shiftedOutputCapEnd R σ) := by
  have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hz
  set q := R.chartCoordinate 0 z
  have hqC : q ∈ closedStrip := R.chartCoordinate_mem_closedStrip 0 hzs
  set p := stripReflect (stripShift σ q)
  have hpz : (shiftedOutputCapEnd R σ).toFun p = z :=
    (shiftedOutputCapEnd_pt R σ hqC).trans (strip_chartCoordinate_of_openDisc R 0 hz)
  have hpC : p ∈ closedStrip := stripReflect_mem_closedStrip (stripShift_mem_closedStrip σ hqC)
  have hpH : p ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    refine ⟨?_, hpC⟩
    simp only [decide_true, ↓reduceIte, p, stripReflectShift_apply]
    linarith
  have hpO : p.2 ∈ Ioo (0 : ℝ) 1 := by
    have ht : p.2 ∈ Icc (0 : ℝ) 1 := hpC
    refine ⟨lt_of_le_of_ne ht.1 fun h0 ↦ ?_, lt_of_le_of_ne ht.2 fun h1 ↦ ?_⟩
    · have hb := (shiftedOutputCapEnd R σ).boundary p hpH (Or.inl h0.symm)
      rw [hpz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
    · have hb := (shiftedOutputCapEnd R σ).boundary p hpH (Or.inr h1)
      rw [hpz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
  rw [endImage_eq_image]
  refine ⟨p, ?_, hpz⟩
  rw [mem_endInterior_iff]
  simp only [↓reduceIte]
  exact ⟨by simp only [p, stripReflectShift_apply]; linarith, hpO⟩

theorem shiftedOutputCapWeight_strip' (δ σ : ℝ) {q : Point} (hq : q ∈ closedStrip) :
    shiftedOutputCapWeight R δ σ (R.strip 0 q) = Real.exp (δ * capProfile 0 (-q.1 - σ)) := by
  have h := shiftedOutputCapWeight_strip R δ σ (stripReflect_mem_closedStrip hq)
  have hpt : ((-(stripReflect q).1, 1 - (stripReflect q).2) : Point) = q := by
    ext <;> simp
  rw [hpt] at h
  rw [h]
  simp

theorem outputCapRead_ratio {q : Point} (hq : q ∈ closedStrip) (h : -(L + 1) < q.1) :
    shiftWeight δ (L + 1) q * ((S').weight (R.strip 0 q) / (Sc).weight (R.strip 0 q)) =
      outputCapStripRatio R (L := L) (δ := δ) q := by
  change shiftWeight δ (L + 1) q * (shiftedOutputCapWeight R δ (L + 1) (R.strip 0 q) /
    (Sc).weight (R.strip 0 q)) = _
  rw [shiftedOutputCapWeight_strip' R δ (L + 1) hq, capProfile_of_nonpos le_rfl (by linarith),
    outputCapStripRatio, shiftWeight, mul_div_assoc', ← Real.exp_add]
  congr 2
  rw [show -q.1 - (L + 1) = -(q.1 + (L + 1)) by ring, abs_neg]
  ring

theorem outputCapWrite_ratio {p : Point} (hp : p ∈ closedStrip) (h : p.1 < 0) :
    (Sc).weight (R.strip 0 (stripShift (-(L + 1)) (stripReflect p))) /
        (S').weight (R.strip 0 (stripShift (-(L + 1)) (stripReflect p))) *
        shiftWeight δ (-(L + 1)) (stripReflect p) =
      (outputCapStripRatio R (L := L) (δ := δ) (stripShift (-(L + 1)) (stripReflect p)))⁻¹ := by
  change (Sc).weight _ / shiftedOutputCapWeight R δ (L + 1) _ * _ = _
  rw [shiftedOutputCapWeight_strip' R δ (L + 1)
    (stripShift_mem_closedStrip _ (stripReflect_mem_closedStrip hp))]
  have hs : -(stripShift (-(L + 1)) (stripReflect p)).1 - (L + 1) = p.1 := by
    simp [stripShift]
  rw [hs, capProfile_of_nonpos le_rfl h.le, outputCapStripRatio, shiftWeight, inv_div, mul_sub,
    Real.exp_sub]
  have h3 : |(stripReflect p).1 + -(L + 1)| = |(stripShift (-(L + 1)) (stripReflect p)).1| := rfl
  have h4 : |(stripReflect p).1| = |p.1| := by simp
  rw [h3, h4]
  have h1 := Real.exp_pos (δ * |p.1|)
  have h2 := Real.exp_pos (δ * |(stripShift (-(L + 1)) (stripReflect p)).1|)
  field_simp

/-! ### Almost-everywhere formulas -/

include hρ hρ0 in
theorem outputCapShiftRead_ae (x : PolygonW1p (S') (outputCapDomain d hn) (Fc) 4) :
    ((outputCapShiftRead R c γ hρ hρ0 K₀ x).val : Point → V × V × V) =ᵐ[μ]
      (endInterior (0 : Fin (0 + 1))).indicator (fun p ↦ stripFibreJetField (capCosFrame ρ (L + 1)) p
        (x.val ((shiftedOutputCapEnd R (L + 1)).toFun p))) :=
  (readEndW1p_ae (Kc) 0 (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 4 (Fc) (swapModel c).planes
    (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (outputCapSide R K₀)
    (fun b s hp ↦ (outputCapFrame_maps R c γ hρ K₀ b s hp).1) x).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]; rfl))

include hρ hρ0 in
theorem outputCapShiftWrite_ae (w : StripW1p δ (swapModel c).planes 4) :
    ((outputCapShiftWrite R c γ hρ hρ0 K₀ w).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
      (endImage (shiftedOutputCapEnd R (L + 1))).indicator (fun z ↦
        stripFibreJetField (capCosFrame ρ (L + 1)) ((Gc).toFun z) (w.val ((Gc).toFun z))) :=
  (writeEndW1pInv_ae (Kc) 0 (Gc) (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 4 (Fc) (swapModel c).planes
    (capCosFrame ρ (L + 1))
    (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).1
    (Classical.choose (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1)
    (Classical.choose_spec (capCosFrame_spec (V := V) (inputCap_shift_gt hρ)).2.1).2 one_pos
    (inputCapFrame_zero (inputCap_shift_gt hρ)) (fun _ ↦ 0) (outputCapSide R K₀)
    (fun b s hp ↦ (outputCapFrame_maps R c γ hρ K₀ b s hp).2) w).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]; rfl))

include hρ hρ0 hδ in
/-- **`a₂₄` on the output cap, a.e. formula** (jet reflection on the cap jet). -/
theorem outputCapReadX_ae (η : outputCapW R γ L δ) :
    ((outputCapReadX R c γ hρ hρ0 hδ K₀ η).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      outputCapStripRatio R (L := L) (δ := δ) q •
        stripFibreJetField (stripCosFrameRev ρ) q (jetSign (η.val (R.strip 0 q))) := by
  have hS' := shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀
  have h₀ : ((outputCapToShift R c γ hρ hρ0 η).val : ℂ → V × V × V) =ᵐ[(Sc).measure]
      fun z ↦ ((S').weight z / (Sc).weight z) • η.val z :=
    weightChange_ae (Fc) (memLp_outputCapRatio R hρ hρ0)
      (outputCapSobolevData_valid R (inputCap_L_nonneg hρ hρ0) δ) η
  have h₀' := ae_endInterior_of_ae (Kc) hS' hC' 0 h₀
  set x₁ := outputCapShiftRead R c γ hρ hρ0 K₀ (outputCapToShift R c γ hρ hρ0 η)
  have h₁ := outputCapShiftRead_ae R c γ hρ hρ0 K₀ (outputCapToShift R c γ hρ hρ0 η)
  set x₂ := reflectW (δ := δ) (P := (swapModel c).planes) (P' := c.planes) (swap_reflect_planes c) x₁
  have h₂ := reflectW_ae (δ := δ) (P := (swapModel c).planes) (P' := c.planes) (swap_reflect_planes c) x₁
  have h₃ := translateW_ae (P := c.planes) (P' := c.planes) hδ (L + 1) (fun _ _ ↦ rfl) x₂
  filter_upwards [h₃, ae_stripShift (L + 1) h₂, ae_stripShift (L + 1) (ae_reflect h₁),
    ae_stripShift (L + 1) (ae_reflect h₀'),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e3 e2 e1 e0 hq
  change ((translateW (P := c.planes) (P' := c.planes) hδ (L + 1) (fun _ _ ↦ rfl) x₂).val :
    Point → V × V × V) q = _
  rw [e3, e2, e1]
  by_cases hlt : -(L + 1) < q.1
  · have hI := mem_endInterior_reflectShift hq hlt
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have e0' := e0 hI
    rw [capPerturbation_endChart] at e0'
    rw [indicator_of_mem hI, e0']
    change shiftWeight δ (L + 1) q • jetSign (stripFibreJetField (capCosFrame ρ (L + 1)) _
      (((S').weight ((a').toFun (stripReflect (stripShift (L + 1) q))) /
        (Sc).weight ((a').toFun (stripReflect (stripShift (L + 1) q)))) •
        η.val ((a').toFun (stripReflect (stripShift (L + 1) q))))) = _
    rw [shiftedOutputCapEnd_pt R (L + 1) hqC, map_smul, stripFibreJetField_capCosFrame,
      stripShift_reflect_reflectShift, map_smul, jetSign_stripFibreJetField_reflect, smul_smul,
      outputCapRead_ratio R hqC hlt]
  · have hge : q.1 ≤ -(L + 1) := le_of_not_gt hlt
    rw [indicator_of_notMem (notMem_endInterior_reflectShift hge), map_zero, smul_zero,
      stripFibreJetField_stripCosFrameRev_eq_zero (by linarith), smul_zero]

include hρ hρ0 hδ in
/-- **`b₄₂` on the output cap, a.e. formula** (jet reflection back to the cap). -/
theorem outputCapWriteX_ae (w : StripW1p δ c.planes 4) :
    ((outputCapWriteX R c γ hρ hρ0 hδ K₀ w).val : ℂ → V × V × V) =ᵐ[(Sc).measure] fun z ↦
      (outputCapStripRatio R (L := L) (δ := δ) (R.chartCoordinate 0 z))⁻¹ •
        jetSign (stripFibreJetField (stripCosFrameRev ρ) (R.chartCoordinate 0 z)
          (w.val (R.chartCoordinate 0 z))) := by
  have hS' := shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀
  set w₁ := translateW (P := c.planes) (P' := c.planes) hδ (-(L + 1)) (fun _ _ ↦ rfl) w
  have h₁ := translateW_ae (P := c.planes) (P' := c.planes) hδ (-(L + 1)) (fun _ _ ↦ rfl) w
  set w₂ := reflectW (δ := δ) (P := c.planes) (P' := (swapModel c).planes) (reflect_swap_planes c) w₁
  have h₂ := reflectW_ae (δ := δ) (P := c.planes) (P' := (swapModel c).planes) (reflect_swap_planes c) w₁
  have h₂₁ : ∀ᵐ p ∂μ, (w₂.val : Point → V × V × V) p = jetSign (shiftWeight δ (-(L + 1)) (stripReflect p) •
      w.val (stripShift (-(L + 1)) (stripReflect p))) := by
    filter_upwards [h₂, ae_reflect h₁] with p a b
    rw [a, b]
  have h₂' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc) hS' hC' h₂₁
  have h₃ := outputCapShiftWrite_ae R c γ hρ hρ0 K₀ w₂
  have h₀ : ((outputCapFromShift R c γ hρ hρ0 (outputCapShiftWrite R c γ hρ hρ0 K₀ w₂)).val :
      ℂ → V × V × V) =ᵐ[(Sc).measure] fun z ↦ ((Sc).weight z / (S').weight z) •
        (outputCapShiftWrite R c γ hρ hρ0 K₀ w₂).val z :=
    weightChange_ae (Fc) (memLp_outputCapRatioInv R hρ hρ0) hS' _
  filter_upwards [h₀, h₃, h₂', ae_mem_polygonOpenDisc (Sc)] with z e0 e1 e2 hz
  change ((outputCapFromShift R c γ hρ hρ0 (outputCapShiftWrite R c γ hρ hρ0 K₀ w₂)).val :
    ℂ → V × V × V) z = _
  rw [e0, e1]
  by_cases hE : z ∈ endImage (shiftedOutputCapEnd R (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedOutputCapEnd R (L + 1)).toFun ((Gc).toFun z) = z at hback
    rw [indicator_of_mem hE, hx]
    have hpC : (Gc).toFun z ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hΓ := shiftedOutputCap_chartCoordinate R hI hback
    have hz' : z = R.strip 0 (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))) := by
      rw [← hΓ]
      exact (strip_chartCoordinate_of_openDisc R 0 hz).symm
    have hrefl : stripShift (L + 1) ((Gc).toFun z) =
        stripReflect (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))) := by
      ext
      · simp only [stripShift, stripReflect_apply]
        ring
      · simp only [stripShift, stripReflect_apply]
        ring
    rw [hΓ, map_smul, map_smul, stripFibreJetField_capCosFrame, hrefl]
    have hj : ∀ j : V × V × V, stripFibreJetField (stripCosFrame ρ)
        (stripReflect (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z)))) (jetSign j) =
        jetSign (stripFibreJetField (stripCosFrameRev ρ)
          (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))) j) := by
      intro j
      have h := jetSign_stripFibreJetField_reflect ρ
        (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))) (jetSign j)
      rw [jetSign_jetSign] at h
      rw [← h, jetSign_jetSign]
    rw [hj, smul_smul]
    congr 1
    have key := outputCapWrite_ratio R (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    exact key
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : (R.chartCoordinate 0 z).1 ≤ -(L + 1) :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedOutputCapEnd R hz h)
    rw [stripFibreJetField_stripCosFrameRev_eq_zero (by linarith), map_zero, smul_zero]

/-! ### Targets (factor `−1`) -/

theorem shiftedOutputCapInverse_continuousOn :
    ContinuousOn (Gc).toFun (endImage ((Kc).endChart 0)) := fun _ hz ↦
  ((Gc).smooth _ (DiscBoundaryExpansion.openDisc_subset_surface (outputCapDomain d hn)
    (endImage_subset_openDisc ((Kc).endChart 0) hz))).continuousAt.continuousWithinAt

include hρ hρ0 hδ in
/-- **`a₂₄` on the output cap, targets**: `y ↦ (q ↦ −(ratio q • cos θ(−q.1) • y (R.strip 0 q)))`. -/
@[expose] def outputCapReadY : outputCapY (V := V) R L δ →L[ℝ] StripLp (E := V) 4 :=
  -((Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _)).comp
    ((translateLp (E := V) (L + 1) 4).toLinearIsometry.toContinuousLinearMap.comp
      ((reflectLp (E := V) 4).toLinearIsometry.toContinuousLinearMap.comp
        ((Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp _)).comp
          ((readEndLp (Kc) (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
            (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 0 4).comp
            (Lp.operatorMultiplication 4 ((memLp_outputCapRatio R (δ := δ) hρ hρ0 (W := V)).toLp _)))))))

include hρ hρ0 hδ in
/-- **`b₄₂` on the output cap, targets**: `y ↦ (z ↦ −(ratio q⁻¹ • cos θ(−q.1) • y q))`, `q = R.chartCoordinate 0 z`. -/
@[expose] def outputCapWriteY : StripLp (E := V) 4 →L[ℝ] outputCapY (V := V) R L δ :=
  -((Lp.operatorMultiplication 4 ((memLp_outputCapRatioInv R (δ := δ) hρ hρ0 (W := V)).toLp _)).comp
    ((writeEndLp (Kc) (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
      (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀) 0 4 (Gc).toFun
      (shiftedOutputCapInverse_continuousOn R K₀) (Gc).inv).comp
      ((Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp _)).comp
        ((reflectLp (E := V) 4).toLinearIsometry.toContinuousLinearMap.comp
          ((Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (-(L + 1))).toLp _)).comp
            (translateLp (E := V) (-(L + 1)) 4).toLinearIsometry.toContinuousLinearMap)))))

include hρ hρ0 hδ in
theorem outputCapReadY_ae (y : outputCapY (V := V) R L δ) :
    (outputCapReadY R hρ hρ0 hδ K₀ y : Point → V) =ᵐ[μ] fun q ↦
      -(outputCapStripRatio R (L := L) (δ := δ) q • (excisionCos ρ (-q.1) • y (R.strip 0 q))) := by
  have hS' := shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀
  set m1 := Lp.operatorMultiplication 4 ((memLp_outputCapRatio R (δ := δ) hρ hρ0 (W := V)).toLp _) y
  set r := readEndLp (Kc) hS' hC' 0 4 m1
  set f := Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp
    (capCosFrame (V := V) ρ (L + 1))) r
  set g := reflectLp (E := V) 4 f
  set t := translateLp (E := V) (L + 1) 4 g
  set u := Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp
    (fun q ↦ shiftWeight δ (L + 1) q • ContinuousLinearMap.id ℝ V)) t
  have e1 : (m1 : ℂ → V) =ᵐ[(Sc).measure] fun z ↦ ((S').weight z / (Sc).weight z) • y z := by
    filter_upwards [opMul_ae (memLp_outputCapRatio R (δ := δ) hρ hρ0 (W := V)) y] with z hz
    rw [hz]
    rfl
  have e1' := ae_endInterior_of_ae (Kc) hS' hC' 0 e1
  have e2 := readEndLp_ae (Kc) hS' hC' 0 4 m1
  have e3 := opMul_ae (memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)) r
  have e4 := reflectLp_ae (E := V) 4 f
  have e5 := translateLp_ae (L + 1) 4 g
  have e6 := opMul_ae (memLp_top_shiftWeight (E := V) hδ (L + 1)) t
  have hneg : ((outputCapReadY R hρ hρ0 hδ K₀ y : StripLp (E := V) 4) : Point → V) =ᵐ[μ]
      fun q ↦ -(u : Point → V) q := by
    change ((-u : StripLp (E := V) 4) : Point → V) =ᵐ[μ] _
    exact Lp.coeFn_neg u
  filter_upwards [hneg, e6, e5, ae_stripShift (L + 1) e4, ae_stripShift (L + 1) (ae_reflect e3),
    ae_stripShift (L + 1) (ae_reflect e2), ae_stripShift (L + 1) (ae_reflect e1'),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h0 h6 h5 h4 h3 h2 h1 hq
  rw [h0, h6, h5, h4, h3, h2]
  congr 1
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  by_cases hlt : -(L + 1) < q.1
  · have hI := mem_endInterior_reflectShift hq hlt
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
    have h1' := h1 hI
    rw [capPerturbation_endChart] at h1'
    rw [indicator_of_mem hI, capPerturbation_endChart, h1', shiftedOutputCapEnd_pt R (L + 1) hqC,
      capCosFrame_eq, stripShift_reflect_reflectShift]
    simp only [stripCosFrame, smul_apply, ContinuousLinearMap.id_apply, smul_smul, stripReflect_apply]
    rw [← outputCapRead_ratio R hqC hlt]
    congr 1
    ring
  · rw [indicator_of_notMem (notMem_endInterior_reflectShift (le_of_not_gt hlt)), map_zero, smul_zero,
      excisionCos_of_ge (by linarith), zero_smul, smul_zero]

include hρ hρ0 hδ in
theorem outputCapWriteY_ae (y : StripLp (E := V) 4) :
    (outputCapWriteY R (δ := δ) hρ hρ0 hδ K₀ y : ℂ → V) =ᵐ[(Sc).measure] fun z ↦
      -((outputCapStripRatio R (L := L) (δ := δ) (R.chartCoordinate 0 z))⁻¹ •
        (excisionCos ρ (-(R.chartCoordinate 0 z).1) • y (R.chartCoordinate 0 z))) := by
  have hS' := shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0)
  have hC' := shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀
  set t := translateLp (E := V) (-(L + 1)) 4 y
  set m := Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (-(L + 1))).toLp
    (fun q ↦ shiftWeight δ (-(L + 1)) q • ContinuousLinearMap.id ℝ V)) t
  set g := reflectLp (E := V) 4 m
  set v := Lp.operatorMultiplication 4 ((memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)).toLp
    (capCosFrame (V := V) ρ (L + 1))) g
  set wv := writeEndLp (Kc) hS' hC' 0 4 (Gc).toFun (shiftedOutputCapInverse_continuousOn R K₀) (Gc).inv v
  set fin := Lp.operatorMultiplication 4 ((memLp_outputCapRatioInv R (δ := δ) hρ hρ0 (W := V)).toLp
    (fun z ↦ ((Sc).weight z / (S').weight z) • ContinuousLinearMap.id ℝ V)) wv
  have hv : ∀ᵐ p ∂μ, (v : Point → V) p = capCosFrame ρ (L + 1) p
      (shiftWeight δ (-(L + 1)) (stripReflect p) • y (stripShift (-(L + 1)) (stripReflect p))) := by
    filter_upwards [opMul_ae (memLp_top_capCosFrame (V := V) (inputCap_shift_gt hρ)) g,
      reflectLp_ae (E := V) 4 m, ae_reflect (opMul_ae (memLp_top_shiftWeight (E := V) hδ (-(L + 1))) t),
      ae_reflect (translateLp_ae (-(L + 1)) 4 y)] with p e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    rfl
  have hv' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc) hS' hC' hv
  have hneg : ((outputCapWriteY R (δ := δ) hρ hρ0 hδ K₀ y : outputCapY (V := V) R L δ) : ℂ → V)
      =ᵐ[(Sc).measure] fun z ↦ -(fin : ℂ → V) z := by
    change ((-fin : outputCapY (V := V) R L δ) : ℂ → V) =ᵐ[(Sc).measure] _
    exact Lp.coeFn_neg fin
  filter_upwards [hneg, opMul_ae (memLp_outputCapRatioInv R (δ := δ) hρ hρ0 (W := V)) wv,
    writeEndLp_ae (Kc) hS' hC' 0 4 (Gc).toFun (shiftedOutputCapInverse_continuousOn R K₀) (Gc).inv v,
    hv', ae_mem_polygonOpenDisc (Sc)] with z h0 e0 e1 e2 hz
  rw [h0, e0, e1]
  congr 1
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  change z ∈ endImage (shiftedOutputCapEnd R (L + 1)) → _ at e2
  change _ • (endImage (shiftedOutputCapEnd R (L + 1))).indicator _ z = _
  by_cases hE : z ∈ endImage (shiftedOutputCapEnd R (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedOutputCapEnd R (L + 1)).toFun ((Gc).toFun z) = z at hback
    have hpC : (Gc).toFun z ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hΓ := shiftedOutputCap_chartCoordinate R hI hback
    have hz' : z = R.strip 0 (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))) := by
      rw [← hΓ]
      exact (strip_chartCoordinate_of_openDisc R 0 hz).symm
    rw [indicator_of_mem hE, hx, hΓ, capCosFrame_eq]
    simp only [stripCosFrame, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    have key := outputCapWrite_ratio R (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    rw [← key]
    have hcos : (stripShift (L + 1) ((Gc).toFun z)).1 =
        -(stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))).1 := by
      simp only [stripShift, stripReflect_apply]
      ring
    rw [hcos]
    congr 1
    ring
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : (R.chartCoordinate 0 z).1 ≤ -(L + 1) :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedOutputCapEnd R hz h)
    rw [excisionCos_of_ge (by linarith), zero_smul, smul_zero]

end Output

end JainFirst.Unconditional.Polygon.Caps.Excision
