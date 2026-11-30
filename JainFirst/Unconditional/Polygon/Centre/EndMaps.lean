module

public import JainFirst.NativeInterface.PolygonEndSobolevComposition
public import JainFirst.NativeInterface.PolygonEndTargetComposition
public import JainFirst.NativeInterface.PolygonEndCompactValue
public import JainFirst.NativeInterface.PolygonSmoothCore
public import JainFirst.Native.StripAnalysis.StripTailFrameCutoff
public import JainFirst.Floer.V4.PolygonCharts.AffineEndPartition

/-!
# End read and write maps of a polygon completion (package C2, end maps)

For one end `i` of a polygon perturbation `K` with a cylindrical Sobolev datum `S`, and smooth
deep source frames `C, Ci` and target frames `T, Ti` (mutually inverse on the deep collar
`Deep start`), `exists_polygonEndMaps` constructs, for every cutoff `cutoff > start + 1`, the four
bounded maps of the end input of `graphPolygon_isFredholm_of_endModels`:

* `rX`: restriction `W¹ᵖ_δ(polygon) → W¹ᵖ_δ(strip)` by the fibre field `χ_cutoff • C`;
* `wX`: insertion back by `χ_(cutoff - 1) • Ci` through the actual inverse chart;
* `rY`, `wY`: the same on the `Lᵖ` targets with `χ_cutoff • T` and `χ_(cutoff - 1) • Ti`;

with their exact almost-everywhere formulas and the two exact composition identities
`wX ∘ rX = endCutoff cutoff i` (value slot) and `wY ∘ rY = endCutoff cutoff i`, where
`endCutoff` is the end cutoff of the harmonic end partition `R`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The deep collar of signed depth beyond `start`, in the closed strip. -/
@[expose] def endDeep (out : Bool) (start : ℝ) : Set Point :=
  {q | start < signedStripTailLength out q} ∩ closedStrip

theorem endCutoff_eq_stripTailModelCutoff {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
    (R : AffineEndRadii d hn) (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) :
    R.endCutoff cutoff i z =
      stripTailModelCutoff (decide (i = 0)) cutoff (R.chartCoordinate i z) := by
  by_cases hi : i = 0 <;>
    simp [AffineEndRadii.endCutoff, AffineEndRadii.endDepth, stripTailModelCutoff,
      signedStripTailLength, hi]

theorem signedEndLength_eq_signedStripTailLength {n : ℕ} (i : Fin (n + 1)) (q : Point) :
    signedEndLength i q = signedStripTailLength (decide (i = 0)) q := by
  by_cases hi : i = 0 <;> simp [signedEndLength, signedStripTailLength, hi]

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (K : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (R : AffineEndRadii d hn) (i : Fin (n + 1))

local notation "out" => decide (i = 0)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart K i)
local notation "Γ" => AffineEndRadii.chartCoordinate R i
local notation "Env" => endImage (PolygonData.endChart K i)
local notation "χc" => stripTailModelCutoff (decide (i = 0))

include R in
/-- Off the open end image the end cutoff vanishes on the open disc. -/
theorem endCutoff_eq_zero_of_notMem_endImage
    (hEnd : EqOn (e) (R.chart i).toFun (endHalfStrip (out)))
    {cutoff : ℝ} (hcut : 0 ≤ cutoff) {z : ℂ} (hz : z ∈ openDisc) (hzE : z ∉ Env) :
    R.endCutoff cutoff i z = 0 := by
  by_contra h
  have hdepth : cutoff < R.endDepth i z :=
    lt_of_not_ge fun h' ↦ h ((R.endCutoff_eq_zero_iff cutoff i z).2 h')
  have hzs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hqS : (Γ) z ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hzs
  have hqz : (R.chart i).toFun ((Γ) z) = z := R.chart_chartCoordinate i hzs
  have hsign : if i = 0 then ((Γ) z).1 < 0 else 0 < ((Γ) z).1 := by
    by_cases hi : i = 0
    · simp only [AffineEndRadii.endDepth, hi, ite_true] at hdepth
      simp only [hi, ite_true]
      linarith
    · simp only [AffineEndRadii.endDepth, hi, ite_false] at hdepth
      simp only [hi, ite_false]
      linarith
  have hH : (Γ) z ∈ endHalfStrip (out) := by
    refine ⟨?_, hqS⟩
    by_cases hi : i = 0
    · simp only [hi, ite_true] at hsign
      simp only [hi, decide_true, ite_true]
      linarith
    · simp only [hi, ite_false] at hsign
      simp only [hi, decide_false, Bool.false_eq_true, ite_false]
      linarith
  have ht : ((Γ) z).2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := hqS
    refine ⟨lt_of_le_of_ne h0 fun h0' ↦ ?_, lt_of_le_of_ne h1 fun h1' ↦ ?_⟩
    · have hb := (R.chart i).boundary _ hH (Or.inl h0'.symm)
      rw [hqz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
    · have hb := (R.chart i).boundary _ hH (Or.inr h1')
      rw [hqz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
  have hqI : (Γ) z ∈ endInterior i := mem_endInterior_iff.2 ⟨hsign, ht⟩
  apply hzE
  rw [endImage_eq_image]
  exact ⟨(Γ) z, hqI, (hEnd hH).trans hqz⟩

/-- The two cutoff frames compose to the end cutoff, pointwise on the open disc. -/
theorem endImage_indicator_cutoff_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hEnd : EqOn (e) (R.chart i).toFun (endHalfStrip (out)))
    {start cutoff : ℝ} (hstart : 0 ≤ start) (hcut : start + 1 < cutoff)
    (A : Point → V →L[ℝ] W) (B : Point → W →L[ℝ] V)
    (hBA : ∀ q ∈ endDeep (out) start, ∀ w, B q (A q w) = w) {z : ℂ} (hz : z ∈ openDisc)
    (w : ℂ → V) :
    (Env).indicator (fun z ↦ (χc (cutoff - 1) ((Γ) z) • B ((Γ) z))
        ((χc cutoff ((Γ) z) • A ((Γ) z)) (w z))) z = R.endCutoff cutoff i z • w z := by
  have hcut0 : 0 ≤ cutoff := by linarith
  by_cases hzE : z ∈ Env
  · rw [indicator_of_mem hzE, endCutoff_eq_stripTailModelCutoff]
    by_cases hχ : χc cutoff ((Γ) z) = 0
    · simp only [hχ, zero_smul, zero_apply, map_zero]
    · have hlen : cutoff < signedStripTailLength (out) ((Γ) z) :=
        lt_of_not_ge fun h ↦ hχ (stripTailModelCutoff_eq_zero _ _ h)
      have hone : χc (cutoff - 1) ((Γ) z) = 1 :=
        stripTailModelCutoff_eq_one _ _ (by linarith)
      have hzs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
      have hdeep : (Γ) z ∈ endDeep (out) start :=
        ⟨by change start < _; linarith, R.chartCoordinate_mem_closedStrip i hzs⟩
      simp only [hone, one_smul, smul_apply, map_smul, hBA _ hdeep]
  · rw [indicator_of_notMem hzE, endCutoff_eq_zero_of_notMem_endImage K R i hEnd hcut0 hz hzE,
      zero_smul]

variable (hS : S.Valid d) (hC : CylindricalOnEnds K S δ)

include hS hC in
/-- Almost every point of the open end image reads back through the inverse chart: a
statement holding almost everywhere on the model strip holds at `Γ z` for almost every `z`
in the end image. -/
theorem ae_endImage_of_ae_strip
    (hEnd : EqOn (e) (R.chart i).toFun (endHalfStrip (out))) {P : Point → Prop}
    (h : ∀ᵐ q ∂μ, P q) : ∀ᵐ z ∂S.measure, z ∈ Env → (Γ) z ∈ endInterior i ∧ (e) ((Γ) z) = z ∧
      P ((Γ) z) := by
  have hΓ : ContinuousOn (Γ) (Env) := fun z hz ↦
    (R.chartCoordinate_contDiffAt i
      (DiscBoundaryExpansion.openDisc_subset_surface d
        (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ endInterior i, (Γ) ((e) q) = q := by
    intro q hq
    rw [hEnd (interior_subset (show q ∈ interior (endHalfStrip (out)) from hq))]
    exact R.chartCoordinate_chart i
      (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength i).1 hq).2)
  have hMP := measurePreserving_endInverse K hS hC i (Γ) hΓ hInv
  have hMeasures : (volume : Measure Point).restrict (endInterior i) ≤ μ :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hR : ∀ᵐ z ∂S.measure.restrict (Env), P ((Env).indicator (Γ) z) :=
    hMP.quasiMeasurePreserving.tendsto_ae.eventually (h.filter_mono (ae_mono hMeasures))
  have hR' := (ae_restrict_iff' (isOpen_endImage (K.endChart i)).measurableSet).1 hR
  filter_upwards [hR'] with z hz hzE
  obtain ⟨hU, hback⟩ := endInterior_mem_of_endImage (K.endChart i) (Γ) hInv hzE
  have hP := hz hzE
  rw [indicator_of_mem hzE] at hP
  exact ⟨hU, hback, hP⟩

variable (F : Fin (n + 1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ V)

include hS hC in
/-- **The four end maps** with cutoffs `χ_cutoff` (restriction) and `χ_(cutoff - 1)`
(insertion), their almost-everywhere formulas, and the two exact composition identities with the
end cutoff of the end partition `R`. -/
theorem exists_polygonEndMaps
    (hEnd : EqOn (e) (R.chart i).toFun (endHalfStrip (out)))
    (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      (e) (s, if b then 1 else 0) ∈ d.side (side b))
    {start : ℝ} (hstart : 0 ≤ start) (C Ci T Ti : Point → V →L[ℝ] V)
    (hCs : ContDiffOn ℝ ∞ C (endDeep (out) start))
    (hCis : ContDiffOn ℝ ∞ Ci (endDeep (out) start))
    (hTs : ContDiffOn ℝ ∞ T (endDeep (out) start))
    (hTis : ContDiffOn ℝ ∞ Ti (endDeep (out) start))
    (hCinv : ∀ q ∈ endDeep (out) start, ∀ w, Ci q (C q w) = w ∧ C q (Ci q w) = w)
    (hTinv : ∀ q ∈ endDeep (out) start, ∀ w, Ti q (T q w) = w)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      ‖C q‖ + ‖fderiv ℝ C q‖ + (‖Ci q‖ + ‖fderiv ℝ Ci q‖) + (‖T q‖ + ‖Ti q‖) ≤ M)
    (hTrace : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      start < signedStripTailLength (out) (s, if b then 1 else 0) → ∀ v,
        (C (s, if b then 1 else 0) v ∈ Q b s ↔ v ∈ F (side b) ((e) (s, if b then 1 else 0))))
    {cutoff : ℝ} (hcut : start + 1 < cutoff) :
    ∃ (rX : PolygonW1p S d F 4 →L[ℝ] StripW1p δ Q 4)
      (wX : StripW1p δ Q 4 →L[ℝ] PolygonW1p S d F 4)
      (rY : PolygonLp (V := V) S 4 →L[ℝ] StripLp (E := V) 4)
      (wY : StripLp (E := V) 4 →L[ℝ] PolygonLp (V := V) S 4),
      (∀ v : PolygonW1p S d F 4, ((rX v).val : Point → V × V × V) =ᵐ[μ]
        (endInterior i).indicator
          (fun q ↦ stripFibreJetField (fun q ↦ χc cutoff q • C q) q (v.val ((e) q)))) ∧
      (∀ w : StripW1p δ Q 4, ((wX w).val : ℂ → V × V × V) =ᵐ[S.measure] (Env).indicator
        (fun z ↦ stripFibreJetField (fun q ↦ χc (cutoff - 1) q • Ci q) ((Γ) z)
          (w.val ((Γ) z)))) ∧
      (∀ y : PolygonLp (V := V) S 4, (rY y : Point → V) =ᵐ[μ] (endInterior i).indicator
        (fun q ↦ (χc cutoff q • T q) (y ((e) q)))) ∧
      (∀ y : StripLp (E := V) 4, (wY y : ℂ → V) =ᵐ[S.measure] (Env).indicator
        (fun z ↦ (χc (cutoff - 1) ((Γ) z) • Ti ((Γ) z)) (y ((Γ) z)))) ∧
      (∀ v : PolygonW1p S d F 4, (fun z ↦ ((wX (rX v)).val z).1) =ᵐ[S.measure]
        fun z ↦ R.endCutoff cutoff i z • (v.val z).1) ∧
      (∀ y : PolygonLp (V := V) S 4, (wY (rY y) : ℂ → V) =ᵐ[S.measure]
        fun z ↦ R.endCutoff cutoff i z • y z) := by
  have hc1 : start < cutoff - 1 := by linarith
  have hc0 : start < cutoff := by linarith
  have hBC : ∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      ‖C q‖ + ‖fderiv ℝ C q‖ ≤ M := by
    intro q hq hq'
    have h := hBound q hq hq'
    linarith [norm_nonneg (Ci q), norm_nonneg (fderiv ℝ Ci q), norm_nonneg (T q),
      norm_nonneg (Ti q)]
  have hBCi : ∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      ‖Ci q‖ + ‖fderiv ℝ Ci q‖ ≤ M := by
    intro q hq hq'
    have h := hBound q hq hq'
    linarith [norm_nonneg (C q), norm_nonneg (fderiv ℝ C q), norm_nonneg (T q),
      norm_nonneg (Ti q)]
  have hBT : ∀ q ∈ openStrip, start < signedStripTailLength (out) q → ‖T q‖ ≤ M := by
    intro q hq hq'
    have h := hBound q hq hq'
    linarith [norm_nonneg (C q), norm_nonneg (fderiv ℝ C q), norm_nonneg (Ci q),
      norm_nonneg (fderiv ℝ Ci q), norm_nonneg (Ti q)]
  have hBTi : ∀ q ∈ openStrip, start < signedStripTailLength (out) q → ‖Ti q‖ ≤ M := by
    intro q hq hq'
    have h := hBound q hq hq'
    linarith [norm_nonneg (C q), norm_nonneg (fderiv ℝ C q), norm_nonneg (Ci q),
      norm_nonneg (fderiv ℝ Ci q), norm_nonneg (T q)]
  obtain ⟨hA, ⟨BA, _, hBA⟩, hAzero, -⟩ :=
    exists_bounded_stripTailCutoffFrame (out) hc0 C hCs hM hBC
  obtain ⟨hB, ⟨BB, _, hBB⟩, hBzero, -⟩ :=
    exists_bounded_stripTailCutoffFrame (out) hc1 Ci hCis hM hBCi
  have hZA : ∀ q ∈ closedStrip, signedEndLength i q ≤ cutoff →
      (fun q ↦ χc cutoff q • C q) q = 0 :=
    fun q _ hq ↦ hAzero q ((signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  have hZB : ∀ q ∈ closedStrip, signedEndLength i q ≤ cutoff - 1 →
      (fun q ↦ χc (cutoff - 1) q • Ci q) q = 0 :=
    fun q _ hq ↦ hBzero q ((signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  have hPlaneA : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      MapsTo ((fun q ↦ χc cutoff q • C q) (s, if b then 1 else 0))
        (F (side b) ((e) (s, if b then 1 else 0))) (Q b s) := by
    intro b s hs
    apply stripTailCutoffFrame_maps_plane (out) cutoff C
    intro hp v hv
    exact (hTrace b s hs (hc0.trans_le hp) v).2 hv
  have hPlaneB : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      MapsTo ((fun q ↦ χc (cutoff - 1) q • Ci q) (s, if b then 1 else 0))
        (Q b s) (F (side b) ((e) (s, if b then 1 else 0))) := by
    intro b s hs
    apply stripTailCutoffFrame_maps_plane (out) (cutoff - 1) Ci
    intro hp v hv
    have hd : start < signedStripTailLength (out) (s, if b then 1 else 0) := hc1.trans_le hp
    have hdeep : (s, if b then (1 : ℝ) else 0) ∈ endDeep (out) start := ⟨hd, hs.2⟩
    apply (hTrace b s hs hd (Ci _ v)).1
    rw [(hCinv _ hdeep v).2]
    exact hv
  have hpos0 : 0 < cutoff := by linarith
  have hpos1 : 0 < cutoff - 1 := by linarith
  have hΓ : ContinuousOn (Γ) (Env) := fun z hz ↦
    (R.chartCoordinate_contDiffAt i
      (DiscBoundaryExpansion.openDisc_subset_surface d
        (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ endInterior i, (Γ) ((e) q) = q := by
    intro q hq
    rw [hEnd (interior_subset (show q ∈ interior (endHalfStrip (out)) from hq))]
    exact R.chartCoordinate_chart i
      (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength i).1 hq).2)
  have hTA := memLp_top_stripTailCutoffFrame (out) hc0 T hTs hM hBT
  have hTB := memLp_top_stripTailCutoffFrame (out) hc1 Ti hTis hM hBTi
  let TA := hTA.toLp _
  let TB := hTB.toLp _
  let rX := readEndW1p K i hS hC 4 F Q (fun q ↦ χc cutoff q • C q) hA BA hBA hpos0 hZA side
    hSide hPlaneA
  let wX := writeEndW1p K R i hEnd hS hC 4 F Q (fun q ↦ χc (cutoff - 1) q • Ci q) hB BB hBB
    hpos1 hZB side hSide hPlaneB
  let rY := (Lp.operatorMultiplication (4 : ℝ≥0∞) TA).comp (readEndLp K hS hC i 4)
  let wY := (writeEndLp K hS hC i 4 (Γ) hΓ hInv).comp (Lp.operatorMultiplication (4 : ℝ≥0∞) TB)
  have hrX : ∀ v : PolygonW1p S d F 4, ((rX v).val : Point → V × V × V) =ᵐ[μ]
      (endInterior i).indicator
        (fun q ↦ stripFibreJetField (fun q ↦ χc cutoff q • C q) q (v.val ((e) q))) :=
    fun v ↦ (readEndW1p_ae K i hS hC 4 F Q _ hA BA hBA hpos0 hZA side hSide hPlaneA v).trans
      (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]))
  have hwX : ∀ w : StripW1p δ Q 4, ((wX w).val : ℂ → V × V × V) =ᵐ[S.measure] (Env).indicator
      (fun z ↦ stripFibreJetField (fun q ↦ χc (cutoff - 1) q • Ci q) ((Γ) z)
        (w.val ((Γ) z))) :=
    fun w ↦ (writeEndW1p_ae K R i hEnd hS hC 4 F Q _ hB BB hBB hpos1 hZB side hSide hPlaneB
      w).trans (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]))
  have hrY : ∀ y : PolygonLp (V := V) S 4, (rY y : Point → V) =ᵐ[μ] (endInterior i).indicator
      (fun q ↦ (χc cutoff q • T q) (y ((e) q))) := by
    intro y
    filter_upwards [Lp.operatorMultiplication_ae TA (readEndLp K hS hC i 4 y), hTA.coeFn_toLp,
      readEndLp_ae K hS hC i 4 y] with q h1 h2 h3
    change Lp.operatorMultiplication (4 : ℝ≥0∞) TA (readEndLp K hS hC i 4 y) q = _
    rw [h1, h2, h3]
    by_cases hq : q ∈ endInterior i
    · rw [indicator_of_mem hq, indicator_of_mem hq]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, map_zero]
  have hwY : ∀ y : StripLp (E := V) 4, (wY y : ℂ → V) =ᵐ[S.measure] (Env).indicator
      (fun z ↦ (χc (cutoff - 1) ((Γ) z) • Ti ((Γ) z)) (y ((Γ) z))) := by
    intro y
    have hstrip : ∀ᵐ q ∂μ, Lp.operatorMultiplication (4 : ℝ≥0∞) TB y q =
        (χc (cutoff - 1) q • Ti q) (y q) := by
      filter_upwards [Lp.operatorMultiplication_ae TB y, hTB.coeFn_toLp] with q h1 h2
      rw [h1, h2]
    filter_upwards [writeEndLp_ae K hS hC i 4 (Γ) hΓ hInv
        (Lp.operatorMultiplication (4 : ℝ≥0∞) TB y),
      ae_endImage_of_ae_strip K R i hS hC hEnd hstrip] with z h1 h2
    change writeEndLp K hS hC i 4 (Γ) hΓ hInv (Lp.operatorMultiplication (4 : ℝ≥0∞) TB y) z = _
    rw [h1]
    by_cases hz : z ∈ Env
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      exact (h2 hz).2.2
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have hEndX : ∀ v : PolygonW1p S d F 4, (fun z ↦ ((wX (rX v)).val z).1) =ᵐ[S.measure]
      fun z ↦ R.endCutoff cutoff i z • (v.val z).1 := by
    intro v
    filter_upwards [writeEndW1p_readEndW1p_value_ae K R i hEnd hS hC 4 F Q _ hA BA hBA hpos0 hZA
        _ hB BB hBB hpos1 hZB side hSide hPlaneA hPlaneB v, ae_mem_polygonOpenDisc S]
      with z h1 h2
    rw [h1]
    exact endImage_indicator_cutoff_comp K R i hEnd hstart hcut C Ci
      (fun q hq w ↦ (hCinv q hq w).1) h2 (fun z ↦ (v.val z).1)
  have hEndY : ∀ y : PolygonLp (V := V) S 4, (wY (rY y) : ℂ → V) =ᵐ[S.measure]
      fun z ↦ R.endCutoff cutoff i z • y z := by
    intro y
    filter_upwards [hwY (rY y), ae_endImage_of_ae_strip K R i hS hC hEnd (hrY y),
      ae_mem_polygonOpenDisc S] with z h1 h2 h3
    rw [h1]
    have hEq : (Env).indicator (fun z ↦ (χc (cutoff - 1) ((Γ) z) • Ti ((Γ) z))
          ((rY y : Point → V) ((Γ) z))) z =
        (Env).indicator (fun z ↦ (χc (cutoff - 1) ((Γ) z) • Ti ((Γ) z))
          ((χc cutoff ((Γ) z) • T ((Γ) z)) (y z))) z := by
      by_cases hz : z ∈ Env
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        obtain ⟨hU, hback, hP⟩ := h2 hz
        rw [hP, indicator_of_mem hU, hback]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    rw [hEq]
    exact endImage_indicator_cutoff_comp K R i hEnd hstart hcut T Ti
      (fun q hq w ↦ hTinv q hq w) h3 (fun z ↦ y z)
  exact ⟨rX, wX, rY, wY, hrX, hwX, hrY, hwY, hEndX, hEndY⟩

end JainFirst.Unconditional.Polygon.Centre
