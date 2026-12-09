module

public import JainFirst.Unconditional.Polygon.Caps.Excision.Cutoffs
public import JainFirst.Unconditional.Polygon.Capping.DeepReplacement
public import JainFirst.Unconditional.Polygon.Caps.NeckMaps

/-!
# Polygon end ↔ full strip with a tail cutoff (node `linear-excision`, strip half)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the maps
`a₁₄` (polygon → strip) and `b₄₁` (strip → polygon) read and write one end of the polygon through the end
chart and the frames of its end model, cut off by `sin θ` of the depth (support `[ρ, ∞)`, unbounded).

Generic in a polygon with an `EndFrameModel m` of end `i` (frames `C, Ci` on sources, the LITERAL target
frames `T, Ti` on targets) and a `TailCutoff m.start` (a smooth cutoff of the depth supported beyond some
`a > start`, bounded with bounded derivative):

* `endReadX m hS hC χ : PolygonW1p S d F 4 →L StripW1p δ m.c.planes 4` (frame `χ(dep) • C`),
* `endWriteX` (frame `χ(dep) • Ci`, through the affine inverse chart),
* `endReadY` (frame `χ(dep) • T`), `endWriteY` (frame `χ(dep) • Ti`),

with their exact almost-everywhere formulas `endReadX_ae`, `endWriteX_ae`, `endReadY_ae`, `endWriteY_ae`.
They are the end maps of `Centre.exists_polygonEndMaps` (`readEndW1p`, `writeEndW1p`, `readEndLp`,
`writeEndLp`) with the cutoff of the excision in place of the unit collar cutoff.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Caps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **A tail cutoff beyond `start`**: a smooth function of the depth, bounded with bounded derivative,
supported beyond some `a > max start 0`. -/
structure TailCutoff (start : ℝ) where
  /-- The cutoff, as a function of the signed depth. -/
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  /-- A depth beyond which the support lies. -/
  a : ℝ
  start_lt : start < a
  pos : 0 < a
  support : tsupport χ ⊆ Ioi a
  /-- A bound for the cutoff. -/
  c₀ : ℝ
  bound : ∀ s, |χ s| ≤ c₀
  /-- A bound for its derivative. -/
  c₁ : ℝ
  bound' : ∀ s, ‖fderiv ℝ χ s‖ ≤ c₁

/-- **The `sin θ` cutoff** of a cut `ρ` beyond `start + 1` is a tail cutoff. -/
@[expose] def sinTailCutoff {start ρ : ℝ} (h0 : 0 ≤ start) (h : start + 1 < ρ) : TailCutoff start where
  χ := excisionSin ρ
  smooth := contDiff_excisionSin ρ
  a := ρ - 1
  start_lt := by linarith
  pos := by linarith
  support := tsupport_excisionSin_subset.trans fun s hs ↦ by
    simp only [mem_Ici] at hs
    simp only [mem_Ioi]
    linarith
  c₀ := 1
  bound := abs_excisionSin_le_one
  c₁ := Classical.choose (exists_bound_fderiv_excision ρ)
  bound' s := ((Classical.choose_spec (exists_bound_fderiv_excision ρ)).2 s).2

theorem sinTailCutoff_χ {start ρ : ℝ} (h0 : 0 ≤ start) (h : start + 1 < ρ) :
    (sinTailCutoff h0 h).χ = excisionSin ρ := rfl

section Generic

variable {E H Mf V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace Mf] [ChartedSpace H Mf] [IsManifold I ∞ Mf]
  {form : SmoothTwoForm I Mf} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {S : SobolevData} {R : AffineEndRadii d hn} {δ : ℝ}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {i : Fin (n + 1)} {row : ℂ → (V × V × V) →L[ℝ] V}
  (m : EndFrameModel K R δ F i row) (hS : S.Valid d) (hC : CylindricalOnEnds K S δ)
  (χ : TailCutoff m.start)

local notation "out" => decide (i = 0)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart K i)
local notation "Γ" => AffineEndRadii.chartCoordinate R i
local notation "Env" => endImage (PolygonData.endChart K i)

/-- The tail frame of a deep frame bounded together with its derivative. -/
theorem tailFrame_spec (A : Point → V →L[ℝ] V) (hA : ContDiffOn ℝ ∞ A (endDeep (out) m.start))
    (hB : ∀ q ∈ openStrip, m.start < signedStripTailLength (out) q → ‖A q‖ + ‖fderiv ℝ A q‖ ≤ m.Mb) :
    ContDiffOn ℝ ∞ (windowFrame (out) χ.χ A) closedStrip ∧
      (∃ c ≥ (0 : ℝ), ∀ q ∈ openStrip,
        ‖windowFrame (out) χ.χ A q‖ + ‖fderiv ℝ (windowFrame (out) χ.χ A) q‖ ≤ c) ∧
      (∀ q, signedStripTailLength (out) q ≤ χ.a → windowFrame (out) χ.χ A q = 0) :=
  exists_bounded_tailFrame (out) χ.start_lt χ.smooth χ.support χ.bound χ.bound' A hA m.Mb_nonneg hB

/-- The tail frame of a bounded deep frame is essentially bounded on the strip. -/
theorem memLp_top_tailFrame (A : Point → V →L[ℝ] V) (hA : ContDiffOn ℝ ∞ A (endDeep (out) m.start))
    (hB : ∀ q ∈ openStrip, m.start < signedStripTailLength (out) q → ‖A q‖ ≤ m.Mb) :
    MemLp (windowFrame (out) χ.χ A) ∞ μ := by
  let dep := signedStripTailLength (out)
  have hdep : ContDiff ℝ ∞ dep := contDiff_signedStripTailLength (out)
  let U := {q : Point | m.start < dep q}
  have hU : IsOpen U := isOpen_lt continuous_const hdep.continuous
  have hO : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Point → ℝ))).measurableSet
  have hcont : ContinuousOn (windowFrame (out) χ.χ A) openStrip := by
    intro q hq
    by_cases hqU : q ∈ U
    · have hN : endDeep (out) m.start ∈ 𝓝 q := endDeep_mem_nhds hq hqU
      exact ((χ.smooth.continuous.comp hdep.continuous).continuousAt.smul
        (hA.continuousOn.continuousAt hN)).continuousWithinAt
    · have hq' : dep q ∉ tsupport χ.χ := fun h' ↦ hqU (χ.start_lt.trans (χ.support h'))
      exact (continuousAt_const.congr
        (windowFrame_eventually_zero (out) A hq').symm).continuousWithinAt
  have hc₀ : 0 ≤ χ.c₀ := (abs_nonneg _).trans (χ.bound 0)
  apply memLp_top_of_bound (hcont.aestronglyMeasurable hO) (χ.c₀ * m.Mb)
  filter_upwards [ae_restrict_mem hO] with q hq
  by_cases hqU : q ∈ U
  · change ‖χ.χ (dep q) • A q‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (χ.bound _) (hB q hq hqU) (norm_nonneg _) hc₀
  · have hq' : dep q ∉ tsupport χ.χ := fun h' ↦ hqU (χ.start_lt.trans (χ.support h'))
    rw [(windowFrame_eventually_zero (out) A hq').self_of_nhds, norm_zero]
    exact mul_nonneg hc₀ m.Mb_nonneg

/-- The tail frame of `C` carries the polygon traces into the end planes. -/
theorem tailFrame_C_maps (b : Bool) (s : ℝ) (hs : (s, if b then 1 else 0) ∈ endHalfStrip (out)) :
    MapsTo (windowFrame (out) χ.χ m.C (s, if b then 1 else 0))
      (F (m.side b) ((e) (s, if b then 1 else 0))) (m.c.planes b s) := by
  intro v hv
  rw [SetLike.mem_coe, windowFrame_apply]
  by_cases h0 : χ.χ (signedStripTailLength (out) (s, if b then 1 else 0)) = 0
  · rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · have hd : m.start < signedStripTailLength (out) (s, if b then 1 else 0) :=
      χ.start_lt.trans (χ.support (subset_tsupport _ h0))
    exact Submodule.smul_mem _ _ ((m.trace b s hs hd v).2 hv)

/-- The tail frame of `Ci` carries the end planes into the polygon traces. -/
theorem tailFrame_Ci_maps (b : Bool) (s : ℝ) (hs : (s, if b then 1 else 0) ∈ endHalfStrip (out)) :
    MapsTo (windowFrame (out) χ.χ m.Ci (s, if b then 1 else 0))
      (m.c.planes b s) (F (m.side b) ((e) (s, if b then 1 else 0))) := by
  intro v hv
  rw [SetLike.mem_coe, windowFrame_apply]
  by_cases h0 : χ.χ (signedStripTailLength (out) (s, if b then 1 else 0)) = 0
  · rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · have hd : m.start < signedStripTailLength (out) (s, if b then 1 else 0) :=
      χ.start_lt.trans (χ.support (subset_tsupport _ h0))
    have hdeep : (s, if b then (1 : ℝ) else 0) ∈ endDeep (out) m.start := ⟨hd, hs.2⟩
    refine Submodule.smul_mem _ _ ((m.trace b s hs hd (m.Ci _ v)).1 ?_)
    rw [(m.C_inv _ hdeep v).2]
    exact hv

theorem tailFrame_zero (A : Point → V →L[ℝ] V) :
    ∀ q ∈ closedStrip, signedEndLength i q ≤ χ.a → windowFrame (out) χ.χ A q = 0 := by
  intro q _ hq
  rw [signedEndLength_eq_signedStripTailLength] at hq
  have h0 : χ.χ (signedStripTailLength (out) q) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' ↦ (not_lt.2 hq) (χ.support h')
  rw [windowFrame, h0, zero_smul]

theorem chartCoordinate_continuousOn_endImage : ContinuousOn (Γ) (Env) := fun _ hz ↦
  (R.chartCoordinate_contDiffAt i
    (DiscBoundaryExpansion.openDisc_subset_surface d
      (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt

theorem chartCoordinate_endChart (hEnd : EqOn (e) (R.chart i).toFun (endHalfStrip (out)))
    {q : Point} (hq : q ∈ endInterior i) : (Γ) ((e) q) = q := by
  rw [hEnd (interior_subset (show q ∈ interior (endHalfStrip (out)) from hq))]
  exact R.chartCoordinate_chart i
    (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength i).1 hq).2)

include m hS hC χ in
/-- **`a₁₄` on one end, sources**: read by the frame `χ(dep) • C`. -/
@[expose] def endReadX : PolygonW1p S d F 4 →L[ℝ] StripW1p δ m.c.planes 4 :=
  readEndW1p K i hS hC 4 F m.c.planes (windowFrame (out) χ.χ m.C)
    (tailFrame_spec m χ m.C m.C_smooth (endFrame_bound_C m)).1
    (Classical.choose (tailFrame_spec m χ m.C m.C_smooth (endFrame_bound_C m)).2.1)
    (Classical.choose_spec (tailFrame_spec m χ m.C m.C_smooth (endFrame_bound_C m)).2.1).2
    χ.pos (tailFrame_zero m χ m.C) m.side m.side_mem (tailFrame_C_maps m χ)

include m hS hC χ in
/-- **`b₄₁` on one end, sources**: write by the frame `χ(dep) • Ci` through the inverse chart. -/
@[expose] def endWriteX : StripW1p δ m.c.planes 4 →L[ℝ] PolygonW1p S d F 4 :=
  writeEndW1p K R i m.end_eq hS hC 4 F m.c.planes (windowFrame (out) χ.χ m.Ci)
    (tailFrame_spec m χ m.Ci m.Ci_smooth (endFrame_bound_Ci m)).1
    (Classical.choose (tailFrame_spec m χ m.Ci m.Ci_smooth (endFrame_bound_Ci m)).2.1)
    (Classical.choose_spec (tailFrame_spec m χ m.Ci m.Ci_smooth (endFrame_bound_Ci m)).2.1).2
    χ.pos (tailFrame_zero m χ m.Ci) m.side m.side_mem (tailFrame_Ci_maps m χ)

include m hS hC χ in
/-- **`a₁₄` on one end, targets**: read by the LITERAL target frame `χ(dep) • T`. -/
@[expose] def endReadY : PolygonLp (V := V) S 4 →L[ℝ] StripLp (E := V) 4 :=
  (Lp.operatorMultiplication (4 : ℝ≥0∞)
    ((memLp_top_tailFrame m χ m.T m.T_smooth (endFrame_bound_T m)).toLp _)).comp
    (readEndLp K hS hC i 4)

include m hS hC χ in
/-- **`b₄₁` on one end, targets**: write by the LITERAL target frame `χ(dep) • Ti`. -/
@[expose] def endWriteY : StripLp (E := V) 4 →L[ℝ] PolygonLp (V := V) S 4 :=
  (writeEndLp K hS hC i 4 (Γ) (chartCoordinate_continuousOn_endImage (K := K) (R := R) (i := i))
    (fun _ hq ↦ chartCoordinate_endChart m.end_eq hq)).comp
    (Lp.operatorMultiplication (4 : ℝ≥0∞)
      ((memLp_top_tailFrame m χ m.Ti m.Ti_smooth (endFrame_bound_Ti m)).toLp _))

theorem endReadX_ae (v : PolygonW1p S d F 4) :
    ((endReadX m hS hC χ v).val : Point → V × V × V) =ᵐ[μ] (endInterior i).indicator
      (fun q ↦ stripFibreJetField (windowFrame (out) χ.χ m.C) q (v.val ((e) q))) :=
  (readEndW1p_ae K i hS hC 4 F m.c.planes _ _ _ _ χ.pos (tailFrame_zero m χ m.C) m.side m.side_mem
    (tailFrame_C_maps m χ) v).trans (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]))

theorem endWriteX_ae (w : StripW1p δ m.c.planes 4) :
    ((endWriteX m hS hC χ w).val : ℂ → V × V × V) =ᵐ[S.measure] (Env).indicator
      (fun z ↦ stripFibreJetField (windowFrame (out) χ.χ m.Ci) ((Γ) z) (w.val ((Γ) z))) :=
  (writeEndW1p_ae K R i m.end_eq hS hC 4 F m.c.planes _ _ _ _ χ.pos (tailFrame_zero m χ m.Ci) m.side
    m.side_mem (tailFrame_Ci_maps m χ) w).trans
    (EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]))

theorem endReadY_ae (y : PolygonLp (V := V) S 4) :
    (endReadY m hS hC χ y : Point → V) =ᵐ[μ] (endInterior i).indicator
      (fun q ↦ windowFrame (out) χ.χ m.T q (y ((e) q))) := by
  have hTA := memLp_top_tailFrame m χ m.T m.T_smooth (endFrame_bound_T m)
  filter_upwards [Lp.operatorMultiplication_ae (hTA.toLp _) (readEndLp K hS hC i 4 y),
    hTA.coeFn_toLp, readEndLp_ae K hS hC i 4 y] with q h1 h2 h3
  change Lp.operatorMultiplication (4 : ℝ≥0∞) (hTA.toLp _) (readEndLp K hS hC i 4 y) q = _
  rw [h1, h2, h3]
  by_cases hq : q ∈ endInterior i
  · rw [indicator_of_mem hq, indicator_of_mem hq]
  · rw [indicator_of_notMem hq, indicator_of_notMem hq, map_zero]

theorem endWriteY_ae (y : StripLp (E := V) 4) :
    (endWriteY m hS hC χ y : ℂ → V) =ᵐ[S.measure] (Env).indicator
      (fun z ↦ windowFrame (out) χ.χ m.Ti ((Γ) z) (y ((Γ) z))) := by
  have hTB := memLp_top_tailFrame m χ m.Ti m.Ti_smooth (endFrame_bound_Ti m)
  have hstrip : ∀ᵐ q ∂μ, Lp.operatorMultiplication (4 : ℝ≥0∞) (hTB.toLp _) y q =
      windowFrame (out) χ.χ m.Ti q (y q) := by
    filter_upwards [Lp.operatorMultiplication_ae (hTB.toLp _) y, hTB.coeFn_toLp] with q h1 h2
    rw [h1, h2]
  filter_upwards [writeEndLp_ae K hS hC i 4 (Γ) (chartCoordinate_continuousOn_endImage (K := K)
      (R := R) (i := i)) (fun _ hq ↦ chartCoordinate_endChart m.end_eq hq)
      (Lp.operatorMultiplication (4 : ℝ≥0∞) (hTB.toLp _) y),
    Centre.ae_endImage_of_ae_strip K R i hS hC m.end_eq hstrip] with z h1 h2
  change writeEndLp K hS hC i 4 (Γ) (chartCoordinate_continuousOn_endImage (K := K) (R := R) (i := i))
    (fun _ hq ↦ chartCoordinate_endChart m.end_eq hq)
    (Lp.operatorMultiplication (4 : ℝ≥0∞) (hTB.toLp _) y) z = _
  rw [h1]
  by_cases hz : z ∈ Env
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    exact (h2 hz).2.2
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

end Generic

end JainFirst.Unconditional.Polygon.Caps.Excision
