module

public import JainFirst.Unconditional.Polygon.Centre.EndJets
public import JainFirst.Native.StripAnalysis.JetOperator

/-!
# One end model of a polygon operator from an exact deep-end identity (package C2)

`exists_polygonEndModel`: for one end `i` of the polygon completion, an operator
`D : W¹ᵖ_δ(polygon) → Lᵖ(polygon)` that acts almost everywhere by a pointwise jet row
`row z (x.val z)`, smooth deep frames `C, Ci, T, Ti` as in `Centre/EndMaps.lean`, and an invertible
strip model `stripJetOperator δ Q 4 model` with the **exact deep identity**

  `model q (stripFibreJetField C q j) = T q (row (e q) j)` (a.e. on the deep collar),

give the end input of `graphPolygon_isFredholm_of_endModels` at every cutoff `> start + 1`: an
isomorphism `eEnd`, read and write maps whose two commutators with `D` are compact (they are
value errors supported where the cutoffs change: `isCompactOperator_endWeightedValueRead_mul`,
`isCompactOperator_stripGrowingValue_mul_of_boundedSupport`), and the exact composition identities.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

section Insert

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The jet with zero value slot and the two given derivative slots. -/
@[expose] def derivSlots (β₁ β₂ : V →L[ℝ] W) : V →L[ℝ] W × W × W :=
  ((ContinuousLinearMap.inr ℝ W (W × W)).comp (ContinuousLinearMap.inl ℝ W W)).comp β₁ +
    ((ContinuousLinearMap.inr ℝ W (W × W)).comp (ContinuousLinearMap.inr ℝ W W)).comp β₂

theorem derivSlots_apply (β₁ β₂ : V →L[ℝ] W) (w : V) :
    derivSlots β₁ β₂ w = (0, β₁ w, β₂ w) := by
  simp [derivSlots]

theorem norm_derivSlots_le (β₁ β₂ : V →L[ℝ] W) : ‖derivSlots β₁ β₂‖ ≤ ‖β₁‖ + ‖β₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [derivSlots_apply, add_mul]
  refine norm_prod_le_iff.2 ⟨by simp only [norm_zero]; positivity, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (β₁.le_opNorm w).trans (le_add_of_nonneg_right (by positivity))
  · exact (β₂.le_opNorm w).trans (le_add_of_nonneg_left (by positivity))

theorem norm_derivSlot₁_le (w : W) :
    ‖((ContinuousLinearMap.inr ℝ W (W × W)).comp (ContinuousLinearMap.inl ℝ W W)) w‖ ≤ ‖w‖ := by
  simp

theorem norm_derivSlot₂_le (w : W) :
    ‖((ContinuousLinearMap.inr ℝ W (W × W)).comp (ContinuousLinearMap.inr ℝ W W)) w‖ ≤ ‖w‖ := by
  simp

end Insert

/-- Bound of a cutoff derivative times a frame bounded on the deep collar. -/
theorem norm_cutoffDeriv_smul_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (out : Bool) {start R : ℝ} (hR : start < R)
    (A : Point → V →L[ℝ] V) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ q ∈ openStrip, start < signedStripTailLength out q → ‖A q‖ ≤ M)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ q, ‖fderiv ℝ (stripTailModelCutoff out R) q‖ ≤ K)
    (v : Point) (hv : ‖v‖ ≤ 1) {q : Point} (hq : q ∈ openStrip) :
    ‖fderiv ℝ (stripTailModelCutoff out R) q v • A q‖ ≤ K * M := by
  by_cases hd : start < signedStripTailLength out q
  · rw [norm_smul]
    have h1 : ‖fderiv ℝ (stripTailModelCutoff out R) q v‖ ≤ K :=
      ((fderiv ℝ (stripTailModelCutoff out R) q).le_opNorm v).trans
        ((mul_le_mul (hK q) hv (norm_nonneg _) hK0).trans_eq (mul_one K))
    exact mul_le_mul h1 (hA q hq hd) (norm_nonneg _) hK0
  · rw [fderiv_stripTailModelCutoff_eq_zero out R
      (Or.inl (lt_of_le_of_lt (le_of_not_gt hd) hR))]
    simp only [zero_apply, zero_smul, norm_zero]
    positivity

theorem closedStrip_mem_nhds {q : Point} (hq : q ∈ openStrip) : closedStrip ∈ 𝓝 q :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ h ↦ Ioo_subset_Icc_self h)

theorem endDeep_mem_nhds {out : Bool} {start : ℝ} {q : Point} (hq : q ∈ openStrip)
    (hd : start < signedStripTailLength out q) : endDeep out start ∈ 𝓝 q :=
  inter_mem ((isOpen_lt continuous_const
    (contDiff_signedStripTailLength out).continuous).mem_nhds hd) (closedStrip_mem_nhds hq)

/-- Outside the window `|q.1| ≤ R + 1` the depth is either below `R` or beyond `R + 1`. -/
theorem signedStripTailLength_out_of_window (out : Bool) {R : ℝ} (hR : 0 ≤ R) {q : Point}
    (hq : R + 1 < |q.1|) :
    signedStripTailLength out q < R ∨ R + 1 < signedStripTailLength out q := by
  rcases lt_abs.1 hq with h | h <;> cases out <;>
    simp only [signedStripTailLength, Bool.false_eq_true, ite_false, ite_true] <;>
    first | (left; linarith) | (right; linarith)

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

variable (hS : S.Valid d) (hC : CylindricalOnEnds K S δ)

include hS hC in
/-- A statement holding almost everywhere on the polygon holds at `e q` for almost every `q` of
the open end. -/
theorem ae_endInterior_of_ae_polygon {P : ℂ → Prop} (h : ∀ᵐ z ∂S.measure, P z) :
    ∀ᵐ q ∂μ, q ∈ endInterior i → P ((e) q) := by
  have hMP := measurePreserving_endMeasurableMap K hS hC i
  have hOpen : IsOpen (endInterior i) := isOpen_interior
  have h1 : ∀ᵐ z ∂S.measure.restrict (Env), P z := ae_restrict_of_ae h
  have h2 : ∀ᵐ q ∂(volume : Measure Point).restrict (endInterior i),
      P (endMeasurableMap (K.endChart i) q) :=
    hMP.quasiMeasurePreserving.tendsto_ae.eventually h1
  have h3 : ∀ᵐ q ∂(volume : Measure Point).restrict (endInterior i), P ((e) q) := by
    filter_upwards [h2, ae_restrict_mem hOpen.measurableSet] with q hq hU
    rwa [endMeasurableMap_eq (K.endChart i) hU] at hq
  rw [← restrict_strip_eq i] at h3
  exact (ae_restrict_iff' hOpen.measurableSet).1 h3

variable [FiniteDimensional ℝ V] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (Q : Bool → ℝ → Submodule ℝ V)

include hS hC in
/-- **One end model from an exact deep-end identity.** -/
theorem exists_polygonEndModel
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
    (hδ : 0 ≤ δ)
    (D : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4)
    (row : ℂ → (V × V × V) →L[ℝ] V)
    (hD : ∀ x : PolygonW1p S d F 4, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ row z (x.val z))
    (model : Lp ((V × V × V) →L[ℝ] V) ∞ μ)
    (hModel : (stripJetOperator δ Q 4 model).IsInvertible)
    (hId : ∀ᵐ q ∂μ, start < signedStripTailLength (out) q → ∀ j,
      model q (stripFibreJetField C q j) = T q (row ((e) q) j))
    {cutoff : ℝ} (hcut : start + 1 < cutoff) :
    ∃ (eEnd : StripW1p δ Q 4 ≃L[ℝ] StripLp (E := V) 4)
      (rX : PolygonW1p S d F 4 →L[ℝ] StripW1p δ Q 4)
      (wX : StripW1p δ Q 4 →L[ℝ] PolygonW1p S d F 4)
      (rY : PolygonLp (V := V) S 4 →L[ℝ] StripLp (E := V) 4)
      (wY : StripLp (E := V) 4 →L[ℝ] PolygonLp (V := V) S 4),
      IsCompactOperator (eEnd.toContinuousLinearMap.comp rX - rY.comp D) ∧
      IsCompactOperator (D.comp wX - wY.comp eEnd.toContinuousLinearMap) ∧
      (∀ v : PolygonW1p S d F 4, (fun z ↦ ((wX (rX v)).val z).1) =ᵐ[S.measure]
        fun z ↦ R.endCutoff cutoff i z • (v.val z).1) ∧
      (∀ y : PolygonLp (V := V) S 4, (wY (rY y) : ℂ → V) =ᵐ[S.measure]
        fun z ↦ R.endCutoff cutoff i z • y z) := by
  obtain ⟨rX, wX, rY, wY, hrX, hwX, hrY, hwY, hEndX, hEndY⟩ :=
    exists_polygonEndMaps K R i hS hC F Q hEnd side hSide hstart C Ci T Ti hCs hCis hTs hTis
      hCinv hTinv hM hBound hTrace hcut
  obtain ⟨eEnd, heEnd⟩ := hModel
  have heApply : ∀ w, eEnd w = stripJetOperator δ Q 4 model w :=
    fun w ↦ congrArg (fun f : StripW1p δ Q 4 →L[ℝ] StripLp (E := V) 4 ↦ f w) heEnd
  have hc0 : start < cutoff := by linarith
  have hc1 : start < cutoff - 1 := by linarith
  have hpos1 : 0 < cutoff - 1 := by linarith
  have hO : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  obtain ⟨Kχ, hKχ, hKχb⟩ := exists_bound_fderiv_stripTailModelCutoff
  have hv₁ : ‖((1, 0) : Point)‖ ≤ 1 := by simp
  have hv₂ : ‖((0, 1) : Point)‖ ≤ 1 := by simp
  have hBC : ∀ q ∈ openStrip, start < signedStripTailLength (out) q → ‖C q‖ ≤ M := by
    intro q hq hq'
    have h := hBound q hq hq'
    linarith [norm_nonneg (fderiv ℝ C q), norm_nonneg (Ci q), norm_nonneg (fderiv ℝ Ci q),
      norm_nonneg (T q), norm_nonneg (Ti q)]
  have hBTi : ∀ q ∈ openStrip, start < signedStripTailLength (out) q → ‖Ti q‖ ≤ M := by
    intro q hq hq'
    have h := hBound q hq hq'
    linarith [norm_nonneg (C q), norm_nonneg (fderiv ℝ C q), norm_nonneg (Ci q),
      norm_nonneg (fderiv ℝ Ci q), norm_nonneg (T q)]
  -- the model coefficient is essentially bounded
  have hmodel := Lp.ae_norm_le_norm_top model
  ------------------------------------------------------------------ first commutator
  let β₁ : Point → V →L[ℝ] V := fun q ↦ fderiv ℝ (χc cutoff) q (1, 0) • C q
  let β₂ : Point → V →L[ℝ] V := fun q ↦ fderiv ℝ (χc cutoff) q (0, 1) • C q
  let a : Point → V →L[ℝ] V := fun q ↦ (model q).comp (derivSlots (β₁ q) (β₂ q))
  have hβ₁ : ContinuousOn β₁ closedStrip := continuousOn_cutoffDeriv_smul (out) hc0 C hCs (1, 0)
  have hβ₂ : ContinuousOn β₂ closedStrip := continuousOn_cutoffDeriv_smul (out) hc0 C hCs (0, 1)
  have hSlots : AEStronglyMeasurable (fun q ↦ derivSlots (β₁ q) (β₂ q)) μ := by
    have hc : ContinuousOn (fun q ↦ derivSlots (β₁ q) (β₂ q)) closedStrip :=
      (continuousOn_const.clm_comp hβ₁).add (continuousOn_const.clm_comp hβ₂)
    exact (hc.mono fun _ h ↦ Ioo_subset_Icc_self h).aestronglyMeasurable hO
  have ham : AEStronglyMeasurable a μ :=
    (ContinuousLinearMap.compL ℝ V (V × V × V) V).continuous₂.comp_aestronglyMeasurable₂
      (Lp.aestronglyMeasurable model) hSlots
  have haBound : ∀ᵐ q ∂μ, ‖a q‖ ≤ ‖model‖ * (Kχ * M + Kχ * M) := by
    filter_upwards [hmodel, ae_restrict_mem hO] with q hq hqO
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hq ((norm_derivSlots_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
        (norm_nonneg _))
    · exact norm_cutoffDeriv_smul_le (out) hc0 C hM hBC hKχ.le (hKχb _ _) _ hv₁ hqO
    · exact norm_cutoffDeriv_smul_le (out) hc0 C hM hBC hKχ.le (hKχb _ _) _ hv₂ hqO
  have haMem : MemLp a ∞ μ := memLp_top_of_bound ham _ haBound
  let aLp := haMem.toLp a
  have hderiv0 : ∀ q, (signedStripTailLength (out) q < cutoff ∨
      cutoff + 1 < signedStripTailLength (out) q) → a q = 0 := by
    intro q hq
    have h0 := fderiv_stripTailModelCutoff_eq_zero (out) cutoff hq
    simp only [a, β₁, β₂, h0, zero_apply, zero_smul]
    ext w
    simp [derivSlots_apply, Prod.mk_zero_zero]
  -- guard cutoff
  have hId0 : ContDiffOn ℝ ∞ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V)
      (endDeep (out) start) := contDiffOn_const
  have hIdB : ∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      ‖(fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ +
        ‖fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ ≤ 1 := by
    intro q _ _
    have h0 : fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q = 0 := fderiv_const_apply _
    have h1 : ‖(0 : Point →L[ℝ] (V →L[ℝ] V))‖ = 0 := ContinuousLinearMap.opNorm_zero
    show ‖ContinuousLinearMap.id ℝ V‖ +
      ‖fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ ≤ 1
    rw [h0, h1, add_zero]
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨hG, ⟨BG, _, hBG⟩, hGzero, hGone⟩ :=
    exists_bounded_stripTailCutoffFrame (out) hc1 (fun _ ↦ ContinuousLinearMap.id ℝ V) hId0
      zero_le_one hIdB
  have hZG : ∀ q ∈ closedStrip, signedEndLength i q ≤ cutoff - 1 →
      (fun q ↦ χc (cutoff - 1) q • ContinuousLinearMap.id ℝ V) q = 0 :=
    fun q _ hq ↦ hGzero q ((signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  have hGuard : ∀ᵐ q ∂μ, ∀ v : V,
      aLp q ((fun q ↦ χc (cutoff - 1) q • ContinuousLinearMap.id ℝ V) q v) = aLp q v := by
    filter_upwards [haMem.coeFn_toLp] with q ha v
    rw [ha]
    by_cases hq : cutoff ≤ signedStripTailLength (out) q
    · rw [show χc (cutoff - 1) q • ContinuousLinearMap.id ℝ V = ContinuousLinearMap.id ℝ V from
        hGone q (by linarith), ContinuousLinearMap.id_apply]
    · rw [hderiv0 q (Or.inl (lt_of_not_ge hq)), zero_apply, zero_apply]
  have hZero : ∀ᵐ q ∂μ, cutoff + 1 < |q.1| → aLp q = 0 := by
    filter_upwards [haMem.coeFn_toLp] with q ha hq
    rw [ha]
    exact hderiv0 q (signedStripTailLength_out_of_window (out) (by linarith) hq)
  have hCompact1 := isCompactOperator_endWeightedValueRead_mul K hS hC i F hδ (p := 4)
    (by norm_num) aLp (cutoff + 1) ‖aLp‖ (norm_nonneg _) (Lp.ae_norm_le_norm_top aLp)
    hZero _ hG BG hBG hpos1 hZG side hSide hGuard
  have hDx : ∀ x : PolygonW1p S d F 4, ∀ᵐ q ∂μ, q ∈ endInterior i →
      (D x : ℂ → V) ((e) q) = row ((e) q) (x.val ((e) q)) :=
    fun x ↦ ae_endInterior_of_ae_polygon K i hS hC (hD x)
  have heq1 : eEnd.toContinuousLinearMap.comp rX - rY.comp D =
      (Lp.operatorMultiplication 4 aLp).comp (endWeightedValueRead K hS hC i F 4) := by
    ext1 x
    show eEnd (rX x) - rY (D x) =
      Lp.operatorMultiplication 4 aLp (endWeightedValueRead K hS hC i F 4 x)
    rw [heApply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (stripJetOperator δ Q 4 model (rX x)) (rY (D x)),
      stripJetOperator_ae δ Q 4 model (rX x), hrX x, hrY (D x), hDx x,
      Lp.operatorMultiplication_ae aLp (endWeightedValueRead K hS hC i F 4 x), haMem.coeFn_toLp,
      endWeightedValueRead_ae K hS hC i F 4 x, hId, ae_restrict_mem hO]
      with q hsub hop hrx hry hdx hmul ha hval hid hqO
    rw [hsub, Pi.sub_apply, hop, hrx, hry, hmul, ha, hval]
    by_cases hU : q ∈ endInterior i
    · rw [indicator_of_mem hU, indicator_of_mem hU, indicator_of_mem hU, hdx hU]
      by_cases hd : start < signedStripTailLength (out) q
      · have hCd : DifferentiableAt ℝ C q :=
          (hCs.contDiffAt (endDeep_mem_nhds hqO hd)).differentiableAt (by simp)
        have hχd : DifferentiableAt ℝ (χc cutoff) q :=
          (contDiff_stripTailModelCutoff _ _).differentiable (by simp) q
        rw [stripFibreJetField_scalar_cutoff (χc cutoff) C hχd hCd, map_add, map_smul, hid hd]
        simp only [a, β₁, β₂, ContinuousLinearMap.comp_apply, derivSlots_apply, smul_apply]
        abel
      · have hlt : signedStripTailLength (out) q < cutoff :=
          lt_of_le_of_lt (le_of_not_gt hd) hc0
        have hEv : (fun q ↦ χc cutoff q • C q) =ᶠ[𝓝 q] fun _ ↦ (0 : V →L[ℝ] V) := by
          filter_upwards [stripTailModelCutoff_eventually_zero (out) cutoff hlt] with q' hq'
          rw [hq', zero_smul]
        rw [stripFibreJetField_congr hEv, stripFibreJetField_const, hderiv0 q (Or.inl hlt),
          stripTailModelCutoff_eq_zero _ _ hlt.le]
        simp [Prod.mk_zero_zero]
    · rw [indicator_of_notMem hU, indicator_of_notMem hU, indicator_of_notMem hU]
      simp
  ------------------------------------------------------------------ second commutator
  let γ₁ : Point → V →L[ℝ] V := fun q ↦ fderiv ℝ (χc (cutoff - 1)) q (1, 0) • Ti q
  let γ₂ : Point → V →L[ℝ] V := fun q ↦ fderiv ℝ (χc (cutoff - 1)) q (0, 1) • Ti q
  let ι₁ : V →L[ℝ] V × V × V :=
    (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let ι₂ : V →L[ℝ] V × V × V :=
    (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  have hι₁ : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]; exact norm_derivSlot₁_le w
  have hι₂ : ‖ι₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]; exact norm_derivSlot₂_le w
  let b : Point → V →L[ℝ] V :=
    fun q ↦ (γ₁ q).comp ((model q).comp ι₁) + (γ₂ q).comp ((model q).comp ι₂)
  have hγ₁ : ContinuousOn γ₁ closedStrip :=
    continuousOn_cutoffDeriv_smul (out) hc1 Ti hTis (1, 0)
  have hγ₂ : ContinuousOn γ₂ closedStrip :=
    continuousOn_cutoffDeriv_smul (out) hc1 Ti hTis (0, 1)
  have hγm₁ : AEStronglyMeasurable γ₁ μ :=
    (hγ₁.mono fun _ h ↦ Ioo_subset_Icc_self h).aestronglyMeasurable hO
  have hγm₂ : AEStronglyMeasurable γ₂ μ :=
    (hγ₂.mono fun _ h ↦ Ioo_subset_Icc_self h).aestronglyMeasurable hO
  have hmι₁ : AEStronglyMeasurable (fun q ↦ (model q).comp ι₁) μ :=
    (ContinuousLinearMap.compL ℝ V (V × V × V) V).continuous₂.comp_aestronglyMeasurable₂
      (Lp.aestronglyMeasurable model) aestronglyMeasurable_const
  have hmι₂ : AEStronglyMeasurable (fun q ↦ (model q).comp ι₂) μ :=
    (ContinuousLinearMap.compL ℝ V (V × V × V) V).continuous₂.comp_aestronglyMeasurable₂
      (Lp.aestronglyMeasurable model) aestronglyMeasurable_const
  have hbm : AEStronglyMeasurable b μ :=
    ((ContinuousLinearMap.compL ℝ V V V).continuous₂.comp_aestronglyMeasurable₂ hγm₁ hmι₁).add
      ((ContinuousLinearMap.compL ℝ V V V).continuous₂.comp_aestronglyMeasurable₂ hγm₂ hmι₂)
  have hbBound : ∀ᵐ q ∂μ, ‖b q‖ ≤ Kχ * M * ‖model‖ + Kχ * M * ‖model‖ := by
    filter_upwards [hmodel, ae_restrict_mem hO] with q hq hqO
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (norm_cutoffDeriv_smul_le (out) hc1 Ti hM hBTi hKχ.le (hKχb _ _) _ hv₁ hqO) ?_
        (norm_nonneg _) (by positivity))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hι₁).trans hq)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (norm_cutoffDeriv_smul_le (out) hc1 Ti hM hBTi hKχ.le (hKχb _ _) _ hv₂ hqO) ?_
        (norm_nonneg _) (by positivity))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hι₂).trans hq)
  have hbMem : MemLp b ∞ μ := memLp_top_of_bound hbm _ hbBound
  let bLp := hbMem.toLp b
  have hbderiv0 : ∀ q, (signedStripTailLength (out) q < cutoff - 1 ∨
      cutoff - 1 + 1 < signedStripTailLength (out) q) → b q = 0 := by
    intro q hq
    have h0 := fderiv_stripTailModelCutoff_eq_zero (out) (cutoff - 1) hq
    simp only [b, γ₁, γ₂, h0, zero_apply, zero_smul, ContinuousLinearMap.zero_comp, add_zero]
  have hbZero : ∀ᵐ q ∂μ, cutoff < |q.1| → bLp q = 0 := by
    filter_upwards [hbMem.coeFn_toLp] with q hb hq
    rw [hb]
    exact hbderiv0 q (signedStripTailLength_out_of_window (out) (by linarith)
      (show cutoff - 1 + 1 < |q.1| by linarith))
  have hΓ : ContinuousOn (Γ) (Env) := fun z hz ↦
    (R.chartCoordinate_contDiffAt i
      (DiscBoundaryExpansion.openDisc_subset_surface d
        (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ endInterior i, (Γ) ((e) q) = q := by
    intro q hq
    rw [hEnd (interior_subset (show q ∈ interior (endHalfStrip (out)) from hq))]
    exact R.chartCoordinate_chart i
      (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength i).1 hq).2)
  have hCompact2 := (isCompactOperator_stripGrowingValue_mul_of_boundedSupport δ hδ Q (p := 4)
    (by norm_num) bLp cutoff ‖bLp‖ (norm_nonneg _) (Lp.ae_norm_le_norm_top bLp) hbZero).clm_comp
      (writeEndLp K hS hC i 4 (Γ) hΓ hInv)
  have heq2 : D.comp wX - wY.comp eEnd.toContinuousLinearMap =
      (writeEndLp K hS hC i 4 (Γ) hΓ hInv).comp
        ((Lp.operatorMultiplication 4 bLp).comp (stripGrowingValueL δ Q 4)) := by
    ext1 w
    show D (wX w) - wY (eEnd w) = writeEndLp K hS hC i 4 (Γ) hΓ hInv
      (Lp.operatorMultiplication 4 bLp (stripGrowingValueL δ Q 4 w))
    rw [heApply]
    apply Lp.ext
    have hstrip : ∀ᵐ q ∂μ, (stripJetOperator δ Q 4 model w : Point → V) q = model q (w.val q) ∧
        (Lp.operatorMultiplication 4 bLp (stripGrowingValueL δ Q 4 w) : Point → V) q =
          b q ((w.val q).1) ∧
        (start < signedStripTailLength (out) q → ∀ j,
          model q (stripFibreJetField C q j) = T q (row ((e) q) j)) ∧ q ∈ openStrip := by
      filter_upwards [stripJetOperator_ae δ Q 4 model w,
        Lp.operatorMultiplication_ae bLp (stripGrowingValueL δ Q 4 w), hbMem.coeFn_toLp,
        stripGrowingValueL_ae δ Q 4 w, hId, ae_restrict_mem hO] with q h1 h2 h3 h4 h5 h6
      exact ⟨h1, by rw [h2, h3, h4], h5, h6⟩
    filter_upwards [Lp.coeFn_sub (D (wX w)) (wY (stripJetOperator δ Q 4 model w)), hD (wX w),
      hwX w, hwY (stripJetOperator δ Q 4 model w),
      writeEndLp_ae K hS hC i 4 (Γ) hΓ hInv
        (Lp.operatorMultiplication 4 bLp (stripGrowingValueL δ Q 4 w)),
      ae_endImage_of_ae_strip K R i hS hC hEnd hstrip] with z hsub hdz hwx hwy hwl htr
    rw [hsub, Pi.sub_apply, hdz, hwx, hwy, hwl]
    by_cases hzE : z ∈ Env
    · obtain ⟨hU, hback, hop, hmul, hid, hqO⟩ := htr hzE
      rw [indicator_of_mem hzE, indicator_of_mem hzE, indicator_of_mem hzE, hop, hmul]
      by_cases hd : start < signedStripTailLength (out) ((Γ) z)
      · have hdeep : (Γ) z ∈ endDeep (out) start := ⟨hd, Ioo_subset_Icc_self hqO⟩
        have hN := endDeep_mem_nhds hqO hd
        have hCd : DifferentiableAt ℝ C ((Γ) z) :=
          (hCs.contDiffAt hN).differentiableAt (by simp)
        have hCid : DifferentiableAt ℝ Ci ((Γ) z) :=
          (hCis.contDiffAt hN).differentiableAt (by simp)
        have hχd : DifferentiableAt ℝ (χc (cutoff - 1)) ((Γ) z) :=
          (contDiff_stripTailModelCutoff _ _).differentiable (by simp) _
        have hBd : DifferentiableAt ℝ (fun q ↦ χc (cutoff - 1) q • Ci q) ((Γ) z) :=
          hχd.smul hCid
        have hrow : ∀ η, row z η = Ti ((Γ) z) (model ((Γ) z) (stripFibreJetField C ((Γ) z) η)) := by
          intro η
          rw [hid hd η, hback, hTinv _ hdeep]
        have hCB : (fun q ↦ (C q).comp (χc (cutoff - 1) q • Ci q)) =ᶠ[𝓝 ((Γ) z)]
            fun q ↦ χc (cutoff - 1) q • ContinuousLinearMap.id ℝ V := by
          filter_upwards [hN] with q' hq'
          ext v
          simp [(hCinv q' hq' v).2]
        rw [hrow, stripFibreJetField_comp C _ hCd hBd, stripFibreJetField_congr hCB,
          stripFibreJetField_scalar_cutoff _ (fun _ ↦ ContinuousLinearMap.id ℝ V) hχd
            (differentiableAt_const _), stripFibreJetField_const]
        have hj : ((ContinuousLinearMap.id ℝ V) (w.val ((Γ) z)).1,
            (ContinuousLinearMap.id ℝ V) (w.val ((Γ) z)).2.1,
            (ContinuousLinearMap.id ℝ V) (w.val ((Γ) z)).2.2) = w.val ((Γ) z) := by simp
        have hsplit : ((0 : V), fderiv ℝ (χc (cutoff - 1)) ((Γ) z) (1, 0) •
              (ContinuousLinearMap.id ℝ V) (w.val ((Γ) z)).1,
            fderiv ℝ (χc (cutoff - 1)) ((Γ) z) (0, 1) •
              (ContinuousLinearMap.id ℝ V) (w.val ((Γ) z)).1) =
            fderiv ℝ (χc (cutoff - 1)) ((Γ) z) (1, 0) • ι₁ (w.val ((Γ) z)).1 +
              fderiv ℝ (χc (cutoff - 1)) ((Γ) z) (0, 1) • ι₂ (w.val ((Γ) z)).1 := by
          simp [ι₁, ι₂]
        rw [hj, hsplit]
        simp only [b, γ₁, γ₂, map_add, map_smul, add_apply, ContinuousLinearMap.comp_apply,
          smul_apply]
        abel
      · have hlt : signedStripTailLength (out) ((Γ) z) < cutoff - 1 :=
          lt_of_le_of_lt (le_of_not_gt hd) hc1
        have hEv : (fun q ↦ χc (cutoff - 1) q • Ci q) =ᶠ[𝓝 ((Γ) z)]
            fun _ ↦ (0 : V →L[ℝ] V) := by
          filter_upwards [stripTailModelCutoff_eventually_zero (out) (cutoff - 1) hlt] with q' hq'
          rw [hq', zero_smul]
        rw [stripFibreJetField_congr hEv, stripFibreJetField_const, hbderiv0 _ (Or.inl hlt),
          stripTailModelCutoff_eq_zero _ _ hlt.le]
        simp [Prod.mk_zero_zero]
    · rw [indicator_of_notMem hzE, indicator_of_notMem hzE, indicator_of_notMem hzE]
      simp
  refine ⟨eEnd, rX, wX, rY, wY, ?_, ?_, hEndX, hEndY⟩
  · rw [heq1]
    exact hCompact1
  · rw [heq2]
    exact hCompact2

end JainFirst.Unconditional.Polygon.Centre
