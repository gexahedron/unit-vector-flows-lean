module

public import JainFirst.Unconditional.Polygon.Caps.NeckMaps
public import JainFirst.Unconditional.Polygon.Caps.CapOperator
public import JainFirst.Unconditional.Polygon.Centre.EndCommutators
public import JainFirst.NativeInterface.PolygonEndCompactValue
public import JainFirst.Native.StripAnalysis.StripScalarCutoffJet
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Conjugacy of the cap and polygon operators on the neck (Seidel (11.9), §11c)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c: in the excision proof of (11.9) the
operators of the two pieces agree on the neck, so the transplant maps intertwine them up to terms
containing a derivative of the cutoff; these are of order zero and supported in a compact part of the
neck, hence compact (Rellich). Here the polygon operator is any `D` acting by a jet row `row'` whose deep
identity holds in the end frames with the LITERAL target frame `T` of the end model,
`sym' q (stripFibreJetField C q j) = T q (row' (e q) j)`, and whose symbol on the neck is the constant
cap symbol `(a, b, c) ↦ b + J c`; the cap operator is `capOperator J`, and `ρ` is compatible with the cap
symbol up to the sign `ε` (`capSymbol J ∘ ρ = ε • capSymbol J`). No relation between `T` and `J ∘ C` is
assumed: the conjugacy reads `T` from the deep identity.

* `neckValueCoeff`: the value coefficient `∂_s χ̃ • A + J ∘ (∂_t χ̃ • A)` produced by the cutoff;
* `exists_compact_neckValue`: on the polygon completion, every value multiplier supported in the
  compact neck window is compact (through the end read and the weighted strip Rellich lemma);
* `CapNeck.toCap_commutator_ae` / `toCap_commutator_isCompact`:
  `capOperator ∘ toCapX − toCapY ε ∘ D = U.indicator (ε • neckValueCoeff χ J C (Γ z) (x z).1)`, compact;
* `CapNeck.toPoly_commutator_ae` / `toPoly_commutator_isCompact`:
  `D ∘ toPolyX − toPolyY ε ∘ capOperator = U.indicator (Ti (neckValueCoeff χ J 1 (Γ z) (η z).1))`,
  compact (through a plateau cutoff `exists_plateau`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.NativeInterface.PolygonBodyLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

section Coeff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The value coefficient of a cutoff commutator**: `∂_s χ̃ • A q + J ∘ (∂_t χ̃ • A q)`, with
`χ̃ q = χ (depth q)`. -/
@[expose] def neckValueCoeff (out : Bool) (χ : ℝ → ℝ) (J : V →L[ℝ] V) (A : Point → V →L[ℝ] V)
    (q : Point) : V →L[ℝ] V :=
  fderiv ℝ (fun q ↦ χ (signedStripTailLength out q)) q (1, 0) • A q +
    J.comp (fderiv ℝ (fun q ↦ χ (signedStripTailLength out q)) q (0, 1) • A q)

theorem neckValueCoeff_apply (out : Bool) (χ : ℝ → ℝ) (J : V →L[ℝ] V) (A : Point → V →L[ℝ] V)
    (q : Point) (v : V) :
    neckValueCoeff out χ J A q v =
      fderiv ℝ (fun q ↦ χ (signedStripTailLength out q)) q (1, 0) • A q v +
        J (fderiv ℝ (fun q ↦ χ (signedStripTailLength out q)) q (0, 1) • A q v) := rfl

theorem neckValueCoeff_eq_zero (out : Bool) {χ : ℝ → ℝ} (J : V →L[ℝ] V) (A : Point → V →L[ℝ] V)
    {q : Point} (hq : signedStripTailLength out q ∉ tsupport χ) : neckValueCoeff out χ J A q = 0 := by
  have h0 : (fun q ↦ χ (signedStripTailLength out q)) =ᶠ[𝓝 q] fun _ ↦ 0 := by
    filter_upwards [(contDiff_signedStripTailLength out).continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hd : fderiv ℝ (fun q ↦ χ (signedStripTailLength out q)) q = 0 := by
    rw [h0.fderiv_eq]
    exact fderiv_const_apply 0
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [neckValueCoeff_apply, hd]
  simp

/-- The value coefficient is continuous on the closed window of a frame continuous there. -/
theorem continuousOn_neckValueCoeff (out : Bool) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (J : V →L[ℝ] V) {A : Point → V →L[ℝ] V} {s : Set Point} (hA : ContinuousOn A s) :
    ContinuousOn (neckValueCoeff out χ J A) s := by
  have hd : Continuous (fderiv ℝ (fun q ↦ χ (signedStripTailLength out q))) :=
    (hχ.comp (contDiff_signedStripTailLength out)).continuous_fderiv (by simp)
  exact ((hd.clm_apply continuous_const).continuousOn.smul hA).add
    (continuousOn_const.clm_comp ((hd.clm_apply continuous_const).continuousOn.smul hA))

/-- The polygon end tail symbol is the cap symbol. -/
theorem stripTailConstantSymbol_eq_capSymbol (J : V →L[ℝ] V) :
    stripTailConstantSymbol J = capSymbol J := by
  refine ContinuousLinearMap.ext fun j ↦ ?_
  rw [stripTailConstantSymbol_apply, capSymbol_apply]

/-- **A plateau cutoff** equal to one on the support of `χ`, with support in the same window. -/
theorem exists_plateau {a b : ℝ} {χ : ℝ → ℝ} (hsupp : tsupport χ ⊆ Ioo a b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo a b ∧ ∀ s ∈ tsupport χ, ψ s = 1 := by
  by_cases hne : (tsupport χ).Nonempty
  · have hK : IsCompact (tsupport χ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) (hsupp.trans Ioo_subset_Icc_self)
    set a₁ := sInf (tsupport χ)
    set b₁ := sSup (tsupport χ)
    have ha₁ := hsupp (hK.sInf_mem hne)
    have hb₁ := hsupp (hK.sSup_mem hne)
    set a₀ := (a + a₁) / 2
    set b₀ := (b₁ + b) / 2
    have h₁ : a₀ < a₁ := by simp only [a₀]; linarith [ha₁.1]
    have h₂ : b₁ < b₀ := by simp only [b₀]; linarith [hb₁.2]
    let ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - a₀) / (a₁ - a₀)) *
      Real.smoothTransition ((b₀ - s) / (b₀ - b₁))
    have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    refine ⟨ψ, (hst.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (hst.comp ((contDiff_const.sub contDiff_id).div_const _)), ?_, fun s hs ↦ ?_⟩
    · have hsub : support ψ ⊆ Icc a₀ b₀ := by
        intro s hs
        by_contra hout
        apply hs
        rcases not_and_or.1 hout with h | h
        · have : (s - a₀) / (a₁ - a₀) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (by linarith)
          simp [ψ, Real.smoothTransition.zero_of_nonpos this]
        · have : (b₀ - s) / (b₀ - b₁) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (by linarith)
          simp [ψ, Real.smoothTransition.zero_of_nonpos this]
      refine (closure_minimal hsub isClosed_Icc).trans fun s hs ↦ ⟨?_, ?_⟩
      · simp only [a₀] at hs; linarith [hs.1, ha₁.1]
      · simp only [b₀] at hs; linarith [hs.2, hb₁.2]
    · have hsa : a₁ ≤ s := csInf_le hK.bddBelow hs
      have hsb : s ≤ b₁ := le_csSup hK.bddAbove hs
      have e₁ : 1 ≤ (s - a₀) / (a₁ - a₀) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have e₂ : 1 ≤ (b₀ - s) / (b₀ - b₁) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      simp [ψ, Real.smoothTransition.one_of_one_le e₁, Real.smoothTransition.one_of_one_le e₂]
  · refine ⟨0, contDiff_const, by simp, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

end Coeff

section Compact

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (K : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (R : AffineEndRadii d hn) (i : Fin (n + 1)) (F : Fin (n + 1) → ℂ → Submodule ℝ V)

theorem capNeckRegion_subset_endImage
    (hEnd : EqOn (K.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0))))
    {a b : ℝ} (ha : 0 ≤ a) : capNeckRegion R i a b ⊆ endImage (K.endChart i) := by
  intro z hz
  obtain ⟨-, hpI, hchart, -⟩ := capNeckRegion_spec R i ha hz
  rw [endImage_eq_image]
  exact ⟨_, hpI, (hEnd (interior_subset hpI)).trans hchart⟩

theorem abs_fst_le_of_window (out : Bool) {a b : ℝ} {q : Point}
    (ha : a ≤ signedStripTailLength out q) (hb : signedStripTailLength out q ≤ b) :
    |q.1| ≤ max |a| |b| := by
  cases out
  · simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte] at ha hb
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
      le_max_left (|a|) (|b|), le_max_right (|a|) (|b|)]
  · simp only [signedStripTailLength, ↓reduceIte] at ha hb
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
      le_max_left (|a|) (|b|), le_max_right (|a|) (|b|)]

/-- **Value multipliers on the compact neck window are compact** on the original polygon completion
(Rellich, through the end read: `isCompactOperator_endWeightedValueRead_mul`). -/
theorem exists_compact_neckValue (hS : S.Valid d) (hC : CylindricalOnEnds K S δ) (hδ : 0 ≤ δ)
    (hEnd : EqOn (K.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0))))
    (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      (K.endChart i).toFun (s, if b then 1 else 0) ∈ d.side (side b))
    {a b : ℝ} (ha : 1 < a) (k : Point → V →L[ℝ] V)
    (hk : ContinuousOn k (neckWindow (decide (i = 0)) a b)) :
    ∃ L : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4, IsCompactOperator L ∧
      ∀ x : PolygonW1p S d F 4, (L x : ℂ → V) =ᵐ[S.measure]
        (capNeckRegion R i a b).indicator (fun z ↦ k (R.chartCoordinate i z) (x.val z).1) := by
  set out := decide (i = 0) with hout
  have hdep := (contDiff_signedStripTailLength out).continuous
  set Ws : Set Point := {q | q ∈ openStrip ∧ a < signedStripTailLength out q ∧
    signedStripTailLength out q < b} with hWsdef
  have hWso : IsOpen Ws :=
    (isOpen_Ioo.preimage continuous_snd).inter
      ((isOpen_lt continuous_const hdep).inter (isOpen_lt hdep continuous_const))
  have hWsK : Ws ⊆ neckWindow out a b := fun q hq ↦
    ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩
  have hmem : MemLp (Ws.indicator k) ∞ μ :=
    memLp_top_indicator_of_compact_continuousOn (isCompact_neckWindow out a b) hWso.measurableSet
      hWsK μ hk
  set aLp := hmem.toLp _ with haLp
  have hZero : ∀ᵐ q ∂μ, max |a| |b| < |q.1| → aLp q = 0 := by
    filter_upwards [hmem.coeFn_toLp] with q hq h
    rw [hq, indicator_of_notMem]
    rintro ⟨-, h1, h2⟩
    exact absurd (abs_fst_le_of_window out h1.le h2.le) (not_le.2 h)
  have hId0 : ContDiffOn ℝ ∞ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V)
      ({q | a - 2 < signedStripTailLength out q} ∩ closedStrip) := contDiffOn_const
  have hIdB : ∀ q ∈ openStrip, a - 2 < signedStripTailLength out q →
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
    exists_bounded_stripTailCutoffFrame out (show a - 2 < a - 1 by linarith)
      (fun _ ↦ ContinuousLinearMap.id ℝ V) hId0 zero_le_one hIdB
  have hr : 0 < a - 1 := by linarith
  have hZG : ∀ q ∈ closedStrip, signedEndLength i q ≤ a - 1 →
      (fun q ↦ stripTailModelCutoff out (a - 1) q • ContinuousLinearMap.id ℝ V) q = 0 :=
    fun q _ hq ↦ hGzero q ((signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  have hGuard : ∀ᵐ q ∂μ, ∀ v : V,
      aLp q ((fun q ↦ stripTailModelCutoff out (a - 1) q • ContinuousLinearMap.id ℝ V) q v) =
        aLp q v := by
    filter_upwards [hmem.coeFn_toLp] with q ha' v
    rw [ha']
    by_cases hq : q ∈ Ws
    · rw [show stripTailModelCutoff out (a - 1) q • ContinuousLinearMap.id ℝ V =
        ContinuousLinearMap.id ℝ V from hGone q (by linarith [hq.2.1]),
        ContinuousLinearMap.id_apply]
    · rw [indicator_of_notMem hq, zero_apply, zero_apply]
  have hCompact := isCompactOperator_endWeightedValueRead_mul K hS hC i F hδ (p := 4)
    (by norm_num) aLp (max |a| |b|) ‖aLp‖ (norm_nonneg _) (Lp.ae_norm_le_norm_top aLp)
    hZero _ hG BG hBG hr hZG side hSide hGuard
  have hΓ : ContinuousOn (R.chartCoordinate i) (endImage (K.endChart i)) := fun z hz ↦
    (R.chartCoordinate_contDiffAt i
      (DiscBoundaryExpansion.openDisc_subset_surface d
        (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ endInterior i, R.chartCoordinate i ((K.endChart i).toFun q) = q := by
    intro q hq
    rw [hEnd (interior_subset (show q ∈ interior (endHalfStrip out) from hq))]
    exact R.chartCoordinate_chart i
      (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength i).1 hq).2)
  let W := writeEndLp (V := V) K hS hC i 4 (R.chartCoordinate i) hΓ hInv
  refine ⟨W.comp ((Lp.operatorMultiplication 4 aLp).comp (endWeightedValueRead K hS hC i F 4)),
    hCompact.clm_comp W, fun x ↦ ?_⟩
  have hstrip : ∀ᵐ q ∂μ, (Lp.operatorMultiplication 4 aLp (endWeightedValueRead K hS hC i F 4 x) :
      Point → V) q = Ws.indicator k q ((endInterior i).indicator
        (fun q ↦ (x.val ((K.endChart i).toFun q)).1) q) := by
    filter_upwards [Lp.operatorMultiplication_ae aLp (endWeightedValueRead K hS hC i F 4 x),
      hmem.coeFn_toLp, endWeightedValueRead_ae K hS hC i F 4 x] with q h1 h2 h3
    rw [h1, h2, h3]
  have hsubE := capNeckRegion_subset_endImage K R i hEnd (a := a) (b := b) (by linarith)
  filter_upwards [writeEndLp_ae K hS hC i 4 (R.chartCoordinate i) hΓ hInv
      (Lp.operatorMultiplication 4 aLp (endWeightedValueRead K hS hC i F 4 x)),
    ae_endImage_of_ae_strip K R i hS hC hEnd hstrip] with z hw htr
  change (W (Lp.operatorMultiplication 4 aLp (endWeightedValueRead K hS hC i F 4 x)) : ℂ → V) z = _
  rw [hw]
  by_cases hzE : z ∈ endImage (K.endChart i)
  · obtain ⟨hU, hback, hP⟩ := htr hzE
    rw [indicator_of_mem hzE, hP, indicator_of_mem hU, hback]
    have hzO : z ∈ openDisc := endImage_subset_openDisc (K.endChart i) hzE
    by_cases hzU : z ∈ capNeckRegion R i a b
    · rw [indicator_of_mem hzU, indicator_of_mem (s := Ws)
        (show R.chartCoordinate i z ∈ Ws from ⟨endInterior_subset_openStrip i hU, hzU.2.1, hzU.2.2⟩)]
    · rw [indicator_of_notMem hzU, indicator_of_notMem (s := Ws)
        (fun (h : R.chartCoordinate i z ∈ Ws) ↦ hzU ⟨hzO, h.2.1, h.2.2⟩), zero_apply]
  · rw [indicator_of_notMem hzE, indicator_of_notMem fun h ↦ hzE (hsubE h)]

end Compact

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {R : AffineEndRadii d hn} {δ : ℝ}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {i : Fin (n + 1)} {row : ℂ → (V × V × V) →L[ℝ] V}

namespace CapNeck

variable {m : EndFrameModel K R δ F i row} {S S₂ : SobolevData} {d₂ : Domain 0}
  {F₂ : Fin 1 → ℂ → Submodule ℝ V} {ρ : (V × V × V) →L[ℝ] (V × V × V)} {a b : ℝ}
  (N : CapNeck m S S₂ d₂ F₂ ρ a b) (hC : CylindricalOnEnds K S δ)
  {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b)
  (D : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4) (row' : ℂ → (V × V × V) →L[ℝ] V)
  (hD : ∀ v, (D v : ℂ → V) =ᵐ[S.measure] fun w ↦ row' w (v.val w))
  (sym' : Point → (V × V × V) →L[ℝ] V)
  (hdeep : ∀ q ∈ openStrip, m.start < signedStripTailLength (decide (i = 0)) q → ∀ j,
    sym' q (stripFibreJetField m.C q j) = m.T q (row' ((K.endChart i).toFun q) j))
  (J : V →L[ℝ] V)
  (hconst : ∀ q ∈ openStrip, a ≤ signedStripTailLength (decide (i = 0)) q → sym' q = capSymbol J)
  (ε : ℝ) (hρJ : ∀ j, capSymbol J (ρ j) = ε • capSymbol J j)

local notation "U" => capNeckRegion R i a b

include hD hdeep hconst hρJ in
/-- **First neck commutator** (cap operator after the polygon → cap transplant, minus the transplant
of the polygon operator): a value term of the cutoff derivative. -/
theorem toCap_commutator_ae (x : PolygonW1p S d F 4) :
    (((capOperator S₂ d₂ F₂ J).comp (N.toCapX hC χ hχ hsupp) -
        (N.toCapY ε χ hχ hsupp).comp D) x : ℂ → V) =ᵐ[S₂.measure]
      (U).indicator (fun z ↦ ε • neckValueCoeff (decide (i = 0)) χ J m.C
        (R.chartCoordinate i z) (x.val z).1) := by
  have hU := measurableSet_capNeckRegion R i a b
  have hDx := indicator_ae_of_restrict_eq hU N.measure_eq (f := fun z ↦ ε •
      windowFrame (decide (i = 0)) χ m.T (R.chartCoordinate i z) ((D x : ℂ → V) z))
    (g := fun z ↦ ε • windowFrame (decide (i = 0)) χ m.T (R.chartCoordinate i z)
      (row' z (x.val z))) (by filter_upwards [hD x] with z hz; rw [hz])
  change ((capOperator S₂ d₂ F₂ J (N.toCapX hC χ hχ hsupp x) -
      N.toCapY ε χ hχ hsupp (D x) : PolygonLp (V := V) S₂ 4) : ℂ → V) =ᵐ[S₂.measure] _
  filter_upwards [Lp.coeFn_sub (capOperator S₂ d₂ F₂ J (N.toCapX hC χ hχ hsupp x))
      (N.toCapY ε χ hχ hsupp (D x)), capOperator_ae J (N.toCapX hC χ hχ hsupp x),
    N.toCapX_ae hC hχ hsupp x, N.toCapY_ae hχ hsupp ε (D x), hDx] with z hsub hcap hX hY hDz
  rw [hsub, Pi.sub_apply, hcap, hY, hDz, hX]
  by_cases hzU : z ∈ U
  · simp only [indicator_of_mem hzU]
    obtain ⟨-, hpI, hchart, -⟩ := capNeckRegion_spec R i N.a_pos.le hzU
    have he : (K.endChart i).toFun (R.chartCoordinate i z) = z :=
      (m.end_eq (interior_subset hpI)).trans hchart
    obtain ⟨hqO, hd⟩ := N.deep_of_mem hzU
    set q := R.chartCoordinate i z
    have hExact : ∀ j, capSymbol J (stripFibreJetField m.C q j) =
        m.T q (row' ((K.endChart i).toFun q) j) := fun j ↦ by
      rw [← hconst q hqO hzU.2.1.le, hdeep q hqO hd j]
    have hCd : DifferentiableAt ℝ m.C q :=
      (m.C_smooth.contDiffAt (endDeep_mem_nhds hqO hd)).differentiableAt (by simp)
    have hχd : DifferentiableAt ℝ (fun q ↦ χ (signedStripTailLength (decide (i = 0)) q)) q :=
      (hχ.comp (contDiff_signedStripTailLength _)).differentiable (by simp) q
    have key := stripJet_scalar_cutoff_commutator
      (fun q ↦ χ (signedStripTailLength (decide (i = 0)) q)) m.C hχd hCd (capSymbol J)
      (row' ((K.endChart i).toFun q)) J 0 (m.T q)
      (fun j ↦ by rw [capSymbol_apply, zero_apply, add_zero]) hExact (x.val z)
    rw [he] at key
    have h1 : (ρ (stripFibreJetField (windowFrame (decide (i = 0)) χ m.C) q (x.val z))).2.1 +
        J (ρ (stripFibreJetField (windowFrame (decide (i = 0)) χ m.C) q (x.val z))).2.2 =
        ε • capSymbol J (stripFibreJetField (windowFrame (decide (i = 0)) χ m.C) q (x.val z)) := by
      rw [← capSymbol_apply, hρJ]
    rw [h1, windowFrame_apply, ← smul_sub]
    exact congrArg (ε • ·) key
  · simp [indicator_of_notMem hzU]

include hD hdeep hconst hρJ in
/-- **Second neck commutator** (polygon operator after the cap → polygon transplant, minus the
transplant of the cap operator): a value term of the cutoff derivative, read in `Ti`. -/
theorem toPoly_commutator_ae (η : PolygonW1p S₂ d₂ F₂ 4) :
    ((D.comp (N.toPolyX hC χ hχ hsupp) -
        (N.toPolyY ε χ hχ hsupp).comp (capOperator S₂ d₂ F₂ J)) η : ℂ → V) =ᵐ[S.measure]
      (U).indicator (fun z ↦ m.Ti (R.chartCoordinate i z)
        (neckValueCoeff (decide (i = 0)) χ J (fun _ ↦ ContinuousLinearMap.id ℝ V)
          (R.chartCoordinate i z) (η.val z).1)) := by
  have hU := measurableSet_capNeckRegion R i a b
  have hCapη := indicator_ae_of_restrict_eq hU N.measure_eq.symm (f := fun z ↦ ε •
      windowFrame (decide (i = 0)) χ m.Ti (R.chartCoordinate i z)
        ((capOperator S₂ d₂ F₂ J η : ℂ → V) z))
    (g := fun z ↦ ε • windowFrame (decide (i = 0)) χ m.Ti (R.chartCoordinate i z)
      (capSymbol J (η.val z))) (by
        filter_upwards [capOperator_ae J η] with z hz
        rw [hz, capSymbol_apply])
  change ((D (N.toPolyX hC χ hχ hsupp η) - N.toPolyY ε χ hχ hsupp (capOperator S₂ d₂ F₂ J η) :
      PolygonLp (V := V) S 4) : ℂ → V) =ᵐ[S.measure] _
  filter_upwards [Lp.coeFn_sub (D (N.toPolyX hC χ hχ hsupp η))
      (N.toPolyY ε χ hχ hsupp (capOperator S₂ d₂ F₂ J η)), hD (N.toPolyX hC χ hχ hsupp η),
    N.toPolyX_ae hC hχ hsupp η, N.toPolyY_ae hχ hsupp ε (capOperator S₂ d₂ F₂ J η), hCapη]
    with z hsub hDz hX hY hCz
  rw [hsub, Pi.sub_apply, hDz, hX, hY, hCz]
  by_cases hzU : z ∈ U
  · simp only [indicator_of_mem hzU]
    obtain ⟨-, hpI, hchart, -⟩ := capNeckRegion_spec R i N.a_pos.le hzU
    have he : (K.endChart i).toFun (R.chartCoordinate i z) = z :=
      (m.end_eq (interior_subset hpI)).trans hchart
    obtain ⟨hqO, hd⟩ := N.deep_of_mem hzU
    set q := R.chartCoordinate i z
    have hdeepq : q ∈ endDeep (decide (i = 0)) m.start := ⟨hd, Ioo_subset_Icc_self hqO⟩
    have hN := endDeep_mem_nhds hqO hd
    have hCd : DifferentiableAt ℝ m.C q := (m.C_smooth.contDiffAt hN).differentiableAt (by simp)
    have hWd : DifferentiableAt ℝ (windowFrame (decide (i = 0)) χ m.Ci) q :=
      ((windowFrame_contDiffOn _ N.deep hχ hsupp m.Ci_smooth).contDiffAt
        (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hqO)).differentiableAt (by simp)
    have hχd : DifferentiableAt ℝ (fun q ↦ χ (signedStripTailLength (decide (i = 0)) q)) q :=
      (hχ.comp (contDiff_signedStripTailLength _)).differentiable (by simp) q
    set k := η.val z
    set j' := stripFibreJetField (windowFrame (decide (i = 0)) χ m.Ci) q (ρ k)
    have hCB : (fun w ↦ (m.C w).comp (windowFrame (decide (i = 0)) χ m.Ci w)) =ᶠ[𝓝 q]
        fun w ↦ χ (signedStripTailLength (decide (i = 0)) w) • ContinuousLinearMap.id ℝ V := by
      filter_upwards [hN] with w hw
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change m.C w (χ (signedStripTailLength (decide (i = 0)) w) • m.Ci w v) =
        χ (signedStripTailLength (decide (i = 0)) w) • v
      rw [map_smul, (m.C_inv w hw v).2]
    have hjet : stripFibreJetField m.C q j' =
        χ (signedStripTailLength (decide (i = 0)) q) • ρ k +
          (0, fderiv ℝ (fun q ↦ χ (signedStripTailLength (decide (i = 0)) q)) q (1, 0) • (ρ k).1,
            fderiv ℝ (fun q ↦ χ (signedStripTailLength (decide (i = 0)) q)) q (0, 1) • (ρ k).1) := by
      rw [stripFibreJetField_comp m.C _ hCd hWd, stripFibreJetField_congr hCB,
        stripFibreJetField_scalar_cutoff _ (fun _ ↦ ContinuousLinearMap.id ℝ V) hχd
          (differentiableAt_const _), stripFibreJetField_const]
      simp only [ContinuousLinearMap.id_apply, Prod.mk.eta]
    have hT : m.T q (row' z j') = ε • χ (signedStripTailLength (decide (i = 0)) q) •
        capSymbol J k + neckValueCoeff (decide (i = 0)) χ J (fun _ ↦ ContinuousLinearMap.id ℝ V)
          q k.1 := by
      rw [← he, ← hdeep q hqO hd j', hconst q hqO hzU.2.1.le, hjet, map_add, map_smul, hρJ,
        neckValueCoeff_apply]
      simp only [capSymbol_apply, N.rho_fst, ContinuousLinearMap.id_apply, smul_smul, mul_comm]
    have hrow : row' z j' = m.Ti q (m.T q (row' z j')) := (m.T_inv q hdeepq _).symm
    rw [hrow, hT, map_add, windowFrame_apply, map_smul, map_smul, add_sub_cancel_left]
  · simp only [indicator_of_notMem hzU, sub_zero]
    simp

include hD hdeep hconst hρJ in
/-- **The first neck commutator is compact.** -/
theorem toCap_commutator_isCompact (hS : S.Valid d) (hδ : 0 ≤ δ) (ha : 1 < a) :
    IsCompactOperator ((capOperator S₂ d₂ F₂ J).comp (N.toCapX hC χ hχ hsupp) -
      (N.toCapY ε χ hχ hsupp).comp D) := by
  have hU := measurableSet_capNeckRegion R i a b
  have hk : ContinuousOn (fun q ↦ ε • neckValueCoeff (decide (i = 0)) χ J m.C q)
      (neckWindow (decide (i = 0)) a b) :=
    (continuousOn_neckValueCoeff _ hχ J (m.C_smooth.continuousOn.mono
      fun q (hq : q ∈ neckWindow (decide (i = 0)) a b) ↦ by
        obtain ⟨h1, h2, -⟩ := hq; exact ⟨N.deep.trans_le h2, h1⟩)).const_smul ε
  obtain ⟨L, hL, hLf⟩ := exists_compact_neckValue K R i F hS hC hδ m.end_eq m.side m.side_mem ha
    _ hk
  have heq : (capOperator S₂ d₂ F₂ J).comp (N.toCapX hC χ hχ hsupp) -
      (N.toCapY ε χ hχ hsupp).comp D = (neckTransferL hU N.measure_eq).comp L := by
    ext1 x
    apply Lp.ext
    filter_upwards [N.toCap_commutator_ae hC hχ hsupp D row' hD sym' hdeep J hconst ε hρJ x,
      neckTransferL_ae hU N.measure_eq (L x), indicator_ae_of_restrict_eq hU N.measure_eq (hLf x)]
      with z h1 h2 h3
    rw [h1]
    change _ = (neckTransferL hU N.measure_eq (L x) : ℂ → V) z
    rw [h2, h3]
    by_cases hzU : z ∈ U
    · simp only [indicator_of_mem hzU]
      rfl
    · simp only [indicator_of_notMem hzU]
  rw [heq]
  exact hL.clm_comp (neckTransferL hU N.measure_eq)

include hD hdeep hconst hρJ in
/-- **The second neck commutator is compact.** -/
theorem toPoly_commutator_isCompact (hS : S.Valid d) (hδ : 0 ≤ δ) (ha : 1 < a) :
    IsCompactOperator (D.comp (N.toPolyX hC χ hχ hsupp) -
      (N.toPolyY ε χ hχ hsupp).comp (capOperator S₂ d₂ F₂ J)) := by
  obtain ⟨ψ, hψ, hψsupp, hψ1⟩ := exists_plateau hsupp
  have hWin : neckWindow (decide (i = 0)) a b ⊆ endDeep (decide (i = 0)) m.start :=
    fun q hq ↦ by obtain ⟨h1, h2, -⟩ := hq; exact ⟨N.deep.trans_le h2, h1⟩
  set k₂ : Point → V →L[ℝ] V := fun q ↦ (m.Ti q).comp
    ((neckValueCoeff (decide (i = 0)) χ J (fun _ ↦ ContinuousLinearMap.id ℝ V) q).comp (m.C q))
  have hk : ContinuousOn k₂ (neckWindow (decide (i = 0)) a b) :=
    (m.Ti_smooth.continuousOn.mono hWin).clm_comp
      ((continuousOn_neckValueCoeff _ hχ J continuousOn_const).clm_comp
        (m.C_smooth.continuousOn.mono hWin))
  obtain ⟨L, hL, hLf⟩ := exists_compact_neckValue K R i F hS hC hδ m.end_eq m.side m.side_mem ha
    k₂ hk
  have heq : D.comp (N.toPolyX hC χ hχ hsupp) -
      (N.toPolyY ε χ hχ hsupp).comp (capOperator S₂ d₂ F₂ J) =
        L.comp (N.toPolyX hC ψ hψ hψsupp) := by
    ext1 η
    apply Lp.ext
    filter_upwards [N.toPoly_commutator_ae hC hχ hsupp D row' hD sym' hdeep J hconst ε hρJ η,
      hLf (N.toPolyX hC ψ hψ hψsupp η), N.toPolyX_ae hC hψ hψsupp η] with z h1 h2 h3
    rw [h1]
    change _ = (L (N.toPolyX hC ψ hψ hψsupp η) : ℂ → V) z
    rw [h2]
    by_cases hzU : z ∈ U
    · simp only [indicator_of_mem hzU]
      rw [h3, indicator_of_mem hzU]
      obtain ⟨hqO, hd⟩ := N.deep_of_mem hzU
      have hdeepq : R.chartCoordinate i z ∈ endDeep (decide (i = 0)) m.start :=
        ⟨hd, Ioo_subset_Icc_self hqO⟩
      have hCCi : ∀ w, m.C (R.chartCoordinate i z) (m.Ci (R.chartCoordinate i z) w) = w :=
        fun w ↦ (m.C_inv _ hdeepq w).2
      simp only [k₂, ContinuousLinearMap.comp_apply, stripFibreJetField_apply, N.rho_fst,
        windowFrame_apply, map_smul, hCCi]
      by_cases hq : signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∈ tsupport χ
      · rw [hψ1 _ hq, one_smul]
      · rw [neckValueCoeff_eq_zero _ J _ hq]
        simp
    · simp only [indicator_of_notMem hzU]
  rw [heq]
  exact hL.comp_clm _

end CapNeck

end JainFirst.Unconditional.Polygon.Caps
