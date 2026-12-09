module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripEndMaps
public import JainFirst.Unconditional.Polygon.Caps.NeckConjugacy

/-!
# Compact strip value terms (node `linear-excision`, LE-4, strip half)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, proof of (11.9): the local commutators of the
excision are zeroth-order terms carrying the derivative of the cutoff, supported in the compact rotation window,
hence compact by Rellich.

* `ae_endInterior_of_ae`: an almost-everywhere statement on the polygon pulls back along the end chart to almost
  every point of the end interior (the end chart is measure preserving for the cylindrical measure);
* `exists_compact_stripValue`: for a coefficient `k` continuous on a compact window `a ≤ depth ≤ b` (`1 < a`) of the
  strip, the operator `x ↦ (q ↦ 1_{a < depth < b} k q (x (e q)).1)` from the polygon completion into the strip `L⁴`
  is compact (through `isCompactOperator_endWeightedValueRead_mul`, the Rellich theorem of the end read);
* `isCompactOperator_pi`: a finite product of compact operators is compact.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Caps

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A finite product of compact operators is compact. -/
theorem isCompactOperator_pi {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : ι → Type*} [∀ k, NormedAddCommGroup (Y k)]
    [∀ k, NormedSpace ℝ (Y k)] (f : ∀ k, X →L[ℝ] Y k) (hf : ∀ k, IsCompactOperator (f k)) :
    IsCompactOperator (ContinuousLinearMap.pi f) := by
  have he : ContinuousLinearMap.pi f = ∑ k, (ContinuousLinearMap.single ℝ Y k).comp (f k) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sum_apply]
    exact (Finset.univ_sum_single (fun k ↦ f k x)).symm
  rw [he]
  refine Finset.sum_induction _ (fun T : X →L[ℝ] (∀ k, Y k) ↦ IsCompactOperator T)
    (fun T U hT hU ↦ hT.add hU) isCompactOperator_zero
    fun k _ ↦ by
      have h := (hf k).clm_comp (ContinuousLinearMap.single ℝ Y k)
      exact h

section Generic

variable {E H Mf V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace Mf] [ChartedSpace H Mf] [IsManifold I ∞ Mf]
  {form : SmoothTwoForm I Mf} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (K : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (hS : S.Valid d) (hC : CylindricalOnEnds K S δ) (i : Fin (n + 1))

local notation "out" => decide (i = 0)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart K i)

include hS hC in
/-- **Pull-back of almost-everywhere statements along the end chart.** -/
theorem ae_endInterior_of_ae {P : ℂ → Prop} (h : ∀ᵐ z ∂S.measure, P z) :
    ∀ᵐ q ∂μ, q ∈ endInterior i → P ((e) q) := by
  have hmp := measurePreserving_endMeasurableMap K hS hC i
  have hRestrict : S.measure.restrict (endImage (K.endChart i)) ≪ S.measure :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have h1 : ∀ᵐ q ∂(volume : Measure Point).restrict (endInterior i),
      P (endMeasurableMap (K.endChart i) q) :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually (hRestrict.ae_le h)
  have hm : MeasurableSet (endInterior i) := isOpen_interior.measurableSet
  rw [ae_restrict_iff' hm] at h1
  filter_upwards [ae_restrict_of_ae h1] with q hq hqU
  rw [← endMeasurableMap_eq (K.endChart i) hqU]
  exact hq hqU

/-- The open strip window `a < depth < b`. -/
@[expose] def stripWindow (out' : Bool) (a b : ℝ) : Set Point :=
  {q | q ∈ openStrip ∧ a < signedStripTailLength out' q ∧ signedStripTailLength out' q < b}

theorem isOpen_stripWindow (out' : Bool) (a b : ℝ) : IsOpen (stripWindow out' a b) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_lt continuous_const (contDiff_signedStripTailLength out').continuous).inter
      (isOpen_lt (contDiff_signedStripTailLength out').continuous continuous_const))

theorem stripWindow_subset_neckWindow (out' : Bool) (a b : ℝ) :
    stripWindow out' a b ⊆ neckWindow out' a b := fun _ hq ↦
  ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩

variable [FiniteDimensional ℝ V] (F : Fin (n + 1) → ℂ → Submodule ℝ V)

include hS hC in
/-- **Compact strip value terms** (Rellich through the end read). -/
theorem exists_compact_stripValue (hδ : 0 ≤ δ) (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      (e) (s, if b then 1 else 0) ∈ d.side (side b))
    {a b : ℝ} (ha : 1 < a) (k : Point → V →L[ℝ] V) (hk : ContinuousOn k (neckWindow (out) a b)) :
    ∃ Lk : PolygonW1p S d F 4 →L[ℝ] StripLp (E := V) 4, IsCompactOperator Lk ∧
      ∀ x : PolygonW1p S d F 4, (Lk x : Point → V) =ᵐ[μ]
        fun q ↦ (stripWindow (out) a b).indicator k q
          ((endInterior i).indicator (fun q ↦ (x.val ((e) q)).1) q) := by
  set Ws := stripWindow (out) a b with hWsdef
  have hWso : IsOpen Ws := isOpen_stripWindow _ a b
  have hmem : MemLp (Ws.indicator k) ∞ μ :=
    PolygonBodyLocalization.memLp_top_indicator_of_compact_continuousOn (isCompact_neckWindow (out) a b)
      hWso.measurableSet (stripWindow_subset_neckWindow _ a b) μ hk
  set aLp := hmem.toLp _ with haLp
  have hZero : ∀ᵐ q ∂μ, max |a| |b| < |q.1| → aLp q = 0 := by
    filter_upwards [hmem.coeFn_toLp] with q hq h
    rw [hq, indicator_of_notMem]
    rintro ⟨-, h1, h2⟩
    exact absurd (abs_fst_le_of_window (out) h1.le h2.le) (not_le.2 h)
  have hId0 : ContDiffOn ℝ ∞ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V)
      ({q | a - 2 < signedStripTailLength (out) q} ∩ closedStrip) := contDiffOn_const
  have hIdB : ∀ q ∈ openStrip, a - 2 < signedStripTailLength (out) q →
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
    exists_bounded_stripTailCutoffFrame (out) (show a - 2 < a - 1 by linarith)
      (fun _ ↦ ContinuousLinearMap.id ℝ V) hId0 zero_le_one hIdB
  have hr : 0 < a - 1 := by linarith
  have hZG : ∀ q ∈ closedStrip, signedEndLength i q ≤ a - 1 →
      (fun q ↦ stripTailModelCutoff (out) (a - 1) q • ContinuousLinearMap.id ℝ V) q = 0 :=
    fun q _ hq ↦ hGzero q ((signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  have hGuard : ∀ᵐ q ∂μ, ∀ v : V,
      aLp q ((fun q ↦ stripTailModelCutoff (out) (a - 1) q • ContinuousLinearMap.id ℝ V) q v) =
        aLp q v := by
    filter_upwards [hmem.coeFn_toLp] with q ha' v
    rw [ha']
    by_cases hq : q ∈ Ws
    · rw [show stripTailModelCutoff (out) (a - 1) q • ContinuousLinearMap.id ℝ V =
        ContinuousLinearMap.id ℝ V from hGone q (by linarith [hq.2.1]),
        ContinuousLinearMap.id_apply]
    · rw [indicator_of_notMem hq, zero_apply, zero_apply]
  have hCompact := isCompactOperator_endWeightedValueRead_mul K hS hC i F hδ (p := 4)
    (by norm_num) aLp (max |a| |b|) ‖aLp‖ (norm_nonneg _) (Lp.ae_norm_le_norm_top aLp)
    hZero _ hG BG hBG hr hZG side hSide hGuard
  refine ⟨(Lp.operatorMultiplication 4 aLp).comp (endWeightedValueRead K hS hC i F 4), hCompact,
    fun x ↦ ?_⟩
  filter_upwards [Lp.operatorMultiplication_ae aLp (endWeightedValueRead K hS hC i F 4 x),
    hmem.coeFn_toLp, endWeightedValueRead_ae K hS hC i F 4 x] with q h1 h2 h3
  change (Lp.operatorMultiplication 4 aLp (endWeightedValueRead K hS hC i F 4 x) : Point → V) q = _
  rw [h1, h2, h3]

end Generic

end JainFirst.Unconditional.Polygon.Caps.Excision
