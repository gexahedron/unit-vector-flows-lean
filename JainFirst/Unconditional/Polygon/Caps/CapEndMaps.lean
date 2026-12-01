module

public import JainFirst.Unconditional.Polygon.Caps.CapEndInsertion
public import JainFirst.Unconditional.Polygon.Centre.EndMaps

/-!
# End read and write maps through an abstract end inverse (Seidel (8.15)–(8.18))

The end maps of `Centre/EndMaps.lean` (`Centre.exists_polygonEndMaps`) for an arbitrary strip-like
end with an `EndInverse` in place of the affine inverse chart of `AffineEndRadii` (which needs
`1 ≤ n`), so that they apply to the once-punctured cap domains:

* `writeEndW1pInv_readEndW1p_value_ae`: first-slot composition of restriction and insertion;
* `invEndCutoff`: the end cutoff `χ_cutoff (Γ z)`; `invEndCutoff_eq_zero_of_notMem_endImage`;
* `exists_capEndMaps`: the four end maps with their exact a.e. formulas and composition identities
  `wX ∘ rX = invEndCutoff` (value slot), `wY ∘ rY = invEndCutoff`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.Polygon.Centre (endDeep)
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

section Composition

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (i : Fin (n + 1)) (G : EndInverse (D.endChart i))
  (hS : S.Valid d) (hC : CylindricalOnEnds D S δ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (F : Fin (n + 1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "a" => D.endChart i
local notation "Γ" => EndInverse.toFun G
local notation "U" => endInterior i
local notation "Env" => endImage (a)

/-- Exact first-slot composition of the constructed restriction and insertion.
Both fibre fields include their actual seam cutoffs. -/
theorem writeEndW1pInv_readEndW1p_value_ae
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip)
    (aBound : ℝ) (haBound : ∀ q ∈ openStrip, ‖A q‖ + ‖fderiv ℝ A q‖ ≤ aBound)
    {rA : ℝ} (hrA : 0 < rA)
    (hAZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ rA → A q = 0)
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip)
    (bBound : ℝ) (hbBound : ∀ q ∈ openStrip, ‖B q‖ + ‖fderiv ℝ B q‖ ≤ bBound)
    {rB : ℝ} (hrB : 0 < rB)
    (hBZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ rB → B q = 0)
    (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      (a).toFun (s, if b then 1 else 0) ∈ d.side (side b))
    (hAPlane : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      MapsTo (A (s, if b then 1 else 0))
        (F (side b) ((a).toFun (s, if b then 1 else 0))) (Q b s))
    (hBPlane : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      MapsTo (B (s, if b then 1 else 0))
        (Q b s) (F (side b) ((a).toFun (s, if b then 1 else 0))))
    (v : PolygonW1p S d F p) :
    (fun z ↦ ((writeEndW1pInv D i G hS hC p F Q B hB bBound hbBound hrB hBZero
      side hSide hBPlane (readEndW1p D i hS hC p F Q A hA aBound haBound hrA hAZero
        side hSide hAPlane v)).val z).1) =ᵐ[S.measure]
      (Env).indicator (fun z ↦ B ((Γ) z) (A ((Γ) z) (v.val z).1)) := by
  let read := readEndW1p D i hS hC p F Q A hA aBound haBound hrA hAZero
    side hSide hAPlane
  let write := writeEndW1pInv D i G hS hC p F Q B hB bBound hbBound hrB hBZero
    side hSide hBPlane
  have hΓ : ContinuousOn (Γ) (Env) := fun z hz ↦
    (G.smooth _
      (DiscBoundaryExpansion.openDisc_subset_surface d (endImage_subset_openDisc (a) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ (U), (Γ) ((a).toFun q) = q := G.inv
  have hMP := measurePreserving_endInverse D hS hC i (Γ) hΓ hInv
  have hMeasures : (volume : Measure Point).restrict (U) ≤ μ :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hRead := (readEndW1p_ae D i hS hC p F Q A hA aBound haBound hrA hAZero
    side hSide hAPlane v).filter_mono (ae_mono hMeasures)
  have hOn : (fun z ↦ B ((Γ) z) (((read v).val ((Γ) z)).1)) =ᵐ[S.measure.restrict (Env)]
      fun z ↦ B ((Γ) z) (A ((Γ) z) (v.val z).1) := by
    filter_upwards [hMP.quasiMeasurePreserving.tendsto_ae.eventually hRead,
      ae_restrict_mem (isOpen_endImage (a)).measurableSet] with z hz hEnv
    obtain ⟨hΓU, hBack⟩ := endInterior_mem_of_endImage (a) (Γ) hInv hEnv
    rw [indicator_of_mem hEnv, indicator_of_mem hΓU, hBack] at hz
    exact congrArg (fun j : W × W × W ↦ B ((Γ) z) j.1) hz
  have hInd := (ae_eq_restrict_iff_indicator_ae_eq₀
    (isOpen_endImage (a)).measurableSet.nullMeasurableSet).1 hOn
  filter_upwards [writeEndW1pInv_ae D i G hS hC p F Q B hB bBound hbBound hrB hBZero
    side hSide hBPlane (read v), hInd] with z hw hi
  change ((write (read v)).val z).1 = _
  rw [hw]
  by_cases hz : z ∈ (Env)
  · simpa only [indicator_of_mem hz] using hi
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    rfl

end Composition

section Maps

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (K : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (i : Fin (n + 1)) (G : EndInverse (K.endChart i))

local notation "out" => decide (i = 0)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart K i)
local notation "Γ" => EndInverse.toFun G
local notation "Env" => endImage (PolygonData.endChart K i)
local notation "χc" => stripTailModelCutoff (decide (i = 0))

/-- **The end cutoff through the abstract inverse**: `χ_cutoff` of the signed depth of `Γ z`. -/
@[expose] def invEndCutoff (cutoff : ℝ) (z : ℂ) : ℝ := χc cutoff ((Γ) z)

/-- Off the open end image the end cutoff vanishes on the open disc. -/
theorem invEndCutoff_eq_zero_of_notMem_endImage
    {cutoff : ℝ} (hcut : 0 ≤ cutoff) {z : ℂ} (hz : z ∈ openDisc) (hzE : z ∉ Env) :
    invEndCutoff K i G cutoff z = 0 := by
  by_contra h
  have hdepth : cutoff < signedStripTailLength (out) ((Γ) z) :=
    lt_of_not_ge fun h' ↦ h (stripTailModelCutoff_eq_zero _ _ h')
  have hzs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hqS : (Γ) z ∈ closedStrip := G.strip z hzs
  have hpos : 0 < signedEndLength i ((Γ) z) := by
    rw [Centre.signedEndLength_eq_signedStripTailLength]
    linarith
  have hH : (Γ) z ∈ endHalfStrip (out) :=
    (mem_endHalfStrip_iff_signedEndLength i).2 ⟨hpos.le, hqS⟩
  have hqz : (e) ((Γ) z) = z := G.back z hzs hH
  have ht : ((Γ) z).2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := hqS
    refine ⟨lt_of_le_of_ne h0 fun h0' ↦ ?_, lt_of_le_of_ne h1 fun h1' ↦ ?_⟩
    · have hb := (K.endChart i).boundary _ hH (Or.inl h0'.symm)
      rw [hqz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
    · have hb := (K.endChart i).boundary _ hH (Or.inr h1')
      rw [hqz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hz)) (mem_sphere_zero_iff_norm.1 hb)
  have hqI : (Γ) z ∈ endInterior i := (mem_endInterior_iff_signedEndLength i).2 ⟨hpos, ht⟩
  apply hzE
  rw [endImage_eq_image]
  exact ⟨(Γ) z, hqI, hqz⟩

/-- The two cutoff frames compose to the end cutoff, pointwise on the open disc. -/
theorem endImage_indicator_cutoff_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {start cutoff : ℝ} (hstart : 0 ≤ start) (hcut : start + 1 < cutoff)
    (A : Point → V →L[ℝ] W) (B : Point → W →L[ℝ] V)
    (hBA : ∀ q ∈ endDeep (out) start, ∀ w, B q (A q w) = w) {z : ℂ} (hz : z ∈ openDisc)
    (w : ℂ → V) :
    (Env).indicator (fun z ↦ (χc (cutoff - 1) ((Γ) z) • B ((Γ) z))
        ((χc cutoff ((Γ) z) • A ((Γ) z)) (w z))) z = invEndCutoff K i G cutoff z • w z := by
  have hcut0 : 0 ≤ cutoff := by linarith
  by_cases hzE : z ∈ Env
  · rw [indicator_of_mem hzE, invEndCutoff]
    by_cases hχ : χc cutoff ((Γ) z) = 0
    · simp only [hχ, zero_smul, zero_apply, map_zero]
    · have hlen : cutoff < signedStripTailLength (out) ((Γ) z) :=
        lt_of_not_ge fun h ↦ hχ (stripTailModelCutoff_eq_zero _ _ h)
      have hone : χc (cutoff - 1) ((Γ) z) = 1 :=
        stripTailModelCutoff_eq_one _ _ (by linarith)
      have hzs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
      have hdeep : (Γ) z ∈ endDeep (out) start :=
        ⟨by change start < _; linarith, G.strip z hzs⟩
      simp only [hone, one_smul, smul_apply, map_smul, hBA _ hdeep]
  · rw [indicator_of_notMem hzE, invEndCutoff_eq_zero_of_notMem_endImage K i G hcut0 hz hzE,
      zero_smul]

variable (hS : S.Valid d) (hC : CylindricalOnEnds K S δ)

include G hS hC in
/-- Almost every point of the open end image reads back through the inverse chart: a
statement holding almost everywhere on the model strip holds at `Γ z` for almost every `z`
in the end image. -/
theorem ae_endImage_of_ae_strip
    {P : Point → Prop}
    (h : ∀ᵐ q ∂μ, P q) : ∀ᵐ z ∂S.measure, z ∈ Env → (Γ) z ∈ endInterior i ∧ (e) ((Γ) z) = z ∧
      P ((Γ) z) := by
  have hΓ : ContinuousOn (Γ) (Env) := fun z hz ↦
    (G.smooth _
      (DiscBoundaryExpansion.openDisc_subset_surface d
        (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ endInterior i, (Γ) ((e) q) = q := G.inv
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
theorem exists_capEndMaps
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
        fun z ↦ invEndCutoff K i G cutoff z • (v.val z).1) ∧
      (∀ y : PolygonLp (V := V) S 4, (wY (rY y) : ℂ → V) =ᵐ[S.measure]
        fun z ↦ invEndCutoff K i G cutoff z • y z) := by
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
    fun q _ hq ↦ hAzero q ((Centre.signedEndLength_eq_signedStripTailLength i q) ▸ hq)
  have hZB : ∀ q ∈ closedStrip, signedEndLength i q ≤ cutoff - 1 →
      (fun q ↦ χc (cutoff - 1) q • Ci q) q = 0 :=
    fun q _ hq ↦ hBzero q ((Centre.signedEndLength_eq_signedStripTailLength i q) ▸ hq)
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
    (G.smooth _
      (DiscBoundaryExpansion.openDisc_subset_surface d
        (endImage_subset_openDisc (K.endChart i) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ endInterior i, (Γ) ((e) q) = q := G.inv
  have hTA := memLp_top_stripTailCutoffFrame (out) hc0 T hTs hM hBT
  have hTB := memLp_top_stripTailCutoffFrame (out) hc1 Ti hTis hM hBTi
  let TA := hTA.toLp _
  let TB := hTB.toLp _
  let rX := readEndW1p K i hS hC 4 F Q (fun q ↦ χc cutoff q • C q) hA BA hBA hpos0 hZA side
    hSide hPlaneA
  let wX := writeEndW1pInv K i G hS hC 4 F Q (fun q ↦ χc (cutoff - 1) q • Ci q) hB BB hBB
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
    fun w ↦ (writeEndW1pInv_ae K i G hS hC 4 F Q _ hB BB hBB hpos1 hZB side hSide hPlaneB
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
      ae_endImage_of_ae_strip K i G hS hC hstrip] with z h1 h2
    change writeEndLp K hS hC i 4 (Γ) hΓ hInv (Lp.operatorMultiplication (4 : ℝ≥0∞) TB y) z = _
    rw [h1]
    by_cases hz : z ∈ Env
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      exact (h2 hz).2.2
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have hEndX : ∀ v : PolygonW1p S d F 4, (fun z ↦ ((wX (rX v)).val z).1) =ᵐ[S.measure]
      fun z ↦ invEndCutoff K i G cutoff z • (v.val z).1 := by
    intro v
    filter_upwards [writeEndW1pInv_readEndW1p_value_ae K i G hS hC 4 F Q _ hA BA hBA hpos0 hZA
        _ hB BB hBB hpos1 hZB side hSide hPlaneA hPlaneB v, ae_mem_polygonOpenDisc S]
      with z h1 h2
    rw [h1]
    exact endImage_indicator_cutoff_comp K i G hstart hcut C Ci
      (fun q hq w ↦ (hCinv q hq w).1) h2 (fun z ↦ (v.val z).1)
  have hEndY : ∀ y : PolygonLp (V := V) S 4, (wY (rY y) : ℂ → V) =ᵐ[S.measure]
      fun z ↦ invEndCutoff K i G cutoff z • y z := by
    intro y
    filter_upwards [hwY (rY y), ae_endImage_of_ae_strip K i G hS hC (hrY y),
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
    exact endImage_indicator_cutoff_comp K i G hstart hcut T Ti
      (fun q hq w ↦ hTinv q hq w) h3 (fun z ↦ y z)
  exact ⟨rX, wX, rY, wY, hrX, hwX, hrY, hwY, hEndX, hEndY⟩

end Maps

end JainFirst.Unconditional.Polygon.Caps
