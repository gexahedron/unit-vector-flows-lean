module

public import JainFirst.Unconditional.Polygon.Caps.NeckTransfer
public import JainFirst.Unconditional.Polygon.Centre.EndJets
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The neck of a polygon end in strip coordinates (Seidel (11.9), §11c)

For an `AffineEndRadii` polygon and an end `i`, the extended end chart `R.strip i` with its smooth
inverse `Γ = R.chartCoordinate i` identifies the neck `a < depth < b` of the end with a piece of the
model strip (`depth = signedStripTailLength (i = 0)`, i.e. `s` on an input end and `-s` on the output end).
Seidel's transplant multiplies by a cutoff of the neck coordinate and applies the fibre frames of the
end; this module provides the geometry and the jet calculus for that:

* `capNeckRegion R i a b` (open, in the open disc), `capNeckRegion_spec` (`Γ z` is an interior end point
  and `R.strip i (Γ z) = z`), `neckWindow` and `isCompact_strip_neckWindow`;
* `tsupport_subset_strip_neckWindow`, `neckCutoff_eventually_zero`: fields cut off by `χ (depth ∘ Γ)` are
  supported in the compact window and vanish near every point off it;
* `weightedJet_frameTransport`: the raw weighted jet of `w ↦ A (Γ w) (ξ w)` is
  `stripFibreJetField A (Γ z)` of the raw weighted jet of `ξ`, once `Γ` maps the source frame to `(1,0)`,
  `(0,1)` (`fderiv_chartCoordinate_frame`, from the cylindrical normalization of the end);
* `exists_bounded_windowFrame`, `memLp_top_neckSymbol`: the window frame `χ (depth q) • A q` is smooth on
  the closed strip with bounded first jet, so its jet lift read through `Γ` is an `L∞` symbol on the neck.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)

section Region

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn) (i : Fin (n + 1))

/-- **The open neck** `a < depth < b` of end `i`, read through the inverse chart, in the open disc. -/
@[expose] def capNeckRegion (a b : ℝ) : Set ℂ :=
  {z | z ∈ openDisc ∧ a < signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∧
    signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) < b}

theorem capNeckRegion_subset_openDisc (a b : ℝ) : capNeckRegion R i a b ⊆ openDisc :=
  fun _ h ↦ h.1

theorem continuousOn_chartCoordinate_openDisc :
    ContinuousOn (R.chartCoordinate i) openDisc := fun _ hz ↦
  (R.chartCoordinate_contDiffAt i
    (DiscBoundaryExpansion.openDisc_subset_surface d hz)).continuousAt.continuousWithinAt

theorem isOpen_capNeckRegion (a b : ℝ) : IsOpen (capNeckRegion R i a b) := by
  have hc : ContinuousOn (fun z ↦ signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z))
      openDisc :=
    (contDiff_signedStripTailLength _).continuous.comp_continuousOn
      (continuousOn_chartCoordinate_openDisc R i)
  exact hc.isOpen_inter_preimage isOpen_ball (isOpen_Ioo (a := a) (b := b))

theorem measurableSet_capNeckRegion (a b : ℝ) : MeasurableSet (capNeckRegion R i a b) :=
  (isOpen_capNeckRegion R i a b).measurableSet

/-- **Points of the neck**: for `0 ≤ a`, a neck point is a surface point whose inverse chart
coordinate lies in the open end, and the extended chart maps it back. -/
theorem capNeckRegion_spec {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ capNeckRegion R i a b) :
    z ∈ d.surface ∧ R.chartCoordinate i z ∈ endInterior i ∧
      (R.chart i).toFun (R.chartCoordinate i z) = z ∧ R.strip i (R.chartCoordinate i z) = z := by
  obtain ⟨hzO, hza, -⟩ := hz
  have hzS : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hzO
  set q := R.chartCoordinate i z with hqdef
  have hqS : q ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hzS
  have hqz : (R.chart i).toFun q = z := R.chart_chartCoordinate i hzS
  have hpos : 0 < signedStripTailLength (decide (i = 0)) q := lt_of_le_of_lt ha hza
  have hH : q ∈ endHalfStrip (decide (i = 0)) := by
    refine ⟨?_, hqS⟩
    by_cases hi : i = 0
    · simp only [signedStripTailLength, hi, decide_true, ↓reduceIte] at hpos ⊢
      linarith
    · simp only [signedStripTailLength, hi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      linarith
  have ht : q.2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := hqS
    refine ⟨lt_of_le_of_ne h0 fun h0' ↦ ?_, lt_of_le_of_ne h1 fun h1' ↦ ?_⟩
    · have hb := (R.chart i).boundary _ hH (Or.inl h0'.symm)
      rw [hqz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hzO)) (mem_sphere_zero_iff_norm.1 hb)
    · have hb := (R.chart i).boundary _ hH (Or.inr h1')
      rw [hqz] at hb
      exact (ne_of_lt (mem_ball_zero_iff.1 hzO)) (mem_sphere_zero_iff_norm.1 hb)
  have hI : q ∈ endInterior i := by
    rw [mem_endInterior_iff_signedEndLength, Centre.signedEndLength_eq_signedStripTailLength]
    exact ⟨hpos, ht⟩
  exact ⟨hzS, hI, hqz, (R.chart_apply i hqS).symm.trans hqz⟩

end Region

section Window

/-- **The closed neck window** `a ≤ depth ≤ b` of the closed strip. -/
@[expose] def neckWindow (out : Bool) (a b : ℝ) : Set Point :=
  {q | q ∈ closedStrip ∧ a ≤ signedStripTailLength out q ∧ signedStripTailLength out q ≤ b}

theorem isCompact_neckWindow (out : Bool) (a b : ℝ) : IsCompact (neckWindow out a b) := by
  have hcont := (contDiff_signedStripTailLength out).continuous
  have hclosed : IsClosed (neckWindow out a b) :=
    (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
  refine ((isCompact_Icc (a := -max |a| |b|) (b := max |a| |b|)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hclosed ?_
  rintro q ⟨hq, hqa, hqb⟩
  refine ⟨?_, hq⟩
  cases out
  · simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte] at hqa hqb
    exact ⟨by linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_max_left (|a|) (|b|)],
      by linarith [le_abs_self b, le_max_right (|a|) (|b|)]⟩
  · simp only [signedStripTailLength, ↓reduceIte] at hqa hqb
    exact ⟨by linarith [le_abs_self b, le_max_right (|a|) (|b|)],
      by linarith [le_abs_self a, neg_abs_le a, le_max_left (|a|) (|b|)]⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn) (i : Fin (n + 1))

theorem isCompact_strip_neckWindow (a b : ℝ) :
    IsCompact (R.strip i '' neckWindow (decide (i = 0)) a b) :=
  (isCompact_neckWindow _ a b).image_of_continuousOn fun _p hp ↦
    (R.strip_contDiffAt i hp.1).continuousAt.continuousWithinAt

theorem neckWindow_subset_endHalfStrip {a b : ℝ} (ha : 0 ≤ a) :
    neckWindow (decide (i = 0)) a b ⊆ endHalfStrip (decide (i = 0)) := by
  rintro q ⟨hq, hqa, -⟩
  refine ⟨?_, hq⟩
  by_cases hi : i = 0
  · simp only [signedStripTailLength, hi, decide_true, ↓reduceIte] at hqa ⊢
    linarith
  · simp only [signedStripTailLength, hi, decide_false, Bool.false_eq_true, ↓reduceIte] at hqa ⊢
    linarith

theorem strip_neckWindow_subset_surface {a b : ℝ} (ha : 0 ≤ a) :
    R.strip i '' neckWindow (decide (i = 0)) a b ⊆ d.surface := by
  rintro _ ⟨q, hq, rfl⟩
  rw [← R.chart_apply i hq.1]
  exact (R.chart i).mapsTo_surface (neckWindow_subset_endHalfStrip i ha hq)

/-- A surface point whose depth lies in `[a, b]` is the strip image of a window point. -/
theorem mem_strip_neckWindow {a b : ℝ} {z : ℂ} (hz : z ∈ d.surface)
    (hd : signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∈ Icc a b) :
    z ∈ R.strip i '' neckWindow (decide (i = 0)) a b := by
  have hqS := R.chartCoordinate_mem_closedStrip i hz
  refine ⟨R.chartCoordinate i z, ⟨hqS, hd.1, hd.2⟩, ?_⟩
  rw [← R.chart_apply i hqS, R.chart_chartCoordinate i hz]

/-- **Support of a neck field**: a field vanishing off the surface and wherever the cutoff
`χ (depth ∘ Γ)` vanishes is supported in the compact strip window. -/
theorem tsupport_subset_strip_neckWindow {W : Type} [Zero W] {χ : ℝ → ℝ} {a b : ℝ}
    (hχ : tsupport χ ⊆ Icc a b) {G : ℂ → W}
    (hG : ∀ z, G z ≠ 0 → z ∈ d.surface ∧
      χ (signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z)) ≠ 0) :
    tsupport G ⊆ R.strip i '' neckWindow (decide (i = 0)) a b := by
  apply closure_minimal _ (isCompact_strip_neckWindow R i a b).isClosed
  intro z hz
  obtain ⟨hzS, hχz⟩ := hG z hz
  exact mem_strip_neckWindow R i hzS (hχ (subset_tsupport χ hχz))

/-- **The cutoff vanishes near every surface point off its support.** -/
theorem neckCutoff_eventually_zero {χ : ℝ → ℝ} {z : ℂ} (hz : z ∈ d.surface)
    (hχ : signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∉ tsupport χ) :
    (fun w ↦ χ (signedStripTailLength (decide (i = 0)) (R.chartCoordinate i w))) =ᶠ[𝓝 z]
      fun _ ↦ 0 := by
  have hc : ContinuousAt (fun w ↦ signedStripTailLength (decide (i = 0)) (R.chartCoordinate i w))
      z :=
    (contDiff_signedStripTailLength _).continuous.continuousAt.comp
      (R.chartCoordinate_contDiffAt i hz).continuousAt
  filter_upwards [hc.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds hχ)] with w hw
  exact image_eq_zero_of_notMem_tsupport hw

end Window

section Jet

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {n : ℕ} {S : SobolevData} {d : Domain n}

/-- The raw weighted jet only sees the germ of the field at a point of the open surface. -/
theorem weightedJet_congr_of_eventuallyEq {ξ η : ℂ → V} {z : ℂ} (hz : d.surface ∈ 𝓝 z)
    (h : ξ =ᶠ[𝓝 z] η) : weightedJet S d ξ z = weightedJet S d η z := by
  simp only [weightedJet, fderivWithin_of_mem_nhds hz, h.fderiv_eq, h.self_of_nhds]

/-- The raw weighted jet of a field vanishing near a point of the open surface is zero. -/
theorem weightedJet_eq_zero_of_eventually {ξ : ℂ → V} {z : ℂ} (hz : d.surface ∈ 𝓝 z)
    (h : ξ =ᶠ[𝓝 z] fun _ ↦ 0) : weightedJet S d ξ z = 0 := by
  rw [weightedJet_congr_of_eventuallyEq hz h]
  simp [weightedJet]

/-- **Chain rule for frame transport through the inverse chart.** If `Γ` maps the two source frame
vectors to `(1, 0)` and `(0, 1)`, the raw weighted jet of `w ↦ A (Γ w) (ξ w)` is the jet lift of `A`
at `Γ z` applied to the raw weighted jet of `ξ`. -/
theorem weightedJet_frameTransport {Γ : ℂ → Point} {A : Point → V →L[ℝ] W} {ξ : ℂ → V} {z : ℂ}
    (hz : d.surface ∈ 𝓝 z) (hΓ : DifferentiableAt ℝ Γ z) (hA : DifferentiableAt ℝ A (Γ z))
    (hξ : DifferentiableAt ℝ ξ z) (h1 : fderiv ℝ Γ z (S.first z) = (1, 0))
    (h2 : fderiv ℝ Γ z (S.second z) = (0, 1)) :
    weightedJet S d (fun w ↦ A (Γ w) (ξ w)) z =
      stripFibreJetField A (Γ z) (weightedJet S d ξ z) := by
  have hAΓ : HasFDerivAt (fun w ↦ A (Γ w)) ((fderiv ℝ A (Γ z)).comp (fderiv ℝ Γ z)) z :=
    hA.hasFDerivAt.comp z hΓ.hasFDerivAt
  have hD := (hAΓ.clm_apply hξ.hasFDerivAt).fderiv
  simp only [weightedJet, fderivWithin_of_mem_nhds hz, hD, stripFibreJetField_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, h1, h2, Prod.smul_mk, map_smul, smul_add]

end Jet

section Frame

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  (K : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (R : AffineEndRadii d hn) (i : Fin (n + 1))

/-- **The inverse chart is cylindrical on the end**: it maps the source frame of a cylindrical
datum to the coordinate vectors `(1, 0)`, `(0, 1)` at every interior end point. -/
theorem fderiv_chartCoordinate_frame (hC : CylindricalOnEnds K S δ)
    (hEnd : EqOn (K.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0))))
    {z : ℂ} (hzS : z ∈ d.surface) (hp : R.chartCoordinate i z ∈ endInterior i) :
    fderiv ℝ (R.chartCoordinate i) z (S.first z) = (1, 0) ∧
      fderiv ℝ (R.chartCoordinate i) z (S.second z) = (0, 1) := by
  set p := R.chartCoordinate i z with hpdef
  set e := (K.endChart i).toFun with hedef
  have hpH : p ∈ endHalfStrip (decide (i = 0)) := interior_subset hp
  have hep : e p = z := (hEnd hpH).trans (R.chart_chartCoordinate i hzS)
  have hN : endHalfStrip (decide (i = 0)) ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have heq : e =ᶠ[𝓝 p] R.strip i := by
    filter_upwards [hN] with q hq
    exact (hEnd hq).trans (R.chart_apply i hq.2)
  have hed : DifferentiableAt ℝ e p :=
    ((R.strip_contDiffAt i hpH.2).differentiableAt (by simp)).congr_of_eventuallyEq heq
  have hΓd : DifferentiableAt ℝ (R.chartCoordinate i) (e p) := by
    rw [hep]
    exact (R.chartCoordinate_contDiffAt i hzS).differentiableAt (by simp)
  have hid : (fun q ↦ R.chartCoordinate i (e q)) =ᶠ[𝓝 p] id := by
    filter_upwards [hN] with q hq
    rw [hEnd hq, R.chartCoordinate_chart i hq.2]
    rfl
  have hcomp : (fderiv ℝ (R.chartCoordinate i) (e p)).comp (fderiv ℝ e p) =
      ContinuousLinearMap.id ℝ Point := by
    rw [← fderiv_comp p hΓd hed]
    exact (hid.fderiv_eq).trans fderiv_id
  have happ (v : Point) : fderiv ℝ (R.chartCoordinate i) z (fderiv ℝ e p v) = v := by
    have := congrArg (fun L : Point →L[ℝ] Point ↦ L v) hcomp
    simpa [hep] using this
  obtain ⟨h1, h2, -, -⟩ := hC i p hp
  change S.first (e p) = fderiv ℝ e p (1, 0) at h1
  change S.second (e p) = fderiv ℝ e p (0, 1) at h2
  rw [hep] at h1 h2
  exact ⟨by rw [h1, happ], by rw [h2, happ]⟩

end Frame

section WindowFrame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The window frame** `q ↦ χ (depth q) • A q` of a deep frame `A`: smooth on the closed strip,
bounded with its first derivative on the open strip, and locally zero off the cutoff support. -/
theorem exists_bounded_windowFrame (out : Bool) {start a b : ℝ} (hsa : start < a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) (A : Point → V →L[ℝ] V)
    (hA : ContDiffOn ℝ ∞ A ({q | start < signedStripTailLength out q} ∩ closedStrip))
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ q ∈ openStrip, start < signedStripTailLength out q → ‖A q‖ + ‖fderiv ℝ A q‖ ≤ B) :
    ContDiffOn ℝ ∞ (fun q ↦ χ (signedStripTailLength out q) • A q) closedStrip ∧
      (∃ c ≥ (0 : ℝ), ∀ q ∈ openStrip,
        ‖χ (signedStripTailLength out q) • A q‖ +
          ‖fderiv ℝ (fun q ↦ χ (signedStripTailLength out q) • A q) q‖ ≤ c) ∧
      ∀ q, signedStripTailLength out q ∉ tsupport χ →
        (fun q ↦ χ (signedStripTailLength out q) • A q) =ᶠ[𝓝 q] fun _ ↦ 0 := by
  let dep := signedStripTailLength out
  have hdep : ContDiff ℝ ∞ dep := contDiff_signedStripTailLength out
  let χ' : Point → ℝ := fun q ↦ χ (dep q)
  have hχ' : ContDiff ℝ ∞ χ' := hχ.comp hdep
  let U := {q : Point | start < dep q}
  have hU : IsOpen U := isOpen_lt continuous_const hdep.continuous
  have hχU : tsupport χ' ⊆ U := by
    refine (closure_minimal ?_ ((isClosed_tsupport χ).preimage hdep.continuous)).trans ?_
    · intro q hq
      exact subset_tsupport χ hq
    · intro q hq
      exact hsa.trans (hsupp hq).1
  have hcpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport χ).trans (hsupp.trans Ioo_subset_Icc_self))
  obtain ⟨c₀, hc₀⟩ := hcpt.exists_bound_of_continuous hχ.continuous
  obtain ⟨c₁, hc₁⟩ := (hcpt.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hc₀' : 0 ≤ c₀ := (norm_nonneg _).trans (hc₀ 0)
  have hc₁' : 0 ≤ c₁ := (norm_nonneg _).trans (hc₁ 0)
  have hdepD : ∀ q, ‖fderiv ℝ dep q‖ ≤ 1 := by
    intro q
    have hFst : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun v ↦ by change ‖v.1‖ ≤ 1 * ‖v‖; simpa only [one_mul] using norm_fst_le v)
    have hf : HasFDerivAt (Prod.fst : Point → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hasFDerivAt_fst
    cases out
    · change ‖fderiv ℝ (Prod.fst : Point → ℝ) q‖ ≤ 1
      rwa [hf.fderiv]
    · change ‖fderiv ℝ (fun z : Point ↦ -z.1) q‖ ≤ 1
      have hg : HasFDerivAt (fun z : Point ↦ -z.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) q := hf.neg
      rw [hg.fderiv, norm_neg]
      exact hFst
  have hχ'D : ∀ q, ‖fderiv ℝ χ' q‖ ≤ c₁ := by
    intro q
    have h := (hχ.differentiable (by simp) (dep q)).hasFDerivAt.comp q
      ((hdep.differentiable (by simp)) q).hasFDerivAt
    change ‖fderiv ℝ (χ ∘ dep) q‖ ≤ c₁
    rw [h.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hc₁ _) (hdepD q) (norm_nonneg _) hc₁').trans_eq (mul_one c₁))
  have hzero : ∀ q, dep q ∉ tsupport χ → (fun q ↦ χ' q • A q) =ᶠ[𝓝 q] fun _ ↦ 0 := by
    intro q hq
    filter_upwards [hdep.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)] with w hw
    change χ (dep w) • A w = 0
    rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  refine ⟨contDiffOn_closedStrip_cutoff_smul hU hχ' hχU hA, ⟨c₀ * B + (c₀ * B + c₁ * B),
    by positivity, fun q hq ↦ ?_⟩, hzero⟩
  by_cases hqU : dep q ∈ tsupport χ
  · have hqd : start < dep q := hsa.trans (hsupp hqU).1
    have hb := hBound q hq hqd
    have hAn : ‖A q‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A q))).trans hb
    have hADn : ‖fderiv ℝ A q‖ ≤ B := (le_add_of_nonneg_left (norm_nonneg (A q))).trans hb
    have hN : U ∩ closedStrip ∈ 𝓝 q :=
      inter_mem (hU.mem_nhds hqd) (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hq)
    have hAd := (hA.contDiffAt hN).differentiableAt (by simp)
    have hχq : |χ' q| ≤ c₀ := by
      rw [← Real.norm_eq_abs]
      exact hc₀ _
    have hF : ‖χ' q • A q‖ ≤ c₀ * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hχq hAn (norm_nonneg _) hc₀'
    have hFD : ‖fderiv ℝ (fun w ↦ χ' w • A w) q‖ ≤ c₀ * B + c₁ * B :=
      (norm_fderiv_cutoff_mul_le χ' A (hχ'.differentiable (by simp) q) hAd).trans
        (add_le_add (mul_le_mul hχq hADn (norm_nonneg _) hc₀')
          (mul_le_mul (hχ'D q) hAn (norm_nonneg _) hc₁'))
    exact add_le_add hF hFD
  · have h0 := hzero q hqU
    have hv : χ' q • A q = 0 := h0.self_of_nhds
    have hd : fderiv ℝ (fun w ↦ χ' w • A w) q = 0 := by
      rw [h0.fderiv_eq]
      exact fderiv_const_apply 0
    change ‖χ' q • A q‖ + ‖fderiv ℝ (fun w ↦ χ' w • A w) q‖ ≤ _
    have hpos : (0 : ℝ) ≤ c₀ * B + (c₀ * B + c₁ * B) := by positivity
    have h₀ : ‖(0 : V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
    have h₁ : ‖(0 : Point →L[ℝ] V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
    rw [hv, hd, h₀, h₁, add_zero]
    exact hpos

/-- **The neck symbol is essentially bounded**: the jet lift of a window frame `Fr` (smooth on the
closed strip with bounded first jet), read through the inverse chart and followed by a fixed jet map,
is an `L∞` field on the neck. -/
theorem memLp_top_neckSymbol {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
    (i : Fin (n + 1)) {a b : ℝ} (ha : 0 ≤ a) (μ : Measure ℂ) {Fr : Point → V →L[ℝ] V}
    (hFr : ContDiffOn ℝ ∞ Fr closedStrip) {c : ℝ}
    (hc : ∀ q ∈ openStrip, ‖Fr q‖ + ‖fderiv ℝ Fr q‖ ≤ c)
    (P Q : (V × V × V) →L[ℝ] (V × V × V)) :
    MemLp ((capNeckRegion R i a b).indicator
      (fun z ↦ P.comp ((stripFibreJetField Fr (R.chartCoordinate i z)).comp Q))) ∞ μ := by
  set U := capNeckRegion R i a b
  have hU := measurableSet_capNeckRegion R i a b
  have hO : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hFrO : ContDiffOn ℝ 1 Fr openStrip :=
    (hFr.mono fun _ hq ↦ Ioo_subset_Icc_self hq).of_le (by simp)
  have hJ := JainFirst.Native.Slice.Block.continuousOn_stripFibreJetField Fr hFrO
  have hmaps : MapsTo (R.chartCoordinate i) U openStrip := fun z hz ↦
    endInterior_subset_openStrip i (capNeckRegion_spec R i ha hz).2.1
  have hcont : ContinuousOn
      (fun z ↦ P.comp ((stripFibreJetField Fr (R.chartCoordinate i z)).comp Q)) U := by
    have hΓ : ContinuousOn (R.chartCoordinate i) U :=
      (continuousOn_chartCoordinate_openDisc R i).mono (capNeckRegion_subset_openDisc R i a b)
    exact continuousOn_const.clm_comp ((hJ.comp hΓ hmaps).clm_comp continuousOn_const)
  refine (memLp_indicator_iff_restrict hU.nullMeasurableSet).2
    (memLp_top_of_bound (hcont.aestronglyMeasurable hU) (‖P‖ * (c * ‖Q‖)) ?_)
  filter_upwards [ae_restrict_mem hU] with z hz
  have hq := hmaps hz
  calc ‖P.comp ((stripFibreJetField Fr (R.chartCoordinate i z)).comp Q)‖
      ≤ ‖P‖ * (‖stripFibreJetField Fr (R.chartCoordinate i z)‖ * ‖Q‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖P‖ * (c * ‖Q‖) := by
        gcongr
        exact (JainFirst.Native.Slice.Block.norm_stripFibreJetField_le Fr _).trans (hc _ hq)

/-- **A scalar window multiple of a deep target frame is an `L∞` field on the neck.** -/
theorem memLp_top_neckTarget {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
    (i : Fin (n + 1)) {a b : ℝ} (ha : 0 ≤ a) (μ : Measure ℂ) {Fr : Point → V →L[ℝ] V}
    (hFr : ContDiffOn ℝ ∞ Fr closedStrip) {c : ℝ}
    (hc : ∀ q ∈ openStrip, ‖Fr q‖ ≤ c) (ε : ℝ) :
    MemLp ((capNeckRegion R i a b).indicator (fun z ↦ ε • Fr (R.chartCoordinate i z))) ∞ μ := by
  set U := capNeckRegion R i a b
  have hU := measurableSet_capNeckRegion R i a b
  have hmaps : MapsTo (R.chartCoordinate i) U openStrip := fun z hz ↦
    endInterior_subset_openStrip i (capNeckRegion_spec R i ha hz).2.1
  have hcont : ContinuousOn (fun z ↦ ε • Fr (R.chartCoordinate i z)) U := by
    have hΓ : ContinuousOn (R.chartCoordinate i) U :=
      (continuousOn_chartCoordinate_openDisc R i).mono (capNeckRegion_subset_openDisc R i a b)
    exact (continuousOn_const (c := ε)).smul
      ((hFr.continuousOn.mono fun _ hq ↦ Ioo_subset_Icc_self hq).comp hΓ hmaps)
  refine (memLp_indicator_iff_restrict hU.nullMeasurableSet).2
    (memLp_top_of_bound (hcont.aestronglyMeasurable hU) (‖ε‖ * c) ?_)
  filter_upwards [ae_restrict_mem hU] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hc _ (hmaps hz)) (norm_nonneg _)

end WindowFrame

end JainFirst.Unconditional.Polygon.Caps
