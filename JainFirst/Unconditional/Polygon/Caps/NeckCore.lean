module

public import JainFirst.Unconditional.Polygon.Caps.NeckGeometry
public import JainFirst.Unconditional.Polygon.Capping.DeepReplacement
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore

/-!
# A cap glued to a polygon end: the neck structure and the transplanted generating fields

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (proof of (11.9)) with the half plane `H`
of §11g: the one-ended cap `H` and the end of the polygon overlap in the neck `a ≤ depth ≤ b` of the
strip coordinate. There both weighted norms (8.15)–(8.18) are the same (equal density; equal raw jets,
or the jets of one side reflected), and the cap boundary condition is the polygon one read in the
source frame `C` of the end model. `CapNeck m S S₂ d₂ F₂ ρ a b` records exactly these facts for an end
model `m` of the polygon (datum `S`) and a cap (datum `S₂`, domain `d₂`, planes `F₂`), the jet map
`ρ` (identity or reflection) included.

Under a `CapNeck`, with a cutoff `χ` of the depth supported in `(a, b)` and the window frames
`windowFrame χ A = χ (depth q) • A q`:

* `CapNeck.toCap`: a smooth generating field `ξ` of the polygon goes to the cap generating field
  `w ↦ windowFrame χ m.C (Γ w) (ξ w)`, whose cap jet is `ρ (stripFibreJetField (windowFrame χ m.C) (Γ z)
  (polygon jet))` on the neck and zero elsewhere on the open disc;
* `CapNeck.toPolygon`: a smooth generating field `η` of the cap goes to the polygon generating field
  `d.surface.indicator (w ↦ windowFrame χ m.Ci (Γ w) (η w))`, with the jet `stripFibreJetField
  (windowFrame χ m.Ci) (Γ z) (ρ (cap jet))` on the neck.

The weighted jets of these fields are `MemLp` because they are almost everywhere equal to the `L⁴`
classes produced by the neck maps (`NeckMaps.lean`).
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
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)

section WindowFrame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The window frame** `q ↦ χ (depth q) • A q` of a frame field `A` and a cutoff `χ` of the depth. -/
@[expose] def windowFrame (out : Bool) (χ : ℝ → ℝ) (A : Point → V →L[ℝ] V) :
    Point → V →L[ℝ] V :=
  fun q ↦ χ (signedStripTailLength out q) • A q

theorem windowFrame_apply (out : Bool) (χ : ℝ → ℝ) (A : Point → V →L[ℝ] V) (q : Point) (v : V) :
    windowFrame out χ A q v = χ (signedStripTailLength out q) • A q v := rfl

theorem windowFrame_contDiffOn (out : Bool) {start a b : ℝ} (hsa : start < a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) {A : Point → V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A (endDeep out start)) :
    ContDiffOn ℝ ∞ (windowFrame out χ A) closedStrip := by
  have hdep := contDiff_signedStripTailLength out
  have hU : IsOpen {q : Point | start < signedStripTailLength out q} :=
    isOpen_lt continuous_const hdep.continuous
  have hχU : tsupport (fun q ↦ χ (signedStripTailLength out q)) ⊆
      {q : Point | start < signedStripTailLength out q} := by
    refine (closure_minimal ?_ ((isClosed_tsupport χ).preimage hdep.continuous)).trans ?_
    · intro q hq
      exact subset_tsupport χ hq
    · intro q hq
      exact hsa.trans (hsupp hq).1
  exact contDiffOn_closedStrip_cutoff_smul hU (hχ.comp hdep) hχU hA

theorem windowFrame_eventually_zero (out : Bool) {χ : ℝ → ℝ} (A : Point → V →L[ℝ] V) {q : Point}
    (hq : signedStripTailLength out q ∉ tsupport χ) :
    windowFrame out χ A =ᶠ[𝓝 q] fun _ ↦ 0 := by
  filter_upwards [(contDiff_signedStripTailLength out).continuous.continuousAt.preimage_mem_nhds
    ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)] with w hw
  change χ (signedStripTailLength out w) • A w = 0
  rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

/-- The window frame of a deep frame bounded by `B` is bounded on the open strip. -/
theorem exists_norm_windowFrame_le (out : Bool) {start a b : ℝ} (hsa : start < a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) (A : Point → V →L[ℝ] V) {B : ℝ}
    (hB : 0 ≤ B) (hBound : ∀ q ∈ openStrip, start < signedStripTailLength out q → ‖A q‖ ≤ B) :
    ∃ c ≥ (0 : ℝ), ∀ q ∈ openStrip, ‖windowFrame out χ A q‖ ≤ c := by
  have hcpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport χ).trans (hsupp.trans Ioo_subset_Icc_self))
  obtain ⟨c₀, hc₀⟩ := hcpt.exists_bound_of_continuous hχ.continuous
  have hc₀' : 0 ≤ c₀ := (norm_nonneg _).trans (hc₀ 0)
  refine ⟨c₀ * B, by positivity, fun q hq ↦ ?_⟩
  by_cases hd : signedStripTailLength out q ∈ tsupport χ
  · have hqd : start < signedStripTailLength out q := hsa.trans (hsupp hd).1
    change ‖χ (signedStripTailLength out q) • A q‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hc₀ _) (hBound q hq hqd) (norm_nonneg _) hc₀'
  · rw [(windowFrame_eventually_zero out A hd).self_of_nhds, norm_zero]
    positivity

/-- **Window frames compose to the product cutoff** where the frames are mutually inverse. -/
theorem windowFrame_comp_eventuallyEq (out : Bool) {start a b : ℝ} (hsa : start < a)
    {χ₁ χ₂ : ℝ → ℝ} (hsupp : tsupport χ₂ ⊆ Ioo a b) (A B : Point → V →L[ℝ] V)
    (hAB : ∀ q ∈ endDeep out start, ∀ w, A q (B q w) = w) {q : Point} (hq : q ∈ openStrip) :
    (fun w ↦ (windowFrame out χ₁ A w).comp (windowFrame out χ₂ B w)) =ᶠ[𝓝 q]
      fun w ↦ (χ₁ (signedStripTailLength out w) * χ₂ (signedStripTailLength out w)) •
        ContinuousLinearMap.id ℝ V := by
  by_cases hd : signedStripTailLength out q ∈ tsupport χ₂
  · have hqd : start < signedStripTailLength out q := hsa.trans (hsupp hd).1
    filter_upwards [endDeep_mem_nhds hq hqd] with w hw
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change χ₁ (signedStripTailLength out w) • A w (χ₂ (signedStripTailLength out w) • B w v) =
      (χ₁ (signedStripTailLength out w) * χ₂ (signedStripTailLength out w)) • v
    rw [map_smul, hAB w hw, smul_smul]
  · filter_upwards [(contDiff_signedStripTailLength out).continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ₂).isOpen_compl.mem_nhds hd)] with w hw
    have h0 : χ₂ (signedStripTailLength out w) = 0 := image_eq_zero_of_notMem_tsupport hw
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [windowFrame_apply, h0]

end WindowFrame

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {R : AffineEndRadii d hn} {δ : ℝ}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {i : Fin (n + 1)} {row : ℂ → (V × V × V) →L[ℝ] V}

/-- **A cap glued to the end `i` of a polygon along the neck `a ≤ depth ≤ b`** (Seidel §11c, §11g):
the neck is deep in the end model `m`, the polygon surface lies in the cap surface, on the neck the cap
datum `S₂` has the density of the polygon datum `S` and raw jets `ρ` of the polygon ones, and on the
neck sides the cap boundary condition is the polygon boundary condition read in the source frame `C`. -/
structure CapNeck (m : EndFrameModel K R δ F i row) (S S₂ : SobolevData) (d₂ : Domain 0)
    (F₂ : Fin 1 → ℂ → Submodule ℝ V) (ρ : (V × V × V) →L[ℝ] (V × V × V)) (a b : ℝ) : Prop where
  deep : m.start < a
  surface : d.surface ⊆ d₂.surface
  jet : ∀ z ∈ capNeckRegion R i a b, ∀ ξ : ℂ → V, weightedJet S₂ d₂ ξ z = ρ (weightedJet S d ξ z)
  density : ∀ z ∈ capNeckRegion R i a b, S₂.density z = S.density z
  trace : ∀ k z, z ∈ d.side k → a ≤ signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) →
    signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ≤ b →
    z ∈ d₂.side 0 ∧ ∀ v, (v ∈ F k z ↔ m.C (R.chartCoordinate i z) v ∈ F₂ 0 z)
  rho_rho : ∀ j, ρ (ρ j) = j
  rho_fst : ∀ j, (ρ j).1 = j.1

namespace CapNeck

variable {m : EndFrameModel K R δ F i row} {S S₂ : SobolevData} {d₂ : Domain 0}
  {F₂ : Fin 1 → ℂ → Submodule ℝ V} {ρ : (V × V × V) →L[ℝ] (V × V × V)} {a b : ℝ}

theorem a_pos (N : CapNeck m S S₂ d₂ F₂ ρ a b) : 0 < a := lt_of_le_of_lt m.start_nonneg N.deep

theorem measure_eq (N : CapNeck m S S₂ d₂ F₂ ρ a b) :
    S.measure.restrict (capNeckRegion R i a b) = S₂.measure.restrict (capNeckRegion R i a b) :=
  measure_restrict_eq_of_density S S₂ (measurableSet_capNeckRegion R i a b)
    (capNeckRegion_subset_openDisc R i a b) fun z hz ↦ (N.density z hz).symm

/-- The neck point `Γ z` is a deep interior end point. -/
theorem deep_of_mem (N : CapNeck m S S₂ d₂ F₂ ρ a b) {z : ℂ} (hz : z ∈ capNeckRegion R i a b) :
    R.chartCoordinate i z ∈ openStrip ∧
      m.start < signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) :=
  ⟨endInterior_subset_openStrip i (capNeckRegion_spec R i N.a_pos.le hz).2.1, N.deep.trans hz.2.1⟩

/-- A neck field vanishes near every open-disc point off the neck. -/
theorem eventually_zero_off_neck (_N : CapNeck m S S₂ d₂ F₂ ρ a b) {χ : ℝ → ℝ}
    (hsupp : tsupport χ ⊆ Ioo a b) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Point → V →L[ℝ] W) (g : ℂ → V) {z : ℂ} (hzO : z ∈ openDisc)
    (hzU : z ∉ capNeckRegion R i a b) :
    (fun w ↦ (χ (signedStripTailLength (decide (i = 0)) (R.chartCoordinate i w)) •
      A (R.chartCoordinate i w)) (g w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hd : signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∉ tsupport χ :=
    fun h ↦ hzU ⟨hzO, (hsupp h).1, (hsupp h).2⟩
  filter_upwards [neckCutoff_eventually_zero R i
    (DiscBoundaryExpansion.openDisc_subset_surface d hzO) hd] with w hw
  simp [hw]

/-- **Polygon generating fields go to cap generating fields** (Seidel's transplant from the polygon to
`H`), with the jet formula on the open disc. -/
theorem toCap (N : CapNeck m S S₂ d₂ F₂ ρ a b) (hC : CylindricalOnEnds K S δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) {ξ : ℂ → V} (hξ : IsCoreField d F ξ) :
    IsCoreField d₂ F₂ (fun w ↦ windowFrame (decide (i = 0)) χ m.C (R.chartCoordinate i w) (ξ w)) ∧
      ∀ z ∈ openDisc, weightedJet S₂ d₂
          (fun w ↦ windowFrame (decide (i = 0)) χ m.C (R.chartCoordinate i w) (ξ w)) z =
        (capNeckRegion R i a b).indicator (fun z ↦ ρ (stripFibreJetField
          (windowFrame (decide (i = 0)) χ m.C) (R.chartCoordinate i z) (weightedJet S d ξ z))) z := by
  obtain ⟨hξs, ⟨Cξ, -, hCξS, hξsupp⟩, hξF⟩ := hξ
  set Fr := windowFrame (decide (i = 0)) χ m.C with hFrdef
  have hFr : ContDiffOn ℝ ∞ Fr closedStrip :=
    windowFrame_contDiffOn _ N.deep hχ hsupp m.C_smooth
  set ξ' : ℂ → V := fun w ↦ Fr (R.chartCoordinate i w) (ξ w) with hξ'def
  have hne : ∀ z, ξ' z ≠ 0 → z ∈ d.surface ∧
      χ (signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z)) ≠ 0 := by
    intro z hz
    have hξz : ξ z ≠ 0 := fun h ↦ hz (by simp [ξ', h])
    refine ⟨hCξS (hξsupp (subset_tsupport _ hξz)), fun h0 ↦ hz ?_⟩
    simp [ξ', Fr, windowFrame_apply, h0]
  have hts := tsupport_subset_strip_neckWindow R i (hsupp.trans Ioo_subset_Icc_self) hne
  have hWS := strip_neckWindow_subset_surface R i N.a_pos.le (b := b)
  refine ⟨⟨fun z hz ↦ ?_, ⟨_, isCompact_strip_neckWindow R i a b, hWS.trans N.surface, hts⟩,
    fun k z hz ↦ ?_⟩, fun z hzO ↦ ?_⟩
  · by_cases hzS : z ∈ d.surface ∧
        signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∈ tsupport χ
    · have hS : d₂.surface =ᶠ[𝓝 z] d.surface :=
        (surface_eventuallyEq_closedDisc _ hz.2).trans
          (surface_eventuallyEq_closedDisc _ hzS.1.2).symm
      rw [contDiffWithinAt_congr_set hS]
      have hΓ : ContDiffWithinAt ℝ ∞ (R.chartCoordinate i) d.surface z :=
        (R.chartCoordinate_contDiffAt i hzS.1).contDiffWithinAt
      have hFrz : ContDiffWithinAt ℝ ∞ Fr closedStrip (R.chartCoordinate i z) :=
        hFr _ (R.chartCoordinate_mem_closedStrip i hzS.1)
      exact (hFrz.comp z hΓ fun w hw ↦ R.chartCoordinate_mem_closedStrip i hw).clm_apply
        (hξs z hzS.1)
    · have hev : ξ' =ᶠ[𝓝 z] fun _ ↦ 0 := by
        by_cases hzd : z ∈ d.surface
        · have hd : signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z) ∉ tsupport χ :=
            fun h ↦ hzS ⟨hzd, h⟩
          filter_upwards [neckCutoff_eventually_zero R i hzd hd] with w hw
          simp [ξ', Fr, windowFrame_apply, hw]
        · have hzt : z ∉ tsupport ξ := fun h ↦ hzd (hCξS (hξsupp h))
          filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hzt] with w hw
          simp [ξ', image_eq_zero_of_notMem_tsupport hw]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hk : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk
    by_cases h0 : ξ' z = 0
    · change ξ' z ∈ _
      rw [h0]
      exact Submodule.zero_mem _
    obtain ⟨hzS, hχz⟩ := hne z h0
    have hd := hsupp (subset_tsupport χ hχz)
    obtain ⟨k', hk'⟩ := exists_side_of_mem d hzS (side_subset_discBoundary d₂ 0 hz)
    obtain ⟨-, htr⟩ := N.trace k' z hk' hd.1.le hd.2.le
    change Fr (R.chartCoordinate i z) (ξ z) ∈ _
    rw [hFrdef, windowFrame_apply]
    exact (F₂ 0 z).smul_mem _ ((htr (ξ z)).1 (hξF k' z hk'))
  · have hzS₂ : d₂.surface ∈ 𝓝 z := surface_mem_nhds_of_mem_openDisc d₂ hzO
    have hzS : d.surface ∈ 𝓝 z := surface_mem_nhds_of_mem_openDisc d hzO
    by_cases hzU : z ∈ capNeckRegion R i a b
    · rw [indicator_of_mem hzU, N.jet z hzU]
      congr 1
      obtain ⟨hzs, hpI, -, -⟩ := capNeckRegion_spec R i N.a_pos.le hzU
      obtain ⟨h1, h2⟩ := fderiv_chartCoordinate_frame K R i hC m.end_eq hzs hpI
      have hqO : R.chartCoordinate i z ∈ openStrip := endInterior_subset_openStrip i hpI
      exact weightedJet_frameTransport hzS
        ((R.chartCoordinate_contDiffAt i hzs).differentiableAt (by simp))
        ((hFr.contDiffAt (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hqO)).differentiableAt
          (by simp))
        (((hξs z hzs).contDiffAt hzS).differentiableAt (by simp)) h1 h2
    · rw [indicator_of_notMem hzU]
      exact weightedJet_eq_zero_of_eventually hzS₂
        (N.eventually_zero_off_neck hsupp m.C ξ hzO hzU)

/-- **Cap generating fields go to polygon generating fields** (Seidel's transplant from `H` back to
the polygon), with the jet formula on the open disc. -/
theorem toPolygon (N : CapNeck m S S₂ d₂ F₂ ρ a b) (hC : CylindricalOnEnds K S δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) {η : ℂ → V} (hη : IsCoreField d₂ F₂ η) :
    IsCoreField d F (d.surface.indicator
        fun w ↦ windowFrame (decide (i = 0)) χ m.Ci (R.chartCoordinate i w) (η w)) ∧
      ∀ z ∈ openDisc, weightedJet S d (d.surface.indicator
          fun w ↦ windowFrame (decide (i = 0)) χ m.Ci (R.chartCoordinate i w) (η w)) z =
        (capNeckRegion R i a b).indicator (fun z ↦ stripFibreJetField
          (windowFrame (decide (i = 0)) χ m.Ci) (R.chartCoordinate i z)
            (ρ (weightedJet S₂ d₂ η z))) z := by
  obtain ⟨hηs, -, hηF⟩ := hη
  set Fr := windowFrame (decide (i = 0)) χ m.Ci with hFrdef
  have hFr : ContDiffOn ℝ ∞ Fr closedStrip :=
    windowFrame_contDiffOn _ N.deep hχ hsupp m.Ci_smooth
  set g : ℂ → V := fun w ↦ Fr (R.chartCoordinate i w) (η w) with hgdef
  have hg : ContDiffOn ℝ ∞ g d.surface := fun z hz ↦
    ((hFr _ (R.chartCoordinate_mem_closedStrip i hz)).comp z
      (R.chartCoordinate_contDiffAt i hz).contDiffWithinAt
      (fun w hw ↦ R.chartCoordinate_mem_closedStrip i hw)).clm_apply
      ((hηs z (N.surface hz)).mono N.surface)
  have hne : ∀ z, d.surface.indicator g z ≠ 0 → z ∈ d.surface ∧
      χ (signedStripTailLength (decide (i = 0)) (R.chartCoordinate i z)) ≠ 0 := by
    intro z hz
    by_cases hzS : z ∈ d.surface
    · refine ⟨hzS, fun h0 ↦ hz ?_⟩
      rw [indicator_of_mem hzS]
      simp [g, Fr, windowFrame_apply, h0]
    · exact absurd (indicator_of_notMem hzS g) hz
  have hts := tsupport_subset_strip_neckWindow R i (hsupp.trans Ioo_subset_Icc_self) hne
  have hWS := strip_neckWindow_subset_surface R i N.a_pos.le (b := b)
  refine ⟨⟨hg.congr fun z hz ↦ indicator_of_mem hz g,
    ⟨_, isCompact_strip_neckWindow R i a b, hWS, hts⟩, fun k z hz ↦ ?_⟩, fun z hzO ↦ ?_⟩
  · by_cases h0 : d.surface.indicator g z = 0
    · rw [h0]
      exact Submodule.zero_mem _
    obtain ⟨hzS, hχz⟩ := hne z h0
    have hd := hsupp (subset_tsupport χ hχz)
    obtain ⟨hz₂, htr⟩ := N.trace k z hz hd.1.le hd.2.le
    have hdeep : R.chartCoordinate i z ∈ endDeep (decide (i = 0)) m.start :=
      ⟨N.deep.trans hd.1, R.chartCoordinate_mem_closedStrip i hzS⟩
    have hmem : m.Ci (R.chartCoordinate i z) (η z) ∈ F k z := by
      apply (htr _).2
      rw [(m.C_inv _ hdeep (η z)).2]
      exact hηF 0 z hz₂
    rw [indicator_of_mem hzS]
    change Fr (R.chartCoordinate i z) (η z) ∈ _
    rw [hFrdef, windowFrame_apply]
    exact (F k z).smul_mem _ hmem
  · have hzS : d.surface ∈ 𝓝 z := surface_mem_nhds_of_mem_openDisc d hzO
    have hzS₂ : d₂.surface ∈ 𝓝 z := surface_mem_nhds_of_mem_openDisc d₂ hzO
    have hloc : d.surface.indicator g =ᶠ[𝓝 z] g := by
      filter_upwards [hzS] with w hw
      exact indicator_of_mem hw g
    rw [weightedJet_congr_of_eventuallyEq hzS hloc]
    by_cases hzU : z ∈ capNeckRegion R i a b
    · rw [indicator_of_mem hzU, N.jet z hzU, N.rho_rho]
      obtain ⟨hzs, hpI, -, -⟩ := capNeckRegion_spec R i N.a_pos.le hzU
      obtain ⟨h1, h2⟩ := fderiv_chartCoordinate_frame K R i hC m.end_eq hzs hpI
      have hqO : R.chartCoordinate i z ∈ openStrip := endInterior_subset_openStrip i hpI
      exact weightedJet_frameTransport hzS
        ((R.chartCoordinate_contDiffAt i hzs).differentiableAt (by simp))
        ((hFr.contDiffAt (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hqO)).differentiableAt
          (by simp))
        (((hηs z (N.surface hzs)).contDiffAt hzS₂).differentiableAt (by simp)) h1 h2
    · rw [indicator_of_notMem hzU]
      exact weightedJet_eq_zero_of_eventually hzS
        (N.eventually_zero_off_neck hsupp m.Ci η hzO hzU)

end CapNeck

end JainFirst.Unconditional.Polygon.Caps
