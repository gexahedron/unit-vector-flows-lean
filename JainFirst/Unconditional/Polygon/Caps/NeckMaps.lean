module

public import JainFirst.Unconditional.Polygon.Caps.NeckCore
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The bounded neck identifications between a polygon end and a cap (Seidel (11.9), §11c)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c: in the excision proof of the linear
gluing formula (11.9) fields are moved between the two pieces through the neck, multiplied by a cutoff
of the neck coordinate. For a cap glued to the end `i` of a polygon (`CapNeck m S S₂ d₂ F₂ ρ a b`) and a
cutoff `χ` of the depth with `tsupport χ ⊆ (a, b)`, this module constructs the four bounded maps in the
ORIGINAL weighted norms of both sides:

* `CapNeck.toCapX : PolygonW1p S d F 4 →L[ℝ] PolygonW1p S₂ d₂ F₂ 4`, raw jet
  `U.indicator (ρ ∘ stripFibreJetField (windowFrame χ m.C) (Γ z))` (`toCapX_ae`);
* `CapNeck.toPolyX : PolygonW1p S₂ d₂ F₂ 4 →L[ℝ] PolygonW1p S d F 4`, raw jet
  `U.indicator (stripFibreJetField (windowFrame χ m.Ci) (Γ z) ∘ ρ)` (`toPolyX_ae`);
* `CapNeck.toCapY ε : PolygonLp S 4 →L[ℝ] PolygonLp S₂ 4`, `U.indicator (ε • χ T)` with the LITERAL
  target frame `T` of the end model (`toCapY_ae`), and `CapNeck.toPolyY ε` with `Ti` (`toPolyY_ae`);

and the composition identities for two cutoffs `χ₁, χ₂` (the partition identities read by the
excision): `toPolyX χ₁ ∘ toCapX χ₂` and `toCapX χ₁ ∘ toPolyX χ₂` are the jet lifts of multiplication by
`χ₁ χ₂` (conjugated by `ρ` on the cap), and on targets the compositions are multiplication by
`ε₁ ε₂ χ₁ χ₂` (`toPolyY_toCapY_ae`, `toCapY_toPolyY_ae`).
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

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {R : AffineEndRadii d hn} {δ : ℝ}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {i : Fin (n + 1)} {row : ℂ → (V × V × V) →L[ℝ] V}

section Bounds

variable (m : EndFrameModel K R δ F i row)

theorem endFrame_bound_C : ∀ q ∈ openStrip, m.start < signedStripTailLength (decide (i = 0)) q →
    ‖m.C q‖ + ‖fderiv ℝ m.C q‖ ≤ m.Mb := fun q hq hd ↦ by
  have h := m.bound q hq hd
  linarith [norm_nonneg (m.Ci q), norm_nonneg (fderiv ℝ m.Ci q), norm_nonneg (m.T q),
    norm_nonneg (m.Ti q)]

theorem endFrame_bound_Ci : ∀ q ∈ openStrip, m.start < signedStripTailLength (decide (i = 0)) q →
    ‖m.Ci q‖ + ‖fderiv ℝ m.Ci q‖ ≤ m.Mb := fun q hq hd ↦ by
  have h := m.bound q hq hd
  linarith [norm_nonneg (m.C q), norm_nonneg (fderiv ℝ m.C q), norm_nonneg (m.T q),
    norm_nonneg (m.Ti q)]

theorem endFrame_bound_T : ∀ q ∈ openStrip, m.start < signedStripTailLength (decide (i = 0)) q →
    ‖m.T q‖ ≤ m.Mb := fun q hq hd ↦ by
  have h := m.bound q hq hd
  linarith [norm_nonneg (m.C q), norm_nonneg (fderiv ℝ m.C q), norm_nonneg (m.Ci q),
    norm_nonneg (fderiv ℝ m.Ci q), norm_nonneg (m.Ti q)]

theorem endFrame_bound_Ti : ∀ q ∈ openStrip, m.start < signedStripTailLength (decide (i = 0)) q →
    ‖m.Ti q‖ ≤ m.Mb := fun q hq hd ↦ by
  have h := m.bound q hq hd
  linarith [norm_nonneg (m.C q), norm_nonneg (fderiv ℝ m.C q), norm_nonneg (m.Ci q),
    norm_nonneg (fderiv ℝ m.Ci q), norm_nonneg (m.T q)]

end Bounds

omit [FiniteDimensional ℝ V] in
theorem smul_windowFrame_apply (ε : ℝ) (out : Bool) (χ : ℝ → ℝ) (A : Point → V →L[ℝ] V)
    (q : Point) (v : V) :
    (ε • windowFrame out χ A q) v = ε • (χ (signedStripTailLength out q) • A q v) := rfl

/-- The raw-jet symbol of the transplant polygon → cap. -/
@[expose] def neckToCapSymbol (m : EndFrameModel K R δ F i row)
    (ρ : (V × V × V) →L[ℝ] (V × V × V)) (χ : ℝ → ℝ) : ℂ → (V × V × V) →L[ℝ] (V × V × V) :=
  fun z ↦ ρ.comp ((stripFibreJetField (windowFrame (decide (i = 0)) χ m.C)
    (R.chartCoordinate i z)).comp (ContinuousLinearMap.id ℝ (V × V × V)))

/-- The raw-jet symbol of the transplant cap → polygon. -/
@[expose] def neckToPolySymbol (m : EndFrameModel K R δ F i row)
    (ρ : (V × V × V) →L[ℝ] (V × V × V)) (χ : ℝ → ℝ) : ℂ → (V × V × V) →L[ℝ] (V × V × V) :=
  fun z ↦ (ContinuousLinearMap.id ℝ (V × V × V)).comp ((stripFibreJetField
    (windowFrame (decide (i = 0)) χ m.Ci) (R.chartCoordinate i z)).comp ρ)

namespace CapNeck

variable {m : EndFrameModel K R δ F i row} {S S₂ : SobolevData} {d₂ : Domain 0}
  {F₂ : Fin 1 → ℂ → Submodule ℝ V} {ρ : (V × V × V) →L[ℝ] (V × V × V)} {a b : ℝ}
  (N : CapNeck m S S₂ d₂ F₂ ρ a b) (hC : CylindricalOnEnds K S δ)

local notation "U" => capNeckRegion R i a b

include N in
theorem memLp_toCapSymbol {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b)
    (μ : Measure ℂ) : MemLp ((U).indicator (neckToCapSymbol m ρ χ)) ∞ μ := by
  obtain ⟨-, ⟨c, -, hc⟩, -⟩ := exists_bounded_windowFrame (decide (i = 0)) N.deep hχ hsupp m.C
    m.C_smooth m.Mb_nonneg (endFrame_bound_C m)
  exact memLp_top_neckSymbol R i N.a_pos.le μ (windowFrame_contDiffOn _ N.deep hχ hsupp m.C_smooth)
    hc ρ (ContinuousLinearMap.id ℝ _)

include N in
theorem memLp_toPolySymbol {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b)
    (μ : Measure ℂ) : MemLp ((U).indicator (neckToPolySymbol m ρ χ)) ∞ μ := by
  obtain ⟨-, ⟨c, -, hc⟩, -⟩ := exists_bounded_windowFrame (decide (i = 0)) N.deep hχ hsupp m.Ci
    m.Ci_smooth m.Mb_nonneg (endFrame_bound_Ci m)
  exact memLp_top_neckSymbol R i N.a_pos.le μ
    (windowFrame_contDiffOn _ N.deep hχ hsupp m.Ci_smooth) hc (ContinuousLinearMap.id ℝ _) ρ

include N in
theorem memLp_targetSymbol {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b)
    (A : Point → V →L[ℝ] V) (hA : ContDiffOn ℝ ∞ A (endDeep (decide (i = 0)) m.start))
    (hAb : ∀ q ∈ openStrip, m.start < signedStripTailLength (decide (i = 0)) q → ‖A q‖ ≤ m.Mb)
    (ε : ℝ) (μ : Measure ℂ) :
    MemLp ((U).indicator fun z ↦ ε • windowFrame (decide (i = 0)) χ A (R.chartCoordinate i z))
      ∞ μ := by
  obtain ⟨c, -, hc⟩ := exists_norm_windowFrame_le (decide (i = 0)) N.deep hχ hsupp A m.Mb_nonneg hAb
  exact memLp_top_neckTarget R i N.a_pos.le μ (windowFrame_contDiffOn _ N.deep hχ hsupp hA) hc ε

/-- **The transplant polygon → cap** in the original norms. -/
@[expose] def toCapX (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) :
    PolygonW1p S d F 4 →L[ℝ] PolygonW1p S₂ d₂ F₂ 4 :=
  neckJetMap (measurableSet_capNeckRegion R i a b) N.measure_eq (neckToCapSymbol m ρ χ)
    (N.memLp_toCapSymbol hχ hsupp _) fun _ hξ ↦
      ⟨_, (N.toCap hC hχ hsupp hξ).1, fun z hz ↦ (N.toCap hC hχ hsupp hξ).2 z hz⟩

/-- **The transplant cap → polygon** in the original norms. -/
@[expose] def toPolyX (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) :
    PolygonW1p S₂ d₂ F₂ 4 →L[ℝ] PolygonW1p S d F 4 :=
  neckJetMap (measurableSet_capNeckRegion R i a b) N.measure_eq.symm (neckToPolySymbol m ρ χ)
    (N.memLp_toPolySymbol hχ hsupp _) fun _ hη ↦
      ⟨_, (N.toPolygon hC hχ hsupp hη).1, fun z hz ↦ (N.toPolygon hC hχ hsupp hη).2 z hz⟩

/-- **The target transplant polygon → cap**: the literal target frame `T`, times `ε`. -/
@[expose] def toCapY (ε : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) :
    PolygonLp (V := V) S 4 →L[ℝ] PolygonLp (V := V) S₂ 4 :=
  neckLpMap (measurableSet_capNeckRegion R i a b) N.measure_eq
    (fun z ↦ ε • windowFrame (decide (i = 0)) χ m.T (R.chartCoordinate i z))
    (N.memLp_targetSymbol hχ hsupp m.T m.T_smooth (endFrame_bound_T m) ε _)

/-- **The target transplant cap → polygon**: the literal inverse target frame `Ti`, times `ε`. -/
@[expose] def toPolyY (ε : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b) :
    PolygonLp (V := V) S₂ 4 →L[ℝ] PolygonLp (V := V) S 4 :=
  neckLpMap (measurableSet_capNeckRegion R i a b) N.measure_eq.symm
    (fun z ↦ ε • windowFrame (decide (i = 0)) χ m.Ti (R.chartCoordinate i z))
    (N.memLp_targetSymbol hχ hsupp m.Ti m.Ti_smooth (endFrame_bound_Ti m) ε _)

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a b)

theorem toCapX_ae (x : PolygonW1p S d F 4) :
    ((N.toCapX hC χ hχ hsupp x : PolygonW1p S₂ d₂ F₂ 4) : ℂ → V × V × V) =ᵐ[S₂.measure]
      (U).indicator (fun z ↦ ρ (stripFibreJetField (windowFrame (decide (i = 0)) χ m.C)
        (R.chartCoordinate i z) (x.val z))) :=
  neckJetMap_ae _ _ _ _ _ x

theorem toPolyX_ae (η : PolygonW1p S₂ d₂ F₂ 4) :
    ((N.toPolyX hC χ hχ hsupp η : PolygonW1p S d F 4) : ℂ → V × V × V) =ᵐ[S.measure]
      (U).indicator (fun z ↦ stripFibreJetField (windowFrame (decide (i = 0)) χ m.Ci)
        (R.chartCoordinate i z) (ρ (η.val z))) :=
  neckJetMap_ae _ _ _ _ _ η

theorem toCapY_ae (ε : ℝ) (y : PolygonLp (V := V) S 4) :
    (N.toCapY ε χ hχ hsupp y : ℂ → V) =ᵐ[S₂.measure]
      (U).indicator (fun z ↦ ε • windowFrame (decide (i = 0)) χ m.T (R.chartCoordinate i z) (y z)) :=
  neckLpMap_ae _ _ _ _ y

theorem toPolyY_ae (ε : ℝ) (y : PolygonLp (V := V) S₂ 4) :
    (N.toPolyY ε χ hχ hsupp y : ℂ → V) =ᵐ[S.measure]
      (U).indicator (fun z ↦ ε • windowFrame (decide (i = 0)) χ m.Ti (R.chartCoordinate i z) (y z)) :=
  neckLpMap_ae _ _ _ _ y

/-- **The neck maps act on the generating fields themselves** (polygon → cap): the image of the class
of a smooth generating field `ξ` is the class of the transplanted cap field. -/
theorem toCapX_coreField {ξ : ℂ → V} (hξ : IsCoreField d F ξ) (x : PolygonW1p S d F 4)
    (hx : (x.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ) :
    IsCoreField d₂ F₂ (fun w ↦ windowFrame (decide (i = 0)) χ m.C (R.chartCoordinate i w) (ξ w)) ∧
      ((N.toCapX hC χ hχ hsupp x : PolygonW1p S₂ d₂ F₂ 4) : ℂ → V × V × V) =ᵐ[S₂.measure]
        weightedJet S₂ d₂ (fun w ↦ windowFrame (decide (i = 0)) χ m.C (R.chartCoordinate i w) (ξ w)) := by
  obtain ⟨hcore, hjet⟩ := N.toCap hC hχ hsupp hξ
  refine ⟨hcore, ?_⟩
  have h2 : (fun z ↦ ρ (stripFibreJetField (windowFrame (decide (i = 0)) χ m.C)
      (R.chartCoordinate i z) (x.val z))) =ᵐ[S.measure] fun z ↦ ρ (stripFibreJetField
        (windowFrame (decide (i = 0)) χ m.C) (R.chartCoordinate i z) (weightedJet S d ξ z)) := by
    filter_upwards [hx] with z hz
    rw [hz]
  filter_upwards [N.toCapX_ae hC hχ hsupp x, indicator_ae_of_restrict_eq
    (measurableSet_capNeckRegion R i a b) N.measure_eq h2, ae_mem_polygonOpenDisc S₂]
    with z h1 h3 hzD
  rw [h1, h3, hjet z hzD]

/-- **The neck maps act on the generating fields themselves** (cap → polygon). -/
theorem toPolyX_coreField {η : ℂ → V} (hη : IsCoreField d₂ F₂ η) (x : PolygonW1p S₂ d₂ F₂ 4)
    (hx : (x.val : ℂ → V × V × V) =ᵐ[S₂.measure] weightedJet S₂ d₂ η) :
    IsCoreField d F (d.surface.indicator
        fun w ↦ windowFrame (decide (i = 0)) χ m.Ci (R.chartCoordinate i w) (η w)) ∧
      ((N.toPolyX hC χ hχ hsupp x : PolygonW1p S d F 4) : ℂ → V × V × V) =ᵐ[S.measure]
        weightedJet S d (d.surface.indicator
          fun w ↦ windowFrame (decide (i = 0)) χ m.Ci (R.chartCoordinate i w) (η w)) := by
  obtain ⟨hcore, hjet⟩ := N.toPolygon hC hχ hsupp hη
  refine ⟨hcore, ?_⟩
  have h2 : (fun z ↦ stripFibreJetField (windowFrame (decide (i = 0)) χ m.Ci)
      (R.chartCoordinate i z) (ρ (x.val z))) =ᵐ[S₂.measure] fun z ↦ stripFibreJetField
        (windowFrame (decide (i = 0)) χ m.Ci) (R.chartCoordinate i z)
          (ρ (weightedJet S₂ d₂ η z)) := by
    filter_upwards [hx] with z hz
    rw [hz]
  filter_upwards [N.toPolyX_ae hC hχ hsupp x, indicator_ae_of_restrict_eq
    (measurableSet_capNeckRegion R i a b) N.measure_eq.symm h2, ae_mem_polygonOpenDisc S]
    with z h1 h3 hzD
  rw [h1, h3, hjet z hzD]

omit [FiniteDimensional ℝ V] in
/-- **Jet lifts of window frames compose** to the jet lift of the product cutoff. -/
theorem windowJet_comp (out : Bool) {start : ℝ} (hsa : start < a) {χ₁ χ₂ : ℝ → ℝ}
    (hχ₁ : ContDiff ℝ ∞ χ₁) (hsupp₁ : tsupport χ₁ ⊆ Ioo a b) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hsupp₂ : tsupport χ₂ ⊆ Ioo a b) {A B : Point → V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A (endDeep out start)) (hB : ContDiffOn ℝ ∞ B (endDeep out start))
    (hAB : ∀ q ∈ endDeep out start, ∀ w, A q (B q w) = w) {q : Point} (hq : q ∈ openStrip)
    (j : V × V × V) :
    stripFibreJetField (windowFrame out χ₁ A) q (stripFibreJetField (windowFrame out χ₂ B) q j) =
      stripFibreJetField (fun w ↦ (χ₁ (signedStripTailLength out w) *
        χ₂ (signedStripTailLength out w)) • ContinuousLinearMap.id ℝ V) q j := by
  have hN := JainFirst.Native.Slice.Block.stripClosed_mem_nhds hq
  have hd₁ := ((windowFrame_contDiffOn out hsa hχ₁ hsupp₁ hA).contDiffAt hN).differentiableAt
    (by simp)
  have hd₂ := ((windowFrame_contDiffOn out hsa hχ₂ hsupp₂ hB).contDiffAt hN).differentiableAt
    (by simp)
  rw [stripFibreJetField_comp _ _ hd₁ hd₂ j,
    stripFibreJetField_congr (windowFrame_comp_eventuallyEq out hsa hsupp₂ A B hAB hq)]

/-- **Composition polygon → cap → polygon**: the jet lift of multiplication by `χ₁ χ₂`. -/
theorem toPolyX_toCapX_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hsupp₁ : tsupport χ₁ ⊆ Ioo a b)
    (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a b) (x : PolygonW1p S d F 4) :
    ((N.toPolyX hC χ₁ hχ₁ hsupp₁ (N.toCapX hC χ₂ hχ₂ hsupp₂ x) : PolygonW1p S d F 4) :
        ℂ → V × V × V) =ᵐ[S.measure] (U).indicator (fun z ↦ stripFibreJetField
          (fun q ↦ (χ₁ (signedStripTailLength (decide (i = 0)) q) *
            χ₂ (signedStripTailLength (decide (i = 0)) q)) • ContinuousLinearMap.id ℝ V)
          (R.chartCoordinate i z) (x.val z)) := by
  have h2 := indicator_comp_ae (measurableSet_capNeckRegion R i a b) N.measure_eq
    (fun z ↦ ρ.comp (stripFibreJetField (windowFrame (decide (i = 0)) χ₂ m.C)
      (R.chartCoordinate i z)))
    (fun z ↦ (stripFibreJetField (windowFrame (decide (i = 0)) χ₁ m.Ci)
      (R.chartCoordinate i z)).comp ρ) (N.toCapX_ae hC hχ₂ hsupp₂ x)
  refine (N.toPolyX_ae hC hχ₁ hsupp₁ _).trans (h2.trans (EventuallyEq.of_eq (funext fun z ↦ ?_)))
  by_cases hzU : z ∈ U
  · simp only [indicator_of_mem hzU, ContinuousLinearMap.comp_apply, N.rho_rho]
    obtain ⟨hqO, -⟩ := N.deep_of_mem hzU
    exact windowJet_comp _ N.deep hχ₁ hsupp₁ hχ₂ hsupp₂ m.Ci_smooth m.C_smooth
      (fun q hq w ↦ (m.C_inv q hq w).1) hqO _
  · simp only [indicator_of_notMem hzU]

/-- **Composition cap → polygon → cap**: the jet lift of multiplication by `χ₁ χ₂`, read through `ρ`. -/
theorem toCapX_toPolyX_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hsupp₁ : tsupport χ₁ ⊆ Ioo a b)
    (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a b) (η : PolygonW1p S₂ d₂ F₂ 4) :
    ((N.toCapX hC χ₁ hχ₁ hsupp₁ (N.toPolyX hC χ₂ hχ₂ hsupp₂ η) : PolygonW1p S₂ d₂ F₂ 4) :
        ℂ → V × V × V) =ᵐ[S₂.measure] (U).indicator (fun z ↦ ρ (stripFibreJetField
          (fun q ↦ (χ₁ (signedStripTailLength (decide (i = 0)) q) *
            χ₂ (signedStripTailLength (decide (i = 0)) q)) • ContinuousLinearMap.id ℝ V)
          (R.chartCoordinate i z) (ρ (η.val z)))) := by
  have h2 := indicator_comp_ae (measurableSet_capNeckRegion R i a b) N.measure_eq.symm
    (fun z ↦ (stripFibreJetField (windowFrame (decide (i = 0)) χ₂ m.Ci)
      (R.chartCoordinate i z)).comp ρ)
    (fun z ↦ ρ.comp (stripFibreJetField (windowFrame (decide (i = 0)) χ₁ m.C)
      (R.chartCoordinate i z))) (N.toPolyX_ae hC hχ₂ hsupp₂ η)
  refine (N.toCapX_ae hC hχ₁ hsupp₁ _).trans (h2.trans (EventuallyEq.of_eq (funext fun z ↦ ?_)))
  by_cases hzU : z ∈ U
  · simp only [indicator_of_mem hzU, ContinuousLinearMap.comp_apply]
    obtain ⟨hqO, -⟩ := N.deep_of_mem hzU
    rw [windowJet_comp _ N.deep hχ₁ hsupp₁ hχ₂ hsupp₂ m.C_smooth m.Ci_smooth
      (fun q hq w ↦ (m.C_inv q hq w).2) hqO]
  · simp only [indicator_of_notMem hzU]

/-- **Target composition polygon → cap → polygon**: multiplication by `ε₁ ε₂ χ₁ χ₂`. -/
theorem toPolyY_toCapY_ae (ε₁ ε₂ : ℝ) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a b) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a b)
    (y : PolygonLp (V := V) S 4) :
    (N.toPolyY ε₁ χ₁ hχ₁ hsupp₁ (N.toCapY ε₂ χ₂ hχ₂ hsupp₂ y) : ℂ → V) =ᵐ[S.measure]
      (U).indicator (fun z ↦ (ε₁ * ε₂ * (χ₁ (signedStripTailLength (decide (i = 0))
        (R.chartCoordinate i z)) * χ₂ (signedStripTailLength (decide (i = 0))
          (R.chartCoordinate i z)))) • y z) := by
  have h2 := indicator_comp_ae (measurableSet_capNeckRegion R i a b) N.measure_eq
    (fun z ↦ ε₂ • windowFrame (decide (i = 0)) χ₂ m.T (R.chartCoordinate i z))
    (fun z ↦ ε₁ • windowFrame (decide (i = 0)) χ₁ m.Ti (R.chartCoordinate i z))
    (N.toCapY_ae hχ₂ hsupp₂ ε₂ y)
  refine (N.toPolyY_ae hχ₁ hsupp₁ ε₁ _).trans (h2.trans (EventuallyEq.of_eq (funext fun z ↦ ?_)))
  by_cases hzU : z ∈ U
  · simp only [indicator_of_mem hzU]
    obtain ⟨hqO, hd⟩ := N.deep_of_mem hzU
    have hdeep : R.chartCoordinate i z ∈ endDeep (decide (i = 0)) m.start :=
      ⟨hd, Ioo_subset_Icc_self hqO⟩
    rw [smul_windowFrame_apply, smul_windowFrame_apply]
    simp only [map_smul]
    rw [m.T_inv _ hdeep, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · simp only [indicator_of_notMem hzU]

/-- **Target composition cap → polygon → cap**: multiplication by `ε₁ ε₂ χ₁ χ₂`. -/
theorem toCapY_toPolyY_ae (ε₁ ε₂ : ℝ) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a b) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a b)
    (y : PolygonLp (V := V) S₂ 4) :
    (N.toCapY ε₁ χ₁ hχ₁ hsupp₁ (N.toPolyY ε₂ χ₂ hχ₂ hsupp₂ y) : ℂ → V) =ᵐ[S₂.measure]
      (U).indicator (fun z ↦ (ε₁ * ε₂ * (χ₁ (signedStripTailLength (decide (i = 0))
        (R.chartCoordinate i z)) * χ₂ (signedStripTailLength (decide (i = 0))
          (R.chartCoordinate i z)))) • y z) := by
  have h2 := indicator_comp_ae (measurableSet_capNeckRegion R i a b) N.measure_eq.symm
    (fun z ↦ ε₂ • windowFrame (decide (i = 0)) χ₂ m.Ti (R.chartCoordinate i z))
    (fun z ↦ ε₁ • windowFrame (decide (i = 0)) χ₁ m.T (R.chartCoordinate i z))
    (N.toPolyY_ae hχ₂ hsupp₂ ε₂ y)
  refine (N.toCapY_ae hχ₁ hsupp₁ ε₁ _).trans (h2.trans (EventuallyEq.of_eq (funext fun z ↦ ?_)))
  by_cases hzU : z ∈ U
  · simp only [indicator_of_mem hzU]
    obtain ⟨hqO, hd⟩ := N.deep_of_mem hzU
    have hdeep : R.chartCoordinate i z ∈ endDeep (decide (i = 0)) m.start :=
      ⟨hd, Ioo_subset_Icc_self hqO⟩
    rw [smul_windowFrame_apply, smul_windowFrame_apply]
    simp only [map_smul]
    rw [m.T_Ti hdeep, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · simp only [indicator_of_notMem hzU]

/-- **The neck identification is isometric on the neck**: a class of the polygon target supported
in the neck has the same norm after transfer (multiplication by `ε • χ T` replaced by the identity). -/
theorem norm_neckTransfer_eq (f : Lp (V × V × V) 4 S.measure)
    (hf : ∀ᵐ z ∂S.measure, z ∉ U → f z = 0) :
    ‖neckTransferL (measurableSet_capNeckRegion R i a b) N.measure_eq f‖ = ‖f‖ :=
  norm_neckTransferL_of_ae_zero _ _ f hf

end CapNeck

end JainFirst.Unconditional.Polygon.Caps
