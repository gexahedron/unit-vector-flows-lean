module

public import JainFirst.Unconditional.Polygon.Capping.EndFrames
public import JainFirst.Unconditional.Polygon.Capping.ComplexStructurePath
public import JainFirst.Unconditional.Polygon.Centre.EndMaps
public import JainFirst.Unconditional.Polygon.Centre.EndJets

/-!
# Deep replacement of the end models by constant models (Lemma 2 of C3, generic part)

* `EndFrameModel K R δ F i row`: the strengthened end frame data (consult 011 (2)): the frames
  `C Ci T Ti`, the transverse constant model `c` (constant planes `c.planes`, limiting complex
  structure `c.principal 0`, invertibility of `∂s + J ∂t` at the weight), an invertible full-strip
  model, and the explicit deep symbol `sym` (identity `∂s` coefficient, genuine complex structure
  as `∂t` coefficient, smooth, decaying to `stripTailConstantSymbol (c.principal 0)`) with the
  POINTWISE deep identity `sym q (jetField C q j) = T q (row (e q) j)`.
* `EndFrameModel.toEndFrameData`: the old frame data.
* `EndFrameModel.exists_correction`: at ONE fixed cutoff `start + 2`, the operators
  `wY ∘ stripJetOperator N ∘ rX` for deep symbol fields `N` with their exact formula and norm
  `≤ c ‖N‖_∞`.
* `exists_deepReplacement`: for every `ε > 0` a literal operator `D'` with `‖D' - D‖ ≤ ε`, acting by
  an explicit row `row'` equal to `row` off the deep collars, whose deep identity in the frames of
  each end holds with the replaced symbol `sym' i` (equal to `sym` up to depth `a i`, to the constant
  symbol beyond `a i + 1`, with a smooth genuine complex structure as `∂t` coefficient throughout);
  beyond `a i - 1` the replaced symbol is literally `replaceJet sym J_i β_i` and
  `‖J_i‖ ‖sym - stripTailConstantSymbol J_i‖ ≤ 1` (the collar formula used by the excision gauge),
  and `sym` is within a total-reality margin `θ` of the constant symbol there (both end planes stay
  totally real for every interpolated structure: `exists_disjoint_map_margin`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripConstantPrincipal)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem isOpen_openStrip' : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd

/-- In finite dimensions a left inverse is a right inverse. -/
theorem apply_apply_eq_of_left_inverse {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f g : V →L[ℝ] V} (h : ∀ w, g (f w) = w) (w : V) : f (g w) = w := by
  have hinj : Function.Injective (f : V →ₗ[ℝ] V) := fun x y hxy ↦ by
    have := congrArg g hxy
    simpa only [ContinuousLinearMap.coe_coe, h] using this
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) w
  simp only [ContinuousLinearMap.coe_coe, h]

theorem StripTransverseModel.principal_mul_self {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (c : StripTransverseModel V) :
    c.principal 0 * c.principal 0 = -1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := LinearMap.congr_fun c.complexStructure.square_neg v
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h
  simp [StripTransverseModel.principal]

/-- **A margin of total reality** (used to keep the end planes totally real for the interpolated
structures of the replacement, see `EndFrameModel.exists_replacementField`): if `L` is disjoint from its
image under an injective `J`, it stays disjoint from its image under every `P` close enough to `J`. -/
theorem exists_disjoint_map_margin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (J : V →L[ℝ] V) (hJ : Function.Injective J) (L : Submodule ℝ V)
    (hL : Disjoint L (L.map (J : V →ₗ[ℝ] V))) :
    ∃ θ > (0 : ℝ), ∀ P : V →L[ℝ] V, ‖P - J‖ ≤ θ →
      Disjoint L (L.map (P : V →ₗ[ℝ] V)) := by
  let S : Set V := (L : Set V) ∩ Metric.sphere 0 1
  have hLc : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left hLc
  let f : V → ℝ := fun v ↦ Metric.infDist (J v) (L : Set V)
  have hf : Continuous f := (Metric.continuous_infDist_pt _).comp J.continuous
  have hunit : ∀ v ∈ L, v ≠ 0 → ‖v‖⁻¹ • v ∈ S := fun v hv hv0 ↦
    ⟨L.smul_mem _ hv, by simp [norm_smul, norm_ne_zero_iff.2 hv0]⟩
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
    have hpos : 0 < f v₀ := by
      have hJv : J v₀ ∉ (L : Set V) := by
        intro hmem
        have h0 : J v₀ = 0 := (Submodule.disjoint_def.1 hL) (J v₀) hmem
          (Submodule.mem_map.2 ⟨v₀, hv₀.1, rfl⟩)
        have hv0 : v₀ = 0 := hJ (h0.trans (map_zero J).symm)
        have h1 := hv₀.2
        rw [hv0, Metric.mem_sphere, dist_self] at h1
        exact zero_ne_one h1
      exact (hLc.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).1 hJv
    refine ⟨f v₀ / 2, half_pos hpos, fun P hP ↦ ?_⟩
    rw [Submodule.disjoint_def]
    rintro x hx ⟨v, hv, rfl⟩
    by_contra hx0
    have hv0 : v ≠ 0 := fun h ↦ hx0 (by simp [h])
    set u := ‖v‖⁻¹ • v with hu
    have huS := hunit v hv hv0
    have hPu : P u ∈ (L : Set V) := by
      change P (‖v‖⁻¹ • v) ∈ L
      rw [map_smul]
      exact L.smul_mem _ hx
    have hle : f u ≤ ‖P - J‖ := by
      calc f u ≤ dist (J u) (P u) := Metric.infDist_le_dist_of_mem hPu
        _ = ‖(P - J) u‖ := by rw [dist_comm, dist_eq_norm]; rfl
        _ ≤ ‖P - J‖ * ‖u‖ := (P - J).le_opNorm u
        _ = ‖P - J‖ := by
          have : ‖u‖ = 1 := by simpa using huS.2
          rw [this, mul_one]
    have := isMinOn_iff.1 hmin u huS
    linarith
  · refine ⟨1, one_pos, fun P _ ↦ ?_⟩
    rw [Submodule.disjoint_def]
    intro x hx _
    by_contra hx0
    exact hne ⟨_, hunit x hx hx0⟩

/-- **A total-reality margin of the two constant end planes** of a transverse model. -/
theorem StripTransverseModel.exists_planes_margin {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (c : StripTransverseModel V) :
    ∃ θ > (0 : ℝ), ∀ P : V →L[ℝ] V, ‖P - c.principal 0‖ ≤ θ →
      ∀ b s, Disjoint (c.planes b s) ((c.planes b s).map (P : V →ₗ[ℝ] V)) := by
  have hJ : Function.Injective (c.principal 0) := by
    have hsq := StripTransverseModel.principal_mul_self c
    have e : ∀ x, c.principal 0 (c.principal 0 x) = -x := fun x ↦ by
      have := congrArg (fun T : V →L[ℝ] V ↦ T x) hsq
      simpa using this
    intro v w h
    have h2 := congrArg (c.principal 0) h
    rw [e, e] at h2
    exact neg_injective h2
  have hlow : Disjoint c.lowerPlane (c.lowerPlane.map ((c.principal 0 : V →L[ℝ] V) : V →ₗ[ℝ] V)) :=
    (c.lowerLagrangian.isMaximalTotallyReal_of_compatible c.compatible).disjoint
  have hup : Disjoint c.upperPlane (c.upperPlane.map ((c.principal 0 : V →L[ℝ] V) : V →ₗ[ℝ] V)) :=
    (c.upperLagrangian.isMaximalTotallyReal_of_compatible c.compatible).disjoint
  obtain ⟨θ₀, hθ₀, h₀⟩ := exists_disjoint_map_margin (c.principal 0) hJ c.lowerPlane hlow
  obtain ⟨θ₁, hθ₁, h₁⟩ := exists_disjoint_map_margin (c.principal 0) hJ c.upperPlane hup
  refine ⟨min θ₀ θ₁, lt_min hθ₀ hθ₁, fun P hP b s ↦ ?_⟩
  cases b
  · exact h₀ P (hP.trans (min_le_left _ _))
  · exact h₁ P (hP.trans (min_le_right _ _))

section Generic

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (K : Perturbation (form := form) d) {S : SobolevData}
  (R : AffineEndRadii d hn) (δ : ℝ) (F : Fin (n + 1) → ℂ → Submodule ℝ V) (i : Fin (n + 1))

local notation "out" => decide (i = 0)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart K i)
local notation "depth" => signedStripTailLength (decide (i = 0))
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "Γ" => AffineEndRadii.chartCoordinate R i
local notation "Env" => endImage (PolygonData.endChart K i)

/-- **Strengthened end frame data** (consult 011 (2)). -/
structure EndFrameModel (row : ℂ → Symbol) : Type where
  c : StripTransverseModel V
  side : Bool → Fin (n + 1)
  start : ℝ
  C : Point → V →L[ℝ] V
  Ci : Point → V →L[ℝ] V
  T : Point → V →L[ℝ] V
  Ti : Point → V →L[ℝ] V
  Mb : ℝ
  model : Lp Symbol ∞ μ
  sym : Point → Symbol
  end_eq : EqOn (e) (R.chart i).toFun (endHalfStrip (out))
  side_mem : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
    (e) (s, if b then 1 else 0) ∈ d.side (side b)
  start_nonneg : 0 ≤ start
  C_smooth : ContDiffOn ℝ ∞ C (endDeep (out) start)
  Ci_smooth : ContDiffOn ℝ ∞ Ci (endDeep (out) start)
  T_smooth : ContDiffOn ℝ ∞ T (endDeep (out) start)
  Ti_smooth : ContDiffOn ℝ ∞ Ti (endDeep (out) start)
  C_inv : ∀ q ∈ endDeep (out) start, ∀ w, Ci q (C q w) = w ∧ C q (Ci q w) = w
  T_inv : ∀ q ∈ endDeep (out) start, ∀ w, Ti q (T q w) = w
  Mb_nonneg : 0 ≤ Mb
  bound : ∀ q ∈ openStrip, start < depth q →
    ‖C q‖ + ‖fderiv ℝ C q‖ + (‖Ci q‖ + ‖fderiv ℝ Ci q‖) + (‖T q‖ + ‖Ti q‖) ≤ Mb
  trace : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
    start < depth (s, if b then 1 else 0) → ∀ v,
      (C (s, if b then 1 else 0) v ∈ c.planes b s ↔ v ∈ F (side b) ((e) (s, if b then 1 else 0)))
  model_invertible : (stripJetOperator δ c.planes 4 model).IsInvertible
  const_invertible : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible
  model_eq : ∀ᵐ q ∂μ, start < depth q → model q = sym q
  sym_ds : ∀ q b, sym q (0, b, 0) = b
  sym_sq : ∀ q ∈ openStrip, start < depth q → jetPrincipal (sym q) * jetPrincipal (sym q) = -1
  sym_smooth : ContDiffOn ℝ ∞ sym {q | q ∈ openStrip ∧ start < depth q}
  decay : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip, L < depth q →
    ‖sym q - stripTailConstantSymbol (c.principal 0)‖ ≤ ε
  deep : ∀ q ∈ openStrip, start < depth q → ∀ j,
    sym q (stripFibreJetField C q j) = T q (row ((e) q) j)

variable {K R δ F i}

namespace EndFrameModel

/-- The strengthened data give the old frame data. -/
theorem toEndFrameData {row : ℂ → (V × V × V) →L[ℝ] V} (m : EndFrameModel K R δ F i row) :
    EndFrameData K R δ F i row := by
  refine ⟨m.c.planes, m.side, m.start, m.C, m.Ci, m.T, m.Ti, m.Mb, m.model, m.end_eq, m.side_mem,
    m.start_nonneg, m.C_smooth, m.Ci_smooth, m.T_smooth, m.Ti_smooth, m.C_inv, m.T_inv,
    m.Mb_nonneg, m.bound, m.trace, m.model_invertible, ?_⟩
  filter_upwards [m.model_eq, ae_restrict_mem isOpen_openStrip'.measurableSet] with q hq hqO hlen j
  rw [hq hlen]
  exact m.deep q hqO hlen j

/-- Deep, the target frame has the source-side inverse `Ti` also as a right inverse. -/
theorem T_Ti {row : ℂ → (V × V × V) →L[ℝ] V} (m : EndFrameModel K R δ F i row) {q : Point} (hq : q ∈ endDeep (out) m.start) (w : V) : m.T q (m.Ti q w) = w :=
  apply_apply_eq_of_left_inverse (m.T_inv q hq) w

/-- **One end correction at a fixed cutoff.** -/
theorem exists_correction {row : ℂ → (V × V × V) →L[ℝ] V} (m : EndFrameModel K R δ F i row)
    (hS : S.Valid d) (hC : CylindricalOnEnds K S δ) :
    ∃ c ≥ (0 : ℝ), ∀ N : Point → (V × V × V) →L[ℝ] V, ContinuousOn N openStrip →
      ∀ B : ℝ, 0 ≤ B → (∀ q ∈ openStrip, ‖N q‖ ≤ B) →
      (∀ q, depth q ≤ m.start + 3 → N q = 0) →
      ∃ P : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4, ‖P‖ ≤ c * B ∧
        ∀ x : PolygonW1p S d F 4, (P x : ℂ → V) =ᵐ[S.measure] fun z ↦
          (Env).indicator (fun z ↦ (m.Ti ((Γ) z)).comp ((N ((Γ) z)).comp
            (stripFibreJetField m.C ((Γ) z)))) z (x.val z) := by
  have hcut : m.start + 1 < m.start + 2 := by linarith
  obtain ⟨rX, -, -, wY, hrX, -, -, hwY, -, -⟩ := exists_polygonEndMaps K R i hS hC F m.c.planes
    m.end_eq m.side m.side_mem m.start_nonneg m.C m.Ci m.T m.Ti m.C_smooth m.Ci_smooth m.T_smooth
    m.Ti_smooth m.C_inv m.T_inv m.Mb_nonneg m.bound m.trace hcut
  refine ⟨‖wY‖ * ‖rX‖, by positivity, fun N hN B hB hNB hN0 ↦ ?_⟩
  have hO : MeasurableSet (openStrip : Set Point) := isOpen_openStrip'.measurableSet
  have hBound : ∀ᵐ q ∂μ, ‖N q‖ ≤ B := by
    filter_upwards [ae_restrict_mem hO] with q hq
    exact hNB q hq
  have hMem : MemLp N ∞ μ := memLp_top_of_bound (hN.aestronglyMeasurable hO) B hBound
  let Nlp := hMem.toLp N
  have hNlp : ‖Nlp‖ ≤ B := by
    apply Lp.norm_top_le_of_ae_bound hB
    filter_upwards [hMem.coeFn_toLp, hBound] with q hq hb
    rwa [hq]
  let P := wY.comp ((stripJetOperator δ m.c.planes 4 Nlp).comp rX)
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · calc ‖P‖ ≤ ‖wY‖ * (‖stripJetOperator δ m.c.planes 4 Nlp‖ * ‖rX‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖wY‖ * (B * ‖rX‖) := by
          gcongr
          exact (norm_stripJetOperator_le δ m.c.planes 4 Nlp).trans hNlp
      _ = ‖wY‖ * ‖rX‖ * B := by ring
  · set y := stripJetOperator δ m.c.planes 4 Nlp (rX x)
    have hy : ∀ᵐ q ∂μ, q ∈ endInterior i → (y : Point → V) q =
        N q (stripFibreJetField (fun q ↦ stripTailModelCutoff (out) (m.start + 2) q • m.C q) q
          (x.val ((e) q))) := by
      filter_upwards [stripJetOperator_ae δ m.c.planes 4 Nlp (rX x), hMem.coeFn_toLp, hrX x]
        with q h1 h2 h3 hq
      rw [h1, h2, h3, indicator_of_mem hq]
    filter_upwards [hwY y, ae_endImage_of_ae_strip K R i hS hC m.end_eq hy] with z h1 h2
    change (wY y : ℂ → V) z = _
    rw [h1]
    by_cases hz : z ∈ Env
    · obtain ⟨hU, hback, hP⟩ := h2 hz
      rw [indicator_of_mem hz, indicator_of_mem hz, hP hU, hback]
      by_cases hd : depth ((Γ) z) ≤ m.start + 3
      · simp [hN0 _ hd]
      · have hd' : m.start + 3 < depth ((Γ) z) := lt_of_not_ge hd
        have h1' : stripTailModelCutoff (out) (m.start + 2 - 1) ((Γ) z) = 1 :=
          stripTailModelCutoff_eq_one _ _ (by linarith)
        have hloc : (fun q ↦ stripTailModelCutoff (out) (m.start + 2) q • m.C q) =ᶠ[𝓝 ((Γ) z)]
            m.C := by
          filter_upwards [(isOpen_lt continuous_const
            (contDiff_signedStripTailLength (out)).continuous).mem_nhds hd'] with w hw
          rw [stripTailModelCutoff_eq_one _ _ (by change m.start + 3 < depth w at hw; linarith),
            one_smul]
        rw [h1', one_smul, stripFibreJetField_congr hloc]
        rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      rfl

/-- **The replacement field at one end**: for `η` small, a depth `a ≥ start + 3` and a continuous
symbol field `N`, zero up to depth `a`, of size `≤ (2 ‖J‖² + 1) η`, such that `sym + N` equals the
constant symbol beyond `a + 1`, has identity `∂s` coefficient, a genuine complex structure as `∂t`
coefficient, and is smooth on the deep collar. -/
theorem exists_replacementField {row : ℂ → (V × V × V) →L[ℝ] V}
    (m : EndFrameModel K R δ F i row) {η : ℝ} (hη : 0 < η) (hηJ : ‖m.c.principal 0‖ * η ≤ 1) :
    ∃ (a : ℝ) (N : Point → (V × V × V) →L[ℝ] V), m.start + 3 ≤ a ∧ ContinuousOn N openStrip ∧
      (∀ q ∈ openStrip, ‖N q‖ ≤ (2 * ‖m.c.principal 0‖ ^ 2 + 1) * η) ∧
      (∀ q, depth q ≤ a → N q = 0) ∧
      (∀ q ∈ openStrip, a + 1 ≤ depth q →
        m.sym q + N q = stripTailConstantSymbol (m.c.principal 0)) ∧
      (∀ q b, (m.sym q + N q) (0, b, 0) = b) ∧
      (∀ q ∈ openStrip, m.start < depth q →
        jetPrincipal (m.sym q + N q) * jetPrincipal (m.sym q + N q) = -1) ∧
      ContDiffOn ℝ ∞ (fun q ↦ m.sym q + N q) {q | q ∈ openStrip ∧ m.start < depth q} ∧
      (∀ q ∈ openStrip, a - 1 < depth q →
        m.sym q + N q = replaceJet (m.sym q) (m.c.principal 0) (stripTailModelCutoff (out) a q) ∧
          ‖m.c.principal 0‖ * ‖m.sym q - stripTailConstantSymbol (m.c.principal 0)‖ ≤ 1) ∧
      (∃ θ > (0 : ℝ), (∀ P : V →L[ℝ] V, ‖P - m.c.principal 0‖ ≤ θ →
          ∀ b s, Disjoint (m.c.planes b s) ((m.c.planes b s).map (P : V →ₗ[ℝ] V))) ∧
        ∀ q ∈ openStrip, a - 1 < depth q →
          (2 * ‖m.c.principal 0‖ ^ 2 + 1) *
            ‖m.sym q - stripTailConstantSymbol (m.c.principal 0)‖ ≤ θ / 2) := by
  classical
  obtain ⟨θ, hθ, hmargin⟩ := StripTransverseModel.exists_planes_margin m.c
  set J := m.c.principal 0 with hJdef
  have hJ : J * J = -1 := StripTransverseModel.principal_mul_self m.c
  have hKJ : (0 : ℝ) < 2 * (2 * ‖J‖ ^ 2 + 1) := by positivity
  obtain ⟨L, hL₀⟩ := m.decay (min η (θ / (2 * (2 * ‖J‖ ^ 2 + 1))))
    (lt_min hη (div_pos hθ hKJ))
  have hL : ∀ q ∈ openStrip, L < depth q → ‖m.sym q - stripTailConstantSymbol J‖ ≤ η :=
    fun q hq hl ↦ (hL₀ q hq hl).trans (min_le_left _ _)
  set L' := max L (m.start + 3) with hL'
  set a := L' + 1 with ha
  let β : Point → ℝ := stripTailModelCutoff (out) a
  let N : Point → (V × V × V) →L[ℝ] V := fun q ↦
    if q ∈ openStrip ∧ L' < depth q then replaceJet (m.sym q) J (β q) - m.sym q else 0
  have hLL' : L ≤ L' := le_max_left _ _
  have hs3 : m.start + 3 ≤ L' := le_max_right _ _
  have hstartL : m.start < L' := by linarith
  have hsmall : ∀ q ∈ openStrip, L' < depth q →
      ‖J‖ * ‖m.sym q - stripTailConstantSymbol J‖ ≤ 1 := fun q hq hl ↦
    (mul_le_mul_of_nonneg_left (hL q hq (lt_of_le_of_lt hLL' hl)) (norm_nonneg _)).trans hηJ
  have hβ0 : ∀ q, 0 ≤ β q := fun q ↦ Real.smoothTransition.nonneg _
  have hβ1 : ∀ q, β q ≤ 1 := fun q ↦ Real.smoothTransition.le_one _
  have hN0 : ∀ q, depth q ≤ a → N q = 0 := by
    intro q hq
    simp only [N]
    split_ifs with h
    · have hb : β q = 0 := stripTailModelCutoff_eq_zero _ _ hq
      rw [hb, replaceJet_zero (m.sym_ds q) (m.sym_sq q h.1 (hstartL.trans h.2)) hJ
        (isUnit_replaceJet_frame hJ le_rfl zero_le_one (hsmall q h.1 h.2)), sub_self]
    · rfl
  let U : Set Point := {q | q ∈ openStrip ∧ L' < depth q}
  have hUo : IsOpen U := isOpen_openStrip'.inter
    (isOpen_lt continuous_const (contDiff_signedStripTailLength (out)).continuous)
  have hsymU : ContDiffOn ℝ ∞ m.sym U :=
    m.sym_smooth.mono fun q hq ↦ ⟨hq.1, hstartL.trans hq.2⟩
  have hRU : ContDiffOn ℝ ∞ (fun q ↦ replaceJet (m.sym q) J (β q)) U :=
    contDiffOn_replaceJet hsymU (contDiff_stripTailModelCutoff (out) a).contDiffOn
      fun q hq ↦ isUnit_replaceJet_frame hJ (hβ0 q) (hβ1 q) (hsmall q hq.1 hq.2)
  have hNU : EqOn N (fun q ↦ replaceJet (m.sym q) J (β q) - m.sym q) U := fun q hq ↦ by
    simp only [N, (show q ∈ openStrip ∧ L' < depth q from hq).1, (show q ∈ openStrip ∧ L' < depth q from hq).2, and_self, ↓reduceIte]
  have hdeepOpen : IsOpen {w : Point | depth w < a} :=
    isOpen_lt (contDiff_signedStripTailLength (out)).continuous continuous_const
  refine ⟨a, N, by linarith, ?_, ?_, hN0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases hqa : depth q < a
    · have h0 : N =ᶠ[𝓝 q] fun _ ↦ 0 := by
        filter_upwards [hdeepOpen.mem_nhds hqa] with w hw
        exact hN0 w (le_of_lt hw)
      exact (continuousAt_const.congr h0.symm).continuousWithinAt
    · have hqU : q ∈ U := ⟨hq, by linarith [le_of_not_gt hqa]⟩
      exact (((hRU.sub hsymU).continuousOn.congr hNU).continuousAt
        (hUo.mem_nhds hqU)).continuousWithinAt
  · intro q hq
    by_cases h : q ∈ openStrip ∧ L' < depth q
    · simp only [N, h.1, h.2, and_self, ↓reduceIte]
      exact (norm_replaceJet_sub_le (m.sym_ds q) (m.sym_sq q hq (hstartL.trans h.2)) hJ (hβ0 q)
        (hβ1 q) (hsmall q hq h.2)).trans
        (mul_le_mul_of_nonneg_left (hL q hq (lt_of_le_of_lt hLL' h.2)) (by positivity))
    · simp only [N, h, ↓reduceIte, norm_zero]
      positivity
  · intro q hq hqa
    have hl : L' < depth q := by linarith
    simp only [N, hq, hl, and_self, ↓reduceIte, add_sub_cancel]
    rw [show β q = 1 from stripTailModelCutoff_eq_one _ _ hqa, replaceJet_one _ hJ]
  · intro q b
    simp only [N]
    split_ifs
    · rw [add_sub_cancel]
      exact replaceJet_ds _ _ _ b
    · rw [add_zero]
      exact m.sym_ds q b
  · intro q hq hl
    by_cases h : q ∈ openStrip ∧ L' < depth q
    · simp only [N, h.1, h.2, and_self, ↓reduceIte, add_sub_cancel]
      exact jetPrincipal_replaceJet_mul_self hJ (hβ0 q) (hβ1 q) (hsmall q hq h.2)
    · simp only [N, h, ↓reduceIte, add_zero]
      exact m.sym_sq q hq hl
  · apply contDiffOn_of_locally_contDiffOn
    intro q hq
    by_cases hqa : depth q < a
    · refine ⟨{w | depth w < a}, hdeepOpen, hqa, ?_⟩
      refine (m.sym_smooth.mono inter_subset_left).congr fun w hw ↦ ?_
      simp only [hN0 w (le_of_lt hw.2), add_zero]
    · refine ⟨U, hUo, ⟨hq.1, by linarith [le_of_not_gt hqa]⟩, ?_⟩
      refine (hRU.mono inter_subset_right).congr fun w hw ↦ ?_
      simp only [N, hw.2.1, hw.2.2, and_self, ↓reduceIte, add_sub_cancel]
  · intro q hq hqa
    have hl : L' < depth q := by linarith
    refine ⟨?_, hsmall q hq hl⟩
    show m.sym q + N q = replaceJet (m.sym q) J (β q)
    simp only [N, hq, hl, and_self, ↓reduceIte, add_sub_cancel]
  · refine ⟨θ, hθ, hmargin, fun q hq hqa ↦ ?_⟩
    have hl : L < depth q := by linarith
    have h1 := (hL₀ q hq hl).trans (min_le_right _ _)
    have hpos : (0 : ℝ) < 2 * ‖J‖ ^ 2 + 1 := by positivity
    calc (2 * ‖J‖ ^ 2 + 1) * ‖m.sym q - stripTailConstantSymbol J‖
        ≤ (2 * ‖J‖ ^ 2 + 1) * (θ / (2 * (2 * ‖J‖ ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = θ / 2 := by field_simp

end EndFrameModel

omit [FiniteDimensional ℝ V] in
/-- The a.e. formula of a finite sum of operators acting by rows. -/
theorem ae_sum_apply {ι : Type} (s : Finset ι)
    (P : ι → PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4) (c : ι → ℂ → (V × V × V) →L[ℝ] V)
    (x : PolygonW1p S d F 4)
    (h : ∀ i, (P i x : ℂ → V) =ᵐ[S.measure] fun z ↦ c i z (x.val z)) :
    ((∑ i ∈ s, P i) x : ℂ → V) =ᵐ[S.measure] fun z ↦ (∑ i ∈ s, c i z) (x.val z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_apply]
    filter_upwards [Lp.coeFn_zero (V) 4 S.measure] with z hz
    rw [hz]
    rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, add_apply]
    filter_upwards [Lp.coeFn_add (P a x) ((∑ i ∈ s, P i) x), h a, ih] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]

/-- **Deep replacement (Lemma 2 of C3, generic).** For every `ε > 0` there is a literal operator
`D'` with `‖D' - D‖ ≤ ε` acting by an explicit row `row'` that equals `row` off the deep collars
(depth `> a i` in end `i`), and in the frames `C, T` of every end the deep identity holds with the
replaced symbol `sym' i`: equal to the end symbol up to depth `a i`, to the constant symbol
`∂s + J_i ∂t` beyond `a i + 1`, with identity `∂s` coefficient and a smooth genuine complex
structure as `∂t` coefficient on the whole deep collar. -/
theorem exists_deepReplacement (hS : S.Valid d) (hC : CylindricalOnEnds K S δ)
    (D : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4) (row : ℂ → (V × V × V) →L[ℝ] V)
    (hD : ∀ x : PolygonW1p S d F 4, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ row z (x.val z))
    (m : ∀ i, EndFrameModel K R δ F i row) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D' : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4) (row' : ℂ → (V × V × V) →L[ℝ] V)
      (a : Fin (n + 1) → ℝ) (sym' : Fin (n + 1) → Point → (V × V × V) →L[ℝ] V),
      ‖D' - D‖ ≤ ε ∧
      (∀ x : PolygonW1p S d F 4, (D' x : ℂ → V) =ᵐ[S.measure] fun z ↦ row' z (x.val z)) ∧
      (∀ z, (∀ k, ∀ q ∈ endInterior k, (PolygonData.endChart K k).toFun q = z →
        signedStripTailLength (decide (k = 0)) q ≤ a k) → row' z = row z) ∧
      ∀ k, (m k).start + 3 ≤ a k ∧
        (∀ q ∈ openStrip, (m k).start < signedStripTailLength (decide (k = 0)) q → ∀ j,
          sym' k q (stripFibreJetField (m k).C q j) =
            (m k).T q (row' ((PolygonData.endChart K k).toFun q) j)) ∧
        (∀ q ∈ openStrip, signedStripTailLength (decide (k = 0)) q ≤ a k → sym' k q = (m k).sym q) ∧
        (∀ q ∈ openStrip, a k + 1 ≤ signedStripTailLength (decide (k = 0)) q →
          sym' k q = stripTailConstantSymbol ((m k).c.principal 0)) ∧
        (∀ q b, sym' k q (0, b, 0) = b) ∧
        (∀ q ∈ openStrip, (m k).start < signedStripTailLength (decide (k = 0)) q →
          jetPrincipal (sym' k q) * jetPrincipal (sym' k q) = -1) ∧
        ContDiffOn ℝ ∞ (sym' k)
          {q | q ∈ openStrip ∧ (m k).start < signedStripTailLength (decide (k = 0)) q} ∧
        (∀ q ∈ openStrip, a k - 1 < signedStripTailLength (decide (k = 0)) q →
          sym' k q = replaceJet ((m k).sym q) ((m k).c.principal 0)
            (stripTailModelCutoff (decide (k = 0)) (a k) q) ∧
          ‖(m k).c.principal 0‖ *
            ‖(m k).sym q - stripTailConstantSymbol ((m k).c.principal 0)‖ ≤ 1) ∧
        (∃ θ > (0 : ℝ), (∀ P : V →L[ℝ] V, ‖P - (m k).c.principal 0‖ ≤ θ →
            ∀ b s, Disjoint ((m k).c.planes b s) (((m k).c.planes b s).map (P : V →ₗ[ℝ] V))) ∧
          ∀ q ∈ openStrip, a k - 1 < signedStripTailLength (decide (k = 0)) q →
            (2 * ‖(m k).c.principal 0‖ ^ 2 + 1) *
              ‖(m k).sym q - stripTailConstantSymbol ((m k).c.principal 0)‖ ≤ θ / 2) := by
  classical
  choose c hc0 hcorr using fun k ↦ (m k).exists_correction hS hC
  let J : Fin (n + 1) → V →L[ℝ] V := fun k ↦ (m k).c.principal 0
  let Kc : Fin (n + 1) → ℝ := fun k ↦ (c k + 1) * (2 * ‖J k‖ ^ 2 + 1)
  have hKc : ∀ k, 0 < Kc k := fun k ↦ mul_pos (by linarith [hc0 k]) (by positivity)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  let η : Fin (n + 1) → ℝ := fun k ↦ min (1 / (‖J k‖ + 1)) (ε / ((n + 1) * Kc k))
  have hη : ∀ k, 0 < η k := fun k ↦ lt_min (by positivity) (div_pos hε (mul_pos hn1 (hKc k)))
  have hηJ : ∀ k, ‖J k‖ * η k ≤ 1 := by
    intro k
    have h1 : ‖J k‖ * (1 / (‖J k‖ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)).trans h1
  choose a N ha hNc hNb hN0 hconst hds hsq hsm hrep hmar using
    fun k ↦ (m k).exists_replacementField (hη k) (hηJ k)
  choose P hPn hPx using fun k ↦ hcorr k (N k) (hNc k) ((2 * ‖J k‖ ^ 2 + 1) * η k)
    (by have := hη k; positivity) (hNb k) (fun q hq ↦ hN0 k q (hq.trans (ha k)))
  have hPk : ∀ k, ‖P k‖ ≤ ε / (n + 1) := by
    intro k
    have h1 : η k ≤ ε / ((n + 1) * Kc k) := min_le_right _ _
    have h2 : (n + 1) * Kc k * η k ≤ ε := by
      rw [le_div_iff₀ (mul_pos hn1 (hKc k))] at h1
      linarith
    have h3 : ‖P k‖ ≤ Kc k * η k := by
      refine (hPn k).trans ?_
      have := hη k
      have := hc0 k
      simp only [Kc]
      nlinarith [sq_nonneg ‖J k‖]
    rw [le_div_iff₀ hn1]
    nlinarith
  let Γk : Fin (n + 1) → ℂ → Point := fun k ↦ AffineEndRadii.chartCoordinate R k
  let corr : Fin (n + 1) → ℂ → (V × V × V) →L[ℝ] V := fun k z ↦
    (endImage (PolygonData.endChart K k)).indicator (fun z ↦ ((m k).Ti (Γk k z)).comp
      ((N k (Γk k z)).comp (stripFibreJetField (m k).C (Γk k z)))) z
  have hInv : ∀ k, ∀ q ∈ endInterior k, Γk k ((PolygonData.endChart K k).toFun q) = q := by
    intro k q hq
    simp only [Γk]
    rw [(m k).end_eq (interior_subset (show q ∈ interior (endHalfStrip (decide (k = 0))) from hq))]
    exact R.chartCoordinate_chart k
      (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength k).1 hq).2)
  have hcorr0 : ∀ k z, (∀ q ∈ endInterior k, (PolygonData.endChart K k).toFun q = z →
      signedStripTailLength (decide (k = 0)) q ≤ a k) → corr k z = 0 := by
    intro k z hz
    simp only [corr]
    by_cases hzE : z ∈ endImage (PolygonData.endChart K k)
    · rw [indicator_of_mem hzE]
      rw [endImage_eq_image] at hzE
      obtain ⟨q, hq, rfl⟩ := hzE
      rw [hInv k q hq, hN0 k q (hz q hq rfl)]
      simp
    · rw [indicator_of_notMem hzE]
  let D' := D + ∑ k, P k
  let row' : ℂ → (V × V × V) →L[ℝ] V := fun z ↦ row z + ∑ k, corr k z
  refine ⟨D', row', a, fun k q ↦ (m k).sym q + N k q, ?_, ?_, ?_, fun k ↦ ⟨ha k, ?_, ?_,
    hconst k, hds k, hsq k, hsm k, hrep k, hmar k⟩⟩
  · have h1 : D' - D = ∑ k, P k := by
      change D + ∑ k, P k - D = ∑ k, P k
      abel
    rw [h1]
    calc ‖∑ k, P k‖ ≤ ∑ k, ‖P k‖ := norm_sum_le Finset.univ P
      _ ≤ ∑ _k : Fin (n + 1), ε / (n + 1) := Finset.sum_le_sum fun k _ ↦ hPk k
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
  · intro x
    have hs := ae_sum_apply Finset.univ P corr x (fun k ↦ hPx k x)
    filter_upwards [Lp.coeFn_add (D x) ((∑ k, P k) x), hD x, hs] with z h1 h2 h3
    change ((D + ∑ k, P k) x : ℂ → V) z = _
    rw [add_apply, h1, Pi.add_apply, h2, h3]
    simp only [row', add_apply]
  · intro z hz
    simp only [row']
    rw [Finset.sum_eq_zero fun k _ ↦ hcorr0 k z (hz k), add_zero]
  · intro q hq hl j
    have hpos : 0 < signedEndLength k q := by
      rw [signedEndLength_eq_signedStripTailLength]
      linarith [(m k).start_nonneg]
    have hqI : q ∈ endInterior k := (mem_endInterior_iff_signedEndLength k).2 ⟨hpos, hq⟩
    set z := (PolygonData.endChart K k).toFun q with hzdef
    have hzk : z ∈ endImage (PolygonData.endChart K k) := by
      rw [endImage_eq_image]
      exact ⟨q, hqI, rfl⟩
    have hother : ∀ l, l ≠ k → corr l z = 0 := by
      intro l hl
      simp only [corr]
      rw [indicator_of_notMem]
      intro hzl
      rw [endImage_eq_image] at hzl
      obtain ⟨q', hq', hq'z⟩ := hzl
      exact Set.disjoint_left.mp (K.separatedEnds hl)
        ⟨q', interior_subset (show q' ∈ interior (endHalfStrip (decide (l = 0))) from hq'), hq'z⟩
        ⟨q, interior_subset (show q ∈ interior (endHalfStrip (decide (k = 0))) from hqI), hzdef.symm⟩
    have hsum : ∑ l, corr l z = corr k z :=
      Finset.sum_eq_single k (fun l _ hl ↦ hother l hl) (fun h ↦ absurd (Finset.mem_univ k) h)
    have hck : corr k z = ((m k).Ti q).comp ((N k q).comp (stripFibreJetField (m k).C q)) := by
      simp only [corr]
      rw [indicator_of_mem hzk, hInv k q hqI]
    have hdeep : q ∈ endDeep (decide (k = 0)) (m k).start := ⟨hl, Ioo_subset_Icc_self hq⟩
    simp only [row', hsum, hck, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      map_add, (m k).T_Ti hdeep]
    rw [(m k).deep q hq hl j]
  · intro q hq hqa
    simp only [hN0 k q hqa, add_zero]

end Generic

end JainFirst.Unconditional.Polygon.Capping
