module

public import JainFirst.Unconditional.DiscGaugeClauses.Interfaces
public import JainFirst.Unconditional.DiscWindowData.BoundaryWindows
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# Gauge clauses of minimal-disc buildings: the relative gauge across the node

Blueprint action `ordinary-low-dimensional-compactification--disc-gauge-clauses`.

For a root of domain `d′` with level gauge `levelGauge d d′ c` and a disc vertex with boundary window
`boundaryWindowGauge d σ κ ε` (`κ = 2t₀ - 1`), the relative gauge across the node is the literal
Möbius map (`levelGL_inv_mul_boundaryWindowGL`)

`(levelGL d d′ c)⁻¹ * boundaryWindowGL d σ κ ε = upperGL d′ * shiftGL (σ - c) * rescaleGL κ ε * cayleyGL⁻¹`,

independent of `d`: in the upper half-plane coordinate `ζ` of the disc (`cayleyGL⁻¹`, the node flag
`1` of the disc goes to `∞`) it is `ζ ↦ exp(-π(σ - c)) (κ + ε ζ)` followed by the upper half-plane
chart of `d′`. With `σ_m - c_m → s` and `ε_m → 0⁺`:

* `collapses_levelGauge_symm_boundaryWindowGauge_chart`: every compact set of the sphere off the disc
  flag `1` is eventually mapped into any neighbourhood of `unaryFullStripChart d′ (s, t₀)`
  (because `exp(-π s) κ = stripExp s t₀`, `stripExp_boundaryTime`);
* `collapses_boundaryWindowGauge_symm_levelGauge_chart`: the inverse relative gauge maps every compact
  set off `unaryFullStripChart d′ (s, t₀)` eventually into any neighbourhood of the disc flag `1`.

`unaryStripCoordinate_windowCentre`: the centre of the window (the image of the disc point `-1`, the
point `ζ = 0`) has the strip coordinate `(σ, t₀)` in `d`; so "the centres read in the strip
coordinates of `d_m` differ from `c_m` by a sequence converging to the strip coordinate `(s, t₀)` of
the flag" is exactly `σ_m - c_m → s` (`tendsto_windowCentre_sub_iff`).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscGaugeClauses

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The boundary times -/

/-- The strip exponential at a boundary time `t₀ ∈ {0, 1}` is `exp(-π s)` times the window centre
`2t₀ - 1`. -/
theorem stripExp_boundaryTime {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) (s : ℝ) :
    stripExp s t₀ = ((Real.exp (-Real.pi * s) : ℝ) : ℂ) * ((2 * t₀ - 1 : ℝ) : ℂ) := by
  rcases ht₀ with rfl | rfl
  · have harg : -(Real.pi : ℂ) * stripPoint s 0 = ((-Real.pi * s : ℝ) : ℂ) := by
      simp [stripPoint, Complex.ofReal_mul]
    rw [stripExp, harg, ← Complex.ofReal_exp]
    push_cast
    ring
  · have harg : -(Real.pi : ℂ) * stripPoint s 1 =
        ((-Real.pi * s : ℝ) : ℂ) - (Real.pi : ℂ) * I := by
      push_cast
      simp only [stripPoint, Complex.ofReal_one, one_mul]
      ring
    rw [stripExp, harg, Complex.exp_sub, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, div_neg,
      div_one, neg_neg]
    push_cast
    ring

/-- A boundary time gives a point of the closed strip. -/
theorem mem_closedStrip_boundaryTime {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) (s : ℝ) :
    (s, t₀) ∈ closedStrip := by
  rcases ht₀ with rfl | rfl
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-! ### The rescaling matrix -/

/-- The rescaling fixes `∞`. -/
theorem rescaleGL_smul_infty (κ : ℂ) (ε : ℝ) :
    rescaleGL κ ε • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff]
  unfold rescaleGL
  split_ifs
  · simp
  · rfl

/-- The inverse rescaling fixes `∞`. -/
theorem rescaleGL_inv_smul_infty (κ : ℂ) (ε : ℝ) :
    (rescaleGL κ ε)⁻¹ • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  rw [inv_smul_eq_iff, rescaleGL_smul_infty]

/-- The inverse rescaling is `y ↦ (y - κ) / ε`. -/
theorem rescaleGL_inv_smul_coe (κ : ℂ) {ε : ℝ} (hε : ε ≠ 0) (y : ℂ) :
    (rescaleGL κ ε)⁻¹ • (y : OnePoint ℂ) = (((y - κ) / ε : ℂ) : OnePoint ℂ) := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  rw [inv_smul_eq_iff, rescaleGL_smul_coe κ hε]
  congr 1
  field_simp
  ring

/-! ### The window centre -/

/-- The centre of the boundary window: the image of the disc point `-1` (the point `ζ = 0` of the
upper half-plane coordinate of the disc). -/
def windowCentre (d : PolygonDomain 1) (σ : ℝ) (κ : ℂ) (ε : ℝ) : ℂ :=
  affineRead (boundaryWindowGauge d σ κ ε) (-1)

/-- The boundary window sends the disc point `-1` to the point of strip coordinates `(σ, t₀)`. -/
theorem boundaryWindowGauge_neg_one (d : PolygonDomain 1) (σ : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {ε : ℝ} (hε : ε ≠ 0) :
    boundaryWindowGauge d σ ((2 * t₀ - 1 : ℝ) : ℂ) ε ((-1 : ℂ) : OnePoint ℂ) =
      (unaryFullStripChart d (σ, t₀) : OnePoint ℂ) := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hd : discToUpper (-1) = 0 := by simp [discToUpper]
  rw [boundaryWindowGauge, Diffeomorph.constSmul_apply, boundaryWindowGL, mul_smul, mul_smul,
    mul_smul, cayleyGL_inv_smul_coe h1, hd, rescaleGL_smul_coe _ hε, mul_zero, add_zero,
    shiftGL_smul_coe, ← stripExp_boundaryTime ht₀,
    upperGL_smul_stripExp d (mem_closedStrip_boundaryTime ht₀ σ)]

/-- The window centre has the strip coordinate `(σ, t₀)` in the domain `d`. -/
theorem unaryStripCoordinate_windowCentre (d : PolygonDomain 1) (σ : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {ε : ℝ} (hε : ε ≠ 0) :
    unaryStripCoordinate d (windowCentre d σ ((2 * t₀ - 1 : ℝ) : ℂ) ε) = (σ, t₀) := by
  have h : windowCentre d σ ((2 * t₀ - 1 : ℝ) : ℂ) ε = unaryFullStripChart d (σ, t₀) := by
    rw [windowCentre, affineRead, boundaryWindowGauge_neg_one d σ ht₀ hε]
    rfl
  rw [h, unaryStripCoordinate_chart d (mem_closedStrip_boundaryTime ht₀ σ)]

/-- **Reading of the centre hypothesis.** The window centres, read in the strip coordinates of
`d_m`, differ from `c_m` by a sequence converging to `(s, t₀)` if and only if `σ_m - c_m → s`. -/
theorem tendsto_windowCentre_sub_iff (dseq : ℕ → PolygonDomain 1) (c σ ε : ℕ → ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (hε : ∀ m, ε m ≠ 0) (s : ℝ) :
    Tendsto (fun m ↦ unaryStripCoordinate (dseq m)
        (windowCentre (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)) - (c m, 0)) atTop
        (𝓝 (s, t₀)) ↔
      Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s) := by
  have h : (fun m ↦ unaryStripCoordinate (dseq m)
      (windowCentre (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)) - (c m, 0)) =
      fun m ↦ (σ m - c m, t₀) := by
    funext m
    rw [unaryStripCoordinate_windowCentre _ _ ht₀ (hε m), Prod.mk_sub_mk, sub_zero]
  rw [h, Prod.tendsto_iff]
  simp only [tendsto_const_nhds, and_true]

/-! ### The relative gauges -/

/-- **The relative gauge across the node.** -/
theorem levelGL_inv_mul_boundaryWindowGL (d d' : PolygonDomain 1) (c σ : ℝ) (κ : ℂ) (ε : ℝ) :
    (levelGL d d' c)⁻¹ * boundaryWindowGL d σ κ ε =
      upperGL d' * shiftGL (σ - c) * rescaleGL κ ε * cayleyGL⁻¹ := by
  simp only [levelGL, boundaryWindowGL, _root_.mul_inv_rev, inv_inv]
  rw [← shiftGL_inv_mul]
  group

/-- **The inverse relative gauge across the node.** -/
theorem boundaryWindowGL_inv_mul_levelGL (d d' : PolygonDomain 1) (c σ : ℝ) (κ : ℂ) (ε : ℝ) :
    (boundaryWindowGL d σ κ ε)⁻¹ * levelGL d d' c =
      cayleyGL * (rescaleGL κ ε)⁻¹ * shiftGL (c - σ) * (upperGL d')⁻¹ := by
  simp only [levelGL, boundaryWindowGL, _root_.mul_inv_rev, inv_inv]
  rw [← shiftGL_inv_mul]
  group

/-- The relative gauge as a composite of sphere maps. -/
theorem levelGauge_symm_boundaryWindowGauge (d d' : PolygonDomain 1) (c σ : ℝ) (κ : ℂ) (ε : ℝ)
    (w : OnePoint ℂ) :
    (levelGauge d d' c).symm (boundaryWindowGauge d σ κ ε w) =
      upperGL d' • shiftGL (σ - c) • rescaleGL κ ε • cayleyGL⁻¹ • w := by
  rw [levelGauge_symm_apply', boundaryWindowGauge, Diffeomorph.constSmul_apply, ← mul_smul,
    levelGL_inv_mul_boundaryWindowGL, mul_smul, mul_smul, mul_smul]

/-- The inverse relative gauge as a composite of sphere maps. -/
theorem boundaryWindowGauge_symm_levelGauge (d d' : PolygonDomain 1) (c σ : ℝ) (κ : ℂ) (ε : ℝ)
    (w : OnePoint ℂ) :
    (boundaryWindowGauge d σ κ ε).symm (levelGauge d d' c w) =
      cayleyGL • (rescaleGL κ ε)⁻¹ • shiftGL (c - σ) • (upperGL d')⁻¹ • w := by
  rw [boundaryWindowGauge, Diffeomorph.constSmul_symm_apply, levelGauge_apply, ← mul_smul,
    boundaryWindowGL_inv_mul_levelGL, mul_smul, mul_smul, mul_smul]

/-! ### Collapse of the affine cores -/

/-- The affine core `ζ ↦ exp(-π(σ - c)) (κ + ε ζ)` collapses the sphere off `∞` onto
`exp(-π s) κ` when `σ - c → s` and `ε → 0⁺`. -/
theorem collapses_windowCore {c σ ε : ℕ → ℝ} {s : ℝ} (κ : ℂ) (hε : ∀ m, 0 < ε m)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    Collapses (fun m w ↦ shiftGL (σ m - c m) • rescaleGL κ (ε m) • w) OnePoint.infty
      ((((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ : ℂ) : OnePoint ℂ) := by
  intro K hK hq U hU
  have hsub : K ⊆ range ((↑) : ℂ → OnePoint ℂ) := by
    intro w hw
    induction w using OnePoint.rec with
    | infty => exact absurd rfl (hq hw)
    | coe z => exact ⟨z, rfl⟩
  have hK₀ : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hsub).2 hK
  obtain ⟨R, hR⟩ := hK₀.isBounded.exists_norm_le
  set w₀ : ℂ := ((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ with hw₀
  have hU₀ : ((↑) : ℂ → OnePoint ℂ) ⁻¹' U ∈ 𝓝 w₀ :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU₀
  have hexp : Tendsto (fun m ↦ Real.exp (-Real.pi * (σ m - c m))) atTop
      (𝓝 (Real.exp (-Real.pi * s))) :=
    (Real.continuous_exp.tendsto _).comp (hs.const_mul _)
  have hlim : Tendsto (fun m ↦ ‖((Real.exp (-Real.pi * (σ m - c m)) : ℝ) : ℂ) * κ - w₀‖ +
      Real.exp (-Real.pi * (σ m - c m)) * ε m * (|R| + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ((Real.exp (-Real.pi * (σ m - c m)) : ℝ) : ℂ) * κ) atTop
        (𝓝 w₀) :=
      ((Complex.continuous_ofReal.tendsto _).comp hexp).mul_const κ
    have h2 := (h1.sub_const w₀).norm
    have h3 := (hexp.mul hε0).mul_const (|R| + 1)
    simpa using h2.add h3
  filter_upwards [hlim.eventually (gt_mem_nhds hη)] with m hm w hw
  obtain ⟨ζ, rfl⟩ := hsub hw
  change shiftGL (σ m - c m) • rescaleGL κ (ε m) • (ζ : OnePoint ℂ) ∈ U
  rw [rescaleGL_smul_coe κ (hε m).ne', shiftGL_smul_coe]
  apply hball
  rw [mem_ball, dist_eq_norm]
  have hζ : ‖ζ‖ ≤ |R| + 1 :=
    (hR ζ hw).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  set e : ℝ := Real.exp (-Real.pi * (σ m - c m)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hsplit : (e : ℂ) * (κ + (ε m : ℂ) * ζ) - w₀ = ((e : ℂ) * κ - w₀) + (e : ℂ) * ((ε m : ℂ) * ζ) := by
    ring
  have hnorm : ‖(e : ℂ) * ((ε m : ℂ) * ζ)‖ ≤ e * ε m * (|R| + 1) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos he0, abs_of_pos (hε m), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hζ (mul_pos he0 (hε m)).le
  calc ‖(e : ℂ) * (κ + (ε m : ℂ) * ζ) - w₀‖
      = ‖((e : ℂ) * κ - w₀) + (e : ℂ) * ((ε m : ℂ) * ζ)‖ := by rw [hsplit]
    _ ≤ ‖(e : ℂ) * κ - w₀‖ + ‖(e : ℂ) * ((ε m : ℂ) * ζ)‖ := norm_add_le _ _
    _ ≤ ‖(e : ℂ) * κ - w₀‖ + e * ε m * (|R| + 1) := by gcongr
    _ < η := hm

/-- The inverse affine core `w ↦ (exp(-π(c - σ)) w - κ) / ε` collapses the sphere off
`exp(-π s) κ` onto `∞` when `σ - c → s` and `ε → 0⁺`. -/
theorem collapses_windowCoreInv {c σ ε : ℕ → ℝ} {s : ℝ} (κ : ℂ) (hε : ∀ m, 0 < ε m)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    Collapses (fun m w ↦ (rescaleGL κ (ε m))⁻¹ • shiftGL (c m - σ m) • w)
      ((((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ : ℂ) : OnePoint ℂ) OnePoint.infty := by
  intro K hK hq U hU
  set w₀ : ℂ := ((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ with hw₀
  have hKc : IsClosed (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) :=
    hK.isClosed.preimage OnePoint.continuous_coe
  have h0 : w₀ ∈ (((↑) : ℂ → OnePoint ℂ) ⁻¹' K)ᶜ := fun h ↦ hq h rfl
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl w₀ h0
  obtain ⟨C, ⟨-, hCk⟩, hCU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hU
  obtain ⟨R, hR⟩ := hCk.isBounded.exists_norm_le
  have hP : Tendsto (fun m ↦ ((Real.exp (-Real.pi * (σ m - c m)) : ℝ) : ℂ) * κ) atTop
      (𝓝 w₀) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (hs.const_mul _))).mul_const κ
  have hA : Tendsto (fun m ↦ Real.exp (-Real.pi * (c m - σ m))) atTop
      (𝓝 (Real.exp (Real.pi * s))) := by
    have h : Tendsto (fun m ↦ -Real.pi * (c m - σ m)) atTop (𝓝 (Real.pi * s)) :=
      (hs.const_mul Real.pi).congr fun m ↦ by ring
    exact (Real.continuous_exp.tendsto _).comp h
  set E : ℝ := Real.exp (Real.pi * s) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hβ : 0 < E / 2 * (δ / 2) / (|R| + 1) := by positivity
  filter_upwards [hP.eventually (Metric.ball_mem_nhds w₀ (half_pos hδ)),
    hA.eventually (lt_mem_nhds (half_lt_self hE0)), hε0.eventually (gt_mem_nhds hβ)]
    with m hmP hmA hmε w hw
  induction w using OnePoint.rec with
  | infty =>
    change (rescaleGL κ (ε m))⁻¹ • shiftGL (c m - σ m) • (OnePoint.infty : OnePoint ℂ) ∈ U
    rw [shiftGL_smul_infty, rescaleGL_inv_smul_infty]
    exact hCU (Or.inr rfl)
  | coe z =>
    change (rescaleGL κ (ε m))⁻¹ • shiftGL (c m - σ m) • (z : OnePoint ℂ) ∈ U
    rw [shiftGL_smul_coe, rescaleGL_inv_smul_coe κ (hε m).ne']
    refine hCU (Or.inl ⟨_, fun hC ↦ ?_, rfl⟩)
    set A : ℝ := Real.exp (-Real.pi * (c m - σ m)) with hAdef
    set P : ℝ := Real.exp (-Real.pi * (σ m - c m)) with hPdef
    have hA0 : 0 < A := Real.exp_pos _
    have hAP : (A : ℂ) * (P : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hAdef, hPdef, ← Real.exp_add,
        show -Real.pi * (c m - σ m) + -Real.pi * (σ m - c m) = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    have hzδ : δ ≤ ‖z - w₀‖ := by
      by_contra hlt
      exact hδK (mem_ball.2 (by rw [dist_eq_norm]; exact not_le.1 hlt)) hw
    have hPκ : ‖(P : ℂ) * κ - w₀‖ < δ / 2 := by
      have := mem_ball.1 hmP
      rwa [dist_eq_norm] at this
    have htri : ‖z - w₀‖ ≤ ‖z - (P : ℂ) * κ‖ + ‖(P : ℂ) * κ - w₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hzP : δ / 2 < ‖z - (P : ℂ) * κ‖ := by linarith
    have hkey : (A : ℂ) * z - κ = (A : ℂ) * (z - (P : ℂ) * κ) := by
      linear_combination κ * hAP
    have hnum : ‖(A : ℂ) * z - κ‖ = A * ‖z - (P : ℂ) * κ‖ := by
      rw [hkey, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
    have h1 : E / 2 * (δ / 2) < A * ‖z - (P : ℂ) * κ‖ :=
      mul_lt_mul'' hmA hzP (by positivity) (by positivity)
    have hn := hR _ hC
    have hεne : (ε m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hε m).ne'
    have h2 : ‖(A : ℂ) * z - κ‖ = ‖((A : ℂ) * z - κ) / (ε m : ℂ)‖ * ε m := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε m),
        div_mul_cancel₀ _ (hε m).ne']
    have h3 : ‖((A : ℂ) * z - κ) / (ε m : ℂ)‖ * ε m ≤ (|R| + 1) * ε m :=
      mul_le_mul_of_nonneg_right
        (hn.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))) (hε m).le
    have h4 : ε m * (|R| + 1) < E / 2 * (δ / 2) := (lt_div_iff₀ (by positivity)).1 hmε
    linarith

/-! ### The node collapses -/

/-- **Node collapse at the root.** The relative gauge maps every compact subset of the sphere off
the disc flag `1` eventually into any neighbourhood of `upperGL d′ • exp(-π s) κ`. -/
theorem collapses_levelGauge_symm_boundaryWindowGauge (dseq : ℕ → PolygonDomain 1)
    (d' : PolygonDomain 1) {c σ ε : ℕ → ℝ} {s : ℝ} (κ : ℂ) (hε : ∀ m, 0 < ε m)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    Collapses (fun m w ↦ (levelGauge (dseq m) d' (c m)).symm
        (boundaryWindowGauge (dseq m) (σ m) κ (ε m) w))
      ((1 : ℂ) : OnePoint ℂ)
      (upperGL d' • ((((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ : ℂ) : OnePoint ℂ)) := by
  have hc := (collapses_windowCore κ hε hε0 hs).comp (continuous_gl_smul cayleyGL⁻¹)
    (continuous_gl_smul (upperGL d')) (q' := ((1 : ℂ) : OnePoint ℂ)) (fun w hw ↦ by
      rw [inv_smul_eq_iff, cayleyGL_smul_infty] at hw
      exact hw)
  simpa only [levelGauge_symm_boundaryWindowGauge] using hc

/-- **Node collapse at the disc.** The inverse relative gauge maps every compact subset of the
sphere off `upperGL d′ • exp(-π s) κ` eventually into any neighbourhood of the disc flag `1`. -/
theorem collapses_boundaryWindowGauge_symm_levelGauge (dseq : ℕ → PolygonDomain 1)
    (d' : PolygonDomain 1) {c σ ε : ℕ → ℝ} {s : ℝ} (κ : ℂ) (hε : ∀ m, 0 < ε m)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    Collapses (fun m w ↦ (boundaryWindowGauge (dseq m) (σ m) κ (ε m)).symm
        (levelGauge (dseq m) d' (c m) w))
      (upperGL d' • ((((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ : ℂ) : OnePoint ℂ))
      ((1 : ℂ) : OnePoint ℂ) := by
  have hc := (collapses_windowCoreInv κ hε hε0 hs).comp (continuous_gl_smul (upperGL d')⁻¹)
    (continuous_gl_smul cayleyGL)
    (q' := upperGL d' • ((((Real.exp (-Real.pi * s) : ℝ) : ℂ) * κ : ℂ) : OnePoint ℂ))
    (fun w hw ↦ by
      rw [inv_smul_eq_iff] at hw
      exact hw)
  rw [cayleyGL_smul_infty] at hc
  simpa only [boundaryWindowGauge_symm_levelGauge] using hc

/-- **Node collapse at the root**, at the boundary point `unaryFullStripChart d′ (s, t₀)`. -/
theorem collapses_levelGauge_symm_boundaryWindowGauge_chart (dseq : ℕ → PolygonDomain 1)
    (d' : PolygonDomain 1) {c σ ε : ℕ → ℝ} {s t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    Collapses (fun m w ↦ (levelGauge (dseq m) d' (c m)).symm
        (boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m) w))
      ((1 : ℂ) : OnePoint ℂ) (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) := by
  have h := collapses_levelGauge_symm_boundaryWindowGauge dseq d' ((2 * t₀ - 1 : ℝ) : ℂ) hε hε0 hs
  rwa [← stripExp_boundaryTime ht₀, upperGL_smul_stripExp d' (mem_closedStrip_boundaryTime ht₀ s)]
    at h

/-- **Node collapse at the disc**, off the boundary point `unaryFullStripChart d′ (s, t₀)`. -/
theorem collapses_boundaryWindowGauge_symm_levelGauge_chart (dseq : ℕ → PolygonDomain 1)
    (d' : PolygonDomain 1) {c σ ε : ℕ → ℝ} {s t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 s)) :
    Collapses (fun m w ↦ (boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)).symm
        (levelGauge (dseq m) d' (c m) w))
      (unaryFullStripChart d' (s, t₀) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) := by
  have h := collapses_boundaryWindowGauge_symm_levelGauge dseq d' ((2 * t₀ - 1 : ℝ) : ℂ) hε hε0 hs
  rwa [← stripExp_boundaryTime ht₀, upperGL_smul_stripExp d' (mem_closedStrip_boundaryTime ht₀ s)]
    at h

end JainFirst.Unconditional.DiscGaugeClauses
