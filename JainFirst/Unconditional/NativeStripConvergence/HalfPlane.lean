module

public import JainFirst.Unconditional.NativeStripConvergence.GaugeData
public import JainFirst.Unconditional.NativeStripConvergence.Mobius
public import JainFirst.Unconditional.NativeStripConvergence.Transfer
public import JainFirst.Unconditional.Extraction.UnaryStability
import all JainFirst.Floer.UnaryStripPerturbations
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Native strip convergence: the half-plane coordinates of the gauges

Blueprint action `collar-coverage--native-strip-convergence`.

In the upper half-plane coordinate `upperGL d` of a unary domain `d`, the closed strip goes to the
closed upper half plane minus `0` (`exists_stripExp_eq`), the side `0` to the positive and the side
`1` to the negative real half-line (`side_upper`). `upperRead d` is the affine reading of this
coordinate; it is continuous on the closed upper half plane and sends it minus `0` into the
punctured disc. A gauge `r` of native convergence is a Möbius map `gaugeGL r`; its half-plane
matrix is `levelMatrix d d' r = (upperGL d)⁻¹ * gaugeGL r * upperGL d'`.

The clauses of `ChainGauges` are read in these coordinates: sides go to real points of the right
sign (`eventually_side_value`), the interior point `I` to the closed upper half plane
(`eventually_interior_value`), and puncture convergence becomes convergence of the inverse
matrices at `0` and `∞` (`tendsto_levelMatrix_inv_zero`, `tendsto_levelMatrix_inv_infty`).
-/

@[expose] public noncomputable section

open Filter Function Matrix Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Unconditional.Extraction
open JainFirst.NativeInterface.V2
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The strip exponential -/

theorem stripExp_one (s : ℝ) : stripExp s 1 = ((Real.exp (-Real.pi * s) : ℝ) : ℂ) := by
  rw [stripExp_eq]
  have h : -(Real.pi : ℂ) * ((s : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
      ((-Real.pi * s : ℝ) : ℂ) + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.ofReal_exp]
  ring

theorem stripExp_zero (s : ℝ) : stripExp s 0 = -((Real.exp (-Real.pi * s) : ℝ) : ℂ) := by
  rw [stripExp_eq]
  have h : -(Real.pi : ℂ) * ((s : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = ((-Real.pi * s : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.ofReal_exp]

theorem stripExp_ne_zero (s t : ℝ) : stripExp s t ≠ 0 := by
  rw [stripExp_eq]
  exact neg_ne_zero.2 (Complex.exp_ne_zero _)

theorem continuous_stripExp_complex :
    Continuous (fun z : ℂ ↦ stripExp z.re z.im) := by
  have : (fun z : ℂ ↦ stripExp z.re z.im) =
      fun z : ℂ ↦ -Complex.exp (-(Real.pi : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) := by
    funext z
    exact stripExp_eq _ _
  rw [this]
  fun_prop

/-- Every point of the closed upper half plane other than `0` is a strip exponential. -/
theorem exists_stripExp_eq {w : ℂ} (hw : 0 ≤ w.im) (h0 : w ≠ 0) :
    ∃ p ∈ closedStrip, stripExp p.1 p.2 = w := by
  have harg0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.2 hw
  have hargπ : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
  refine ⟨(-Real.log ‖w‖ / Real.pi, 1 - Complex.arg w / Real.pi), ?_, ?_⟩
  · change 1 - Complex.arg w / Real.pi ∈ Icc (0 : ℝ) 1
    constructor
    · rw [sub_nonneg, div_le_one Real.pi_pos]; exact hargπ
    · have : 0 ≤ Complex.arg w / Real.pi := div_nonneg harg0 Real.pi_pos.le
      linarith
  · rw [stripExp_eq]
    have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 h0
    have h : -(Real.pi : ℂ) * (((-Real.log ‖w‖ / Real.pi : ℝ) : ℂ) +
        ((1 - Complex.arg w / Real.pi : ℝ) : ℂ) * Complex.I) =
        ((Real.log ‖w‖ : ℝ) : ℂ) + (Complex.arg w : ℂ) * Complex.I +
          -((Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I,
      ← Complex.ofReal_exp, Real.exp_log hn]
    have := Complex.norm_mul_exp_arg_mul_I w
    linear_combination this

/-! ### The half-plane coordinate of a unary domain -/

/-- The half-plane coordinate of a unary domain, as a sphere automorphism. -/
def upperGauge (d : PolygonDomain 1) : SphereAutomorphism :=
  Diffeomorph.constSmul 𝓘(ℂ) ∞ (upperGL d)

theorem upperGauge_apply (d : PolygonDomain 1) (w : OnePoint ℂ) :
    upperGauge d w = upperGL d • w := by
  rw [upperGauge, Diffeomorph.constSmul_apply]

/-- The affine reading of the half-plane coordinate. -/
def upperRead (d : PolygonDomain 1) : ℂ → ℂ := affineRead (upperGauge d)

theorem upperGL_smul_coe_of_im_nonneg (d : PolygonDomain 1) {w : ℂ} (hw : 0 ≤ w.im) :
    upperGL d • (w : OnePoint ℂ) = ((upperRead d w : ℂ) : OnePoint ℂ) := by
  have hfin : ∃ z : ℂ, upperGL d • (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
    by_cases h0 : w = 0
    · exact ⟨_, by rw [h0, upperGL_smul_zero]⟩
    · obtain ⟨p, hp, rfl⟩ := exists_stripExp_eq hw h0
      exact ⟨_, upperGL_smul_stripExp d hp⟩
  obtain ⟨z, hz⟩ := hfin
  rw [hz, upperRead, affineRead, upperGauge_apply, hz]
  rfl

theorem upperRead_stripExp (d : PolygonDomain 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    upperRead d (stripExp p.1 p.2) = unaryFullStripChart d p := by
  have h := upperGL_smul_coe_of_im_nonneg d (stripExp_im_nonneg (s := p.1) hp)
  rw [upperGL_smul_stripExp d hp] at h
  exact (OnePoint.coe_injective h).symm

theorem upperRead_mem_surface (d : PolygonDomain 1) {w : ℂ} (hw : 0 ≤ w.im) (h0 : w ≠ 0) :
    upperRead d w ∈ d.surface := by
  obtain ⟨p, hp, rfl⟩ := exists_stripExp_eq hw h0
  rw [upperRead_stripExp d hp]
  exact (unaryFullStripChart_bijOn d).mapsTo hp

theorem continuousOn_upperRead (d : PolygonDomain 1) :
    ContinuousOn (upperRead d) {w : ℂ | 0 ≤ w.im} := by
  intro w hw
  have hfin : upperGauge d (w : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [upperGauge_apply, upperGL_smul_coe_of_im_nonneg d hw]
    exact OnePoint.coe_ne_infty _
  exact (contDiffAt_affineRead (upperGauge d) hfin).continuousAt.continuousWithinAt

/-- A side point is a real point of the half-plane coordinate, positive on the side `0` and
negative on the side `1`. -/
theorem side_upper (d : PolygonDomain 1) (j : Fin 2) {ζ : ℂ} (hζ : ζ ∈ d.side j) :
    ∃ x : ℝ, (upperGL d)⁻¹ • (ζ : OnePoint ℂ) = ((x : ℂ) : OnePoint ℂ) ∧
      (j = 0 → 0 < x) ∧ (j = 1 → x < 0) := by
  have hs := PolygonDomain.side_subset_surface d j hζ
  set p := unaryStripCoordinate d ζ
  have hp : p ∈ closedStrip := unaryStripCoordinate_mem d hs
  have hχ : unaryFullStripChart d p = ζ := unaryStripChart_coordinate d hs
  have hinv : (upperGL d)⁻¹ • (ζ : OnePoint ℂ) = (stripExp p.1 p.2 : OnePoint ℂ) := by
    rw [← hχ]
    exact upperGL_inv_smul_chart d hp
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have ht : p.2 = 1 := unaryTime_onSide_zero d hζ
    refine ⟨Real.exp (-Real.pi * p.1), ?_, fun _ ↦ Real.exp_pos _, fun h ↦ absurd h (by decide)⟩
    rw [hinv, ht, stripExp_one]
  · have ht : p.2 = 0 := unaryTime_onSide_one d hζ
    refine ⟨-Real.exp (-Real.pi * p.1), ?_, fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    · rw [hinv, ht, stripExp_zero]
      push_cast
      rfl
    · exact neg_neg_of_pos (Real.exp_pos _)

/-- Side points are not `0`. -/
theorem side_ne_zero (d : PolygonDomain 1) (j : Fin 2) {ζ : ℂ} (hζ : ζ ∈ d.side j) : ζ ≠ 0 := by
  obtain ⟨t, -, rfl⟩ := hζ
  exact Complex.exp_ne_zero _

/-! ### Gauges as Möbius matrices -/

/-- The Möbius matrix of a sphere automorphism. -/
def gaugeGL (r : SphereAutomorphism) : GL (Fin 2) ℂ := (r.exists_coe_eq_smul (by simp)).choose

theorem gaugeGL_apply (r : SphereAutomorphism) (w : OnePoint ℂ) : r w = gaugeGL r • w :=
  congrFun (r.exists_coe_eq_smul (by simp)).choose_spec w

theorem gaugeGL_symm_apply (r : SphereAutomorphism) (w : OnePoint ℂ) :
    r.symm w = (gaugeGL r)⁻¹ • w := by
  rw [eq_inv_smul_iff, ← gaugeGL_apply, Diffeomorph.apply_symm_apply]

/-- The half-plane matrix of a gauge from the domain `d'` of a level to the domain `d`. -/
def levelMatrix (d d' : PolygonDomain 1) (r : SphereAutomorphism) : GL (Fin 2) ℂ :=
  (upperGL d)⁻¹ * gaugeGL r * upperGL d'

theorem levelMatrix_smul (d d' : PolygonDomain 1) (r : SphereAutomorphism) (w : OnePoint ℂ) :
    levelMatrix d d' r • w = (upperGL d)⁻¹ • r (upperGL d' • w) := by
  rw [levelMatrix, mul_smul, mul_smul, gaugeGL_apply]

theorem levelMatrix_inv_smul (d d' : PolygonDomain 1) (r : SphereAutomorphism)
    (w : OnePoint ℂ) :
    (levelMatrix d d' r)⁻¹ • w = (upperGL d')⁻¹ • r.symm (upperGL d • w) := by
  rw [levelMatrix, gaugeGL_symm_apply]
  simp only [_root_.mul_inv_rev, inv_inv, mul_smul]

/-! ### Reading the gauge clauses in half-plane coordinates -/

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O}

/-- A side point of a level goes, eventually, to a real point of the right sign. -/
theorem eventually_side_value {N : ℕ} {y : Fin (N + 2) → D.Generators a b}
    {v : ChainLevels D y}
    {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0)}
    {r : Fin (N + 1) → ℕ → SphereAutomorphism} (hG : ChainGauges (I := I) y v u r)
    (i : Fin (N + 1)) (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hside : unaryFullStripChart (v i).val.1 p ∈ (v i).val.1.side j) :
    ∀ᶠ m in atTop, ∃ (j' : Fin 2) (x : ℝ),
      Floer.FloerGeometry.sideLabels ![a, b] j' = Floer.FloerGeometry.sideLabels ![a, b] j ∧
      levelMatrix (u m).val.1 (v i).val.1 (r i m) • ((stripExp p.1 p.2 : ℂ) : OnePoint ℂ) =
        ((x : ℂ) : OnePoint ℂ) ∧ (j' = 0 → 0 < x) ∧ (j' = 1 → x < 0) := by
  have h := hG.side i j {unaryFullStripChart (v i).val.1 p} isCompact_singleton
    (singleton_subset_iff.2 hside)
  filter_upwards [h] with m hm
  obtain ⟨j', hj', hmem⟩ := hm _ rfl
  set ζ := ((r i m (unaryFullStripChart (v i).val.1 p : OnePoint ℂ)).elim 0 id)
  have hfin : r i m (unaryFullStripChart (v i).val.1 p : OnePoint ℂ) = (ζ : OnePoint ℂ) := by
    cases hr : r i m (unaryFullStripChart (v i).val.1 p : OnePoint ℂ) with
    | infty =>
      exfalso
      have h0 : ζ = 0 := by simp only [ζ, hr]; rfl
      exact side_ne_zero _ j' hmem h0
    | coe z => simp only [ζ, hr]; rfl
  obtain ⟨x, hx, hx0, hx1⟩ := side_upper (u m).val.1 j' hmem
  refine ⟨j', x, hj', ?_, hx0, hx1⟩
  rw [levelMatrix_smul, upperGL_smul_stripExp _ hp, hfin, hx]

/-- The interior point `I` of a level goes, eventually, into the closed upper half plane. -/
theorem eventually_interior_value {N : ℕ} {y : Fin (N + 2) → D.Generators a b}
    {v : ChainLevels D y}
    {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0)}
    {r : Fin (N + 1) → ℕ → SphereAutomorphism} (hG : ChainGauges (I := I) y v u r)
    (i : Fin (N + 1)) :
    ∀ᶠ m in atTop, ∃ ζ : ℂ,
      levelMatrix (u m).val.1 (v i).val.1 (r i m) • ((Complex.I : ℂ) : OnePoint ℂ) =
        (ζ : OnePoint ℂ) ∧ 0 ≤ ζ.im := by
  have hp : ((0 : ℝ), (1 / 2 : ℝ)) ∈ closedStrip := by
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    constructor <;> norm_num
  have hsurf := (unaryFullStripChart_bijOn (v i).val.1).mapsTo hp
  have h := hG.domain i {unaryFullStripChart (v i).val.1 (0, 1 / 2)} isCompact_singleton
    (singleton_subset_iff.2 hsurf)
  filter_upwards [h] with m hm
  obtain ⟨z, hz, hze⟩ := hm _ rfl
  have hval : levelMatrix (u m).val.1 (v i).val.1 (r i m) • ((Complex.I : ℂ) : OnePoint ℂ) =
      (upperGL (u m).val.1)⁻¹ • (z : OnePoint ℂ) := by
    rw [levelMatrix_smul, ← stripExp_zero_half, upperGL_smul_stripExp _ hp, ← hze]
  have hfin : ∃ ζ : ℂ, (upperGL (u m).val.1)⁻¹ • (z : OnePoint ℂ) = (ζ : OnePoint ℂ) := by
    cases hc : (upperGL (u m).val.1)⁻¹ • (z : OnePoint ℂ) with
    | infty =>
      exfalso
      rw [inv_smul_eq_iff, upperGL_smul_infty] at hc
      exact hz.2 ⟨0, (OnePoint.coe_injective hc).symm⟩
    | coe ζ => exact ⟨ζ, rfl⟩
  obtain ⟨ζ, hζ⟩ := hfin
  refine ⟨ζ, hval.trans hζ, upperGL_im_nonneg (u m).val.1 ?_⟩
  rw [← hζ, smul_inv_smul]
  exact ⟨z, hz, rfl⟩

/-- Convergence of the puncture `1` under the inverse gauges is convergence of the inverse
half-plane matrices at `0`. -/
theorem tendsto_levelMatrix_inv_zero {dseq : ℕ → PolygonDomain 1} {d' : PolygonDomain 1}
    {r : ℕ → SphereAutomorphism}
    (h : Tendsto (fun m ↦ (r m).symm ((dseq m).puncture 1 : OnePoint ℂ)) atTop
      (𝓝 (d'.puncture 1 : OnePoint ℂ))) :
    Tendsto (fun m ↦ (levelMatrix (dseq m) d' (r m))⁻¹ • ((0 : ℂ) : OnePoint ℂ)) atTop
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  have hc := ((continuous_gl_smul (upperGL d')⁻¹).tendsto _).comp h
  rw [← upperGL_smul_zero d', inv_smul_smul] at hc
  refine hc.congr fun m ↦ ?_
  simp only [Function.comp_apply]
  rw [levelMatrix_inv_smul, upperGL_smul_zero]

/-- Convergence of the puncture `0` under the inverse gauges is convergence of the inverse
half-plane matrices at `∞`. -/
theorem tendsto_levelMatrix_inv_infty {dseq : ℕ → PolygonDomain 1} {d' : PolygonDomain 1}
    {r : ℕ → SphereAutomorphism}
    (h : Tendsto (fun m ↦ (r m).symm ((dseq m).puncture 0 : OnePoint ℂ)) atTop
      (𝓝 (d'.puncture 0 : OnePoint ℂ))) :
    Tendsto (fun m ↦ (levelMatrix (dseq m) d' (r m))⁻¹ • (OnePoint.infty : OnePoint ℂ)) atTop
      (𝓝 OnePoint.infty) := by
  have hc := ((continuous_gl_smul (upperGL d')⁻¹).tendsto _).comp h
  rw [← upperGL_smul_infty d', inv_smul_smul] at hc
  refine hc.congr fun m ↦ ?_
  simp only [Function.comp_apply]
  rw [levelMatrix_inv_smul, upperGL_smul_infty]

end JainFirst.Unconditional.NativeStripConvergence
