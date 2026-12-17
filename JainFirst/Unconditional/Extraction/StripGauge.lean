module

public import JainFirst.Floer.UnaryStripSides
public import JainFirst.Floer.StableDiscs
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.UnaryStripPerturbations
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Gate 3, package G3-E1b: Möbius gauges of strip translations on the original domains

A level of a broken unary limit lives in translated strip coordinates. `ParametrizedConverges`
needs, instead, holomorphic reparametrizations `r m : SphereAutomorphism` of the original marked
domains. For two unary domains `d`, `d'` and a length `c`, `levelGauge d d' c` is the literal
Möbius map

`(upper half-plane chart of d) ∘ (w ↦ exp(-π c) w) ∘ (upper half-plane chart of d')⁻¹`,

an element of `GL(2, ℂ)` acting on the Riemann sphere. It satisfies, exactly:

* `levelGauge_chart`: `levelGauge d d' c (χ_{d'} p) = χ_d (p.1 + c, p.2)` on the closed strip,
  where `χ_d = unaryFullStripChart d`;
* `levelGauge_puncture`: it maps the punctures of `d'` to those of `d`;
* `levelGauge_symm_apply`: `(levelGauge d d₁ c₁)⁻¹ ∘ levelGauge d d₂ c₂ = levelGauge d₁ d₂ (c₂ - c₁)`;
* `collapses_levelGauge_atTop`, `collapses_levelGauge_atBot`: for `c → ±∞` the gauge collapses
  every compact subset of the sphere off one puncture into any neighbourhood of the other one.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Möbius matrices -/

/-- The affine formula of a Möbius matrix away from its pole. -/
theorem gl_smul_coe {g : GL (Fin 2) ℂ} {k : ℂ} (h : g 1 0 * k + g 1 1 ≠ 0) :
    g • (k : OnePoint ℂ) = (((g 0 0 * k + g 0 1) / (g 1 0 * k + g 1 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, ite_eq_right h]

/-- The Cayley matrix `w ↦ (w - I) / (w + I)`. -/
def cayleyGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, -I; 1, I] (by
    have h : (!![1, -I; 1, I] : Matrix (Fin 2) (Fin 2) ℂ).det = 2 * I := by
      simp [Matrix.det_fin_two_of]
      ring
    rw [h]
    exact mul_ne_zero two_ne_zero I_ne_zero)

theorem cayleyGL_smul_coe {w : ℂ} (hw : 0 ≤ w.im) :
    cayleyGL • (w : OnePoint ℂ) = (((w - I) / (w + I) : ℂ) : OnePoint ℂ) := by
  have hne : cayleyGL 1 0 * w + cayleyGL 1 1 ≠ 0 := by
    change 1 * w + I ≠ 0
    rw [one_mul]
    exact add_I_ne_zero_of_im_nonneg hw
  rw [gl_smul_coe hne]
  change (((1 * w + -I) / (1 * w + I) : ℂ) : OnePoint ℂ) = _
  congr 2 <;> ring

theorem cayleyGL_smul_infty : cayleyGL • (OnePoint.infty : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  have h : cayleyGL 1 0 = 1 := rfl
  have h' : cayleyGL 0 0 = 1 := rfl
  rw [ite_eq_right (by rw [h]; exact one_ne_zero), h, h', div_one]

/-- A disc automorphism is the restriction of a Möbius matrix with no pole on the closed disc. -/
theorem exists_discGL (f : DiscAutomorphism) :
    ∃ g : GL (Fin 2) ℂ, ∀ z ∈ closedDisc,
      g 1 0 * z + g 1 1 ≠ 0 ∧ g • (z : OnePoint ℂ) = (f.toFun z : OnePoint ℂ) := by
  obtain ⟨c, a, ha⟩ := f.exists_blaschkeFactor
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(c : ℂ), -(c : ℂ) * (a : ℂ); -(starRingEnd ℂ) (a : ℂ), 1]
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - (starRingEnd ℂ) (a : ℂ) * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz a.norm_lt_one
  have hdet : A.det ≠ 0 := by
    have hd : A.det = (c : ℂ) * (1 - (starRingEnd ℂ) (a : ℂ) * (a : ℂ)) := by
      simp [A, Matrix.det_fin_two]
      ring
    rw [hd]
    exact mul_ne_zero (Circle.coe_ne_zero c) (hn (a : ℂ) a.norm_lt_one.le)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hdet, fun z hz ↦ ?_⟩
  have hd : (GeneralLinearGroup.mkOfDetNeZero A hdet) 1 0 * z +
      (GeneralLinearGroup.mkOfDetNeZero A hdet) 1 1 ≠ 0 := by
    change (-(starRingEnd ℂ) (a : ℂ)) * z + 1 ≠ 0
    rw [neg_mul, neg_add_eq_sub]
    exact hn z (mem_closedBall_zero_iff.1 hz)
  refine ⟨hd, ?_⟩
  rw [gl_smul_coe hd]
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  rw [ha hz]
  change ((c : ℂ) * z + -(c : ℂ) * (a : ℂ)) / (-(starRingEnd ℂ) (a : ℂ) * z + 1) =
    (c : ℂ) * blaschkeFactor (a : ℂ) z
  rw [blaschkeFactor_of_norm_lt_one a.norm_lt_one]
  simp only [neg_mul, neg_add_eq_sub]
  rw [← mul_div_assoc]
  congr 1
  ring

/-- The chosen Möbius matrix of a disc automorphism. -/
def discGL (f : DiscAutomorphism) : GL (Fin 2) ℂ := (exists_discGL f).choose

theorem discGL_denom (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    discGL f 1 0 * z + discGL f 1 1 ≠ 0 :=
  ((exists_discGL f).choose_spec z hz).1

theorem discGL_smul (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    discGL f • (z : OnePoint ℂ) = (f.toFun z : OnePoint ℂ) :=
  ((exists_discGL f).choose_spec z hz).2

/-- The diagonal matrix of the scaling `w ↦ exp(-π c) w`, i.e. the strip translation by `c`
in the exponential coordinate `stripExp`. -/
def shiftGL (c : ℝ) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![(Real.exp (-Real.pi * c) : ℂ), 0; 0, 1] (by
    simp [Matrix.det_fin_two_of])

theorem shiftGL_smul_coe (c : ℝ) (w : ℂ) :
    shiftGL c • (w : OnePoint ℂ) = (((Real.exp (-Real.pi * c) : ℂ) * w : ℂ) : OnePoint ℂ) := by
  have hne : shiftGL c 1 0 * w + shiftGL c 1 1 ≠ 0 := by
    change 0 * w + 1 ≠ 0
    simp
  rw [gl_smul_coe hne]
  change ((((Real.exp (-Real.pi * c) : ℂ) * w + 0) / (0 * w + 1) : ℂ) : OnePoint ℂ) = _
  simp

theorem shiftGL_smul_infty (c : ℝ) :
    shiftGL c • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff]
  rfl

theorem shiftGL_inv_mul (a b : ℝ) : (shiftGL a)⁻¹ * shiftGL b = shiftGL (b - a) := by
  rw [inv_mul_eq_iff_eq_mul]
  apply Units.ext
  change !![(Real.exp (-Real.pi * b) : ℂ), 0; 0, 1] =
    !![(Real.exp (-Real.pi * a) : ℂ), 0; 0, 1] * !![(Real.exp (-Real.pi * (b - a)) : ℂ), 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Strip translation is multiplication by `exp(-π c)` in the exponential coordinate. -/
theorem stripExp_add (s c t : ℝ) :
    stripExp (s + c) t = (Real.exp (-Real.pi * c) : ℂ) * stripExp s t := by
  have h := stripExp_translate (Real.exp_pos (-Real.pi * c)) s t
  rw [Real.log_exp] at h
  have he : -(-Real.pi * c) / Real.pi = c := by field_simp [Real.pi_ne_zero]
  rwa [he] at h

/-! ### Upper half-plane charts of the unary domains -/

/-- The upper half-plane coordinate of a unary domain: `stripExp p ↦ χ_d p`. -/
def upperGL (d : PolygonDomain 1) : GL (Fin 2) ℂ := discGL (normalizeUnaryDomain d) * cayleyGL

theorem upperGL_smul_stripExp (d : PolygonDomain 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    upperGL d • (stripExp p.1 p.2 : OnePoint ℂ) = (unaryFullStripChart d p : OnePoint ℂ) := by
  have hi : 0 ≤ (stripExp p.1 p.2).im := stripExp_im_nonneg hp
  rw [upperGL, mul_smul, cayleyGL_smul_coe hi,
    discGL_smul _ (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hi).1]
  rfl

theorem upperGL_smul_zero (d : PolygonDomain 1) :
    upperGL d • ((0 : ℂ) : OnePoint ℂ) = (d.puncture 1 : OnePoint ℂ) := by
  have h₀ : (-1 : ℂ) ∈ closedDisc := by simp
  rw [upperGL, mul_smul, cayleyGL_smul_coe (by simp)]
  have hm : ((0 : ℂ) - I) / (0 + I) = -1 := by
    rw [zero_sub, zero_add, neg_div, div_self I_ne_zero]
  rw [hm, discGL_smul _ h₀, ← puncture_one, normalizeUnaryDomain_puncture]

theorem upperGL_smul_infty (d : PolygonDomain 1) :
    upperGL d • (OnePoint.infty : OnePoint ℂ) = (d.puncture 0 : OnePoint ℂ) := by
  have h₁ : (1 : ℂ) ∈ closedDisc := by simp
  rw [upperGL, mul_smul, cayleyGL_smul_infty, discGL_smul _ h₁, ← puncture_zero,
    normalizeUnaryDomain_puncture]

theorem upperGL_inv_smul_chart (d : PolygonDomain 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (upperGL d)⁻¹ • (unaryFullStripChart d p : OnePoint ℂ) = (stripExp p.1 p.2 : OnePoint ℂ) := by
  rw [inv_smul_eq_iff, upperGL_smul_stripExp d hp]

/-! ### The level gauge -/

/-- The Möbius matrix of the strip translation by `c` from the domain `d'` to the domain `d`. -/
def levelGL (d d' : PolygonDomain 1) (c : ℝ) : GL (Fin 2) ℂ :=
  upperGL d * shiftGL c * (upperGL d')⁻¹

/-- **The level gauge**: the literal sphere automorphism realizing the strip translation by `c`
from the original domain `d'` of a limit level to the original domain `d` of the sequence. -/
def levelGauge (d d' : PolygonDomain 1) (c : ℝ) : SphereAutomorphism :=
  Diffeomorph.constSmul 𝓘(ℂ) ∞ (levelGL d d' c)

theorem levelGauge_apply (d d' : PolygonDomain 1) (c : ℝ) (w : OnePoint ℂ) :
    levelGauge d d' c w = levelGL d d' c • w := by
  rw [levelGauge, Diffeomorph.constSmul_apply]

theorem levelGauge_symm_apply' (d d' : PolygonDomain 1) (c : ℝ) (w : OnePoint ℂ) :
    (levelGauge d d' c).symm w = (levelGL d d' c)⁻¹ • w := by
  rw [levelGauge, Diffeomorph.constSmul_symm_apply]

/-- The gauge is the strip translation in the two strip charts, on the whole closed strip. -/
theorem levelGauge_chart (d d' : PolygonDomain 1) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    levelGauge d d' c (unaryFullStripChart d' p : OnePoint ℂ) =
      (unaryFullStripChart d (p.1 + c, p.2) : OnePoint ℂ) := by
  have hp' : (p.1 + c, p.2) ∈ closedStrip := hp
  have h₁ := upperGL_inv_smul_chart d' hp
  have h₂ := upperGL_smul_stripExp d hp'
  rw [levelGauge_apply, levelGL, mul_smul, mul_smul, h₁, shiftGL_smul_coe, ← stripExp_add]
  exact h₂

/-- The gauge maps each puncture of `d'` to the same puncture of `d`. -/
theorem levelGauge_puncture (d d' : PolygonDomain 1) (c : ℝ) (i : Fin 2) :
    levelGauge d d' c (d'.puncture i : OnePoint ℂ) = (d.puncture i : OnePoint ℂ) := by
  rw [levelGauge_apply, levelGL, mul_smul, mul_smul]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [← upperGL_smul_infty d', inv_smul_smul, shiftGL_smul_infty, upperGL_smul_infty]
  · rw [← upperGL_smul_zero d', inv_smul_smul, shiftGL_smul_coe, mul_zero, upperGL_smul_zero]

theorem levelGauge_symm_puncture (d d' : PolygonDomain 1) (c : ℝ) (i : Fin 2) :
    (levelGauge d d' c).symm (d.puncture i : OnePoint ℂ) = (d'.puncture i : OnePoint ℂ) := by
  rw [← levelGauge_puncture d d' c i, Diffeomorph.symm_apply_apply]

/-- Relative gauge of two levels against the same domain. -/
theorem levelGauge_symm_apply (d d₁ d₂ : PolygonDomain 1) (c₁ c₂ : ℝ) (w : OnePoint ℂ) :
    (levelGauge d d₁ c₁).symm (levelGauge d d₂ c₂ w) = levelGauge d₁ d₂ (c₂ - c₁) w := by
  rw [levelGauge_symm_apply', levelGauge_apply, levelGauge_apply, ← mul_smul]
  congr 1
  simp only [levelGL, _root_.mul_inv_rev, inv_inv]
  rw [← shiftGL_inv_mul]
  group

/-- The gauge maps the punctured disc of `d'` into the punctured disc of `d`. -/
theorem levelGauge_mapsTo_surface (d d' : PolygonDomain 1) (c : ℝ) :
    MapsTo (levelGauge d d' c) ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface)
      ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, rfl⟩ := (unaryFullStripChart_bijOn d').surjOn hz
  exact ⟨_, (unaryFullStripChart_bijOn d).mapsTo (show (p.1 + c, p.2) ∈ closedStrip from hp),
    (levelGauge_chart d d' c hp).symm⟩

/-- On the punctured disc the gauge has an affine value, read off in strip coordinates. -/
theorem levelGauge_coe_surface (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ} (hz : z ∈ d'.surface) :
    levelGauge d d' c (z : OnePoint ℂ) =
      (unaryFullStripChart d ((unaryStripCoordinate d' z).1 + c,
        (unaryStripCoordinate d' z).2) : OnePoint ℂ) := by
  conv_lhs => rw [← unaryStripChart_coordinate d' hz]
  exact levelGauge_chart d d' c (unaryStripCoordinate_mem d' hz)

/-! ### Collapse of relative gauges -/

/-- A sequence of maps of the sphere collapses from `q` to `p`: every compact set off `q` is
eventually mapped into any neighbourhood of `p` (the shape of the node and breaking clauses of
`NativeInterface.V2.ParametrizedConverges`). -/
def Collapses (g : ℕ → OnePoint ℂ → OnePoint ℂ) (q p : OnePoint ℂ) : Prop :=
  ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ → ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop, MapsTo (g m) K U

/-- Collapse is preserved by continuous pre- and post-composition. -/
theorem Collapses.comp {g : ℕ → OnePoint ℂ → OnePoint ℂ} {q p q' : OnePoint ℂ}
    (h : Collapses g q p) {A B : OnePoint ℂ → OnePoint ℂ} (hA : Continuous A) (hB : Continuous B)
    (hq : ∀ w, A w = q → w = q') :
    Collapses (fun m w ↦ B (g m (A w))) q' (B p) := by
  intro K hK hK' U hU
  have hAK : A '' K ⊆ {q}ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ he
    exact hK' hw (hq w he)
  filter_upwards [h _ (hK.image hA) hAK _ (hB.continuousAt.preimage_mem_nhds hU)] with m hm w hw
  exact hm (mem_image_of_mem A hw)

theorem continuous_gl_smul (g : GL (Fin 2) ℂ) : Continuous (fun w : OnePoint ℂ ↦ g • w) := by
  have h := (Diffeomorph.constSmul 𝓘(ℂ) ∞ g : SphereAutomorphism).continuous
  rwa [Diffeomorph.coe_constSmul] at h

/-- Scaling by `exp(-π c)` with `c → +∞` collapses the sphere off `∞` to `0`. -/
theorem collapses_shiftGL_atTop {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Collapses (fun m w ↦ shiftGL (c m) • w) OnePoint.infty ((0 : ℂ) : OnePoint ℂ) := by
  intro K hK hq U hU
  have hsub : K ⊆ range ((↑) : ℂ → OnePoint ℂ) := by
    intro w hw
    induction w using OnePoint.rec with
    | infty => exact absurd rfl (hq hw)
    | coe z => exact ⟨z, rfl⟩
  have hK₀ : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hsub).2 hK
  obtain ⟨R, hR⟩ := hK₀.isBounded.exists_norm_le
  have hU₀ : ((↑) : ℂ → OnePoint ℂ) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU₀
  have hexp : Tendsto (fun m ↦ Real.exp (-Real.pi * c m)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h := tendsto_neg_atTop_atBot.comp (hc.const_mul_atTop Real.pi_pos)
    refine h.congr fun m ↦ ?_
    simp [neg_mul]
  have hR₁ : 0 < |R| + 1 := by positivity
  filter_upwards [hexp.eventually (gt_mem_nhds (div_pos hε hR₁))] with m hm w hw
  obtain ⟨z, rfl⟩ := hsub hw
  change shiftGL (c m) • (z : OnePoint ℂ) ∈ U
  rw [shiftGL_smul_coe]
  apply hball
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hz : ‖z‖ ≤ |R| + 1 := (hR z hw).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  calc Real.exp (-Real.pi * c m) * ‖z‖ ≤ Real.exp (-Real.pi * c m) * (|R| + 1) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ < ε / (|R| + 1) * (|R| + 1) := mul_lt_mul_of_pos_right hm hR₁
    _ = ε := div_mul_cancel₀ _ hR₁.ne'

/-- Scaling by `exp(-π c)` with `c → -∞` collapses the sphere off `0` to `∞`. -/
theorem collapses_shiftGL_atBot {c : ℕ → ℝ} (hc : Tendsto c atTop atBot) :
    Collapses (fun m w ↦ shiftGL (c m) • w) ((0 : ℂ) : OnePoint ℂ) OnePoint.infty := by
  intro K hK hq U hU
  have hKc : IsClosed (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) :=
    hK.isClosed.preimage OnePoint.continuous_coe
  have h0 : (0 : ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) ⁻¹' K)ᶜ := fun h ↦ hq h rfl
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl 0 h0
  obtain ⟨C, ⟨-, hCk⟩, hCU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hU
  obtain ⟨R, hR⟩ := hCk.isBounded.exists_norm_le
  have hexp : Tendsto (fun m ↦ Real.exp (-Real.pi * c m)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    have h := tendsto_neg_atBot_atTop.comp (hc.const_mul_atBot Real.pi_pos)
    refine h.congr fun m ↦ ?_
    simp [neg_mul]
  filter_upwards [hexp.eventually_gt_atTop ((|R| + 1) / δ)] with m hm w hw
  induction w using OnePoint.rec with
  | infty =>
    change shiftGL (c m) • (OnePoint.infty : OnePoint ℂ) ∈ U
    rw [shiftGL_smul_infty]
    exact hCU (Or.inr rfl)
  | coe z =>
    change shiftGL (c m) • (z : OnePoint ℂ) ∈ U
    rw [shiftGL_smul_coe]
    refine hCU (Or.inl ⟨_, fun hC ↦ ?_, rfl⟩)
    have hzδ : δ ≤ ‖z‖ := by
      by_contra hlt
      exact hδK (mem_ball_zero_iff.2 (not_le.1 hlt)) hw
    have hn := hR _ hC
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn
    have h1 : (|R| + 1) < Real.exp (-Real.pi * c m) * δ := (div_lt_iff₀ hδ).1 hm
    have h2 : Real.exp (-Real.pi * c m) * δ ≤ Real.exp (-Real.pi * c m) * ‖z‖ :=
      mul_le_mul_of_nonneg_left hzδ (Real.exp_pos _).le
    linarith [le_abs_self R]

theorem levelGauge_symm_apply_eq_smul (d d₁ d₂ : PolygonDomain 1) (c₁ c₂ : ℝ) (w : OnePoint ℂ) :
    (levelGauge d d₁ c₁).symm (levelGauge d d₂ c₂ w) =
      upperGL d₁ • shiftGL (c₂ - c₁) • (upperGL d₂)⁻¹ • w := by
  rw [levelGauge_symm_apply, levelGauge_apply, levelGL, mul_smul, mul_smul]

/-- Two levels whose centres separate to `+∞`: the relative gauge collapses the sphere off the
output puncture of the upper level onto the input puncture of the lower level. -/
theorem collapses_levelGauge_atTop (d : ℕ → PolygonDomain 1) (d₁ d₂ : PolygonDomain 1)
    {c₁ c₂ : ℕ → ℝ} (h : Tendsto (fun m ↦ c₂ m - c₁ m) atTop atTop) :
    Collapses (fun m w ↦ (levelGauge (d m) d₁ (c₁ m)).symm (levelGauge (d m) d₂ (c₂ m) w))
      (d₂.puncture 0 : OnePoint ℂ) (d₁.puncture 1 : OnePoint ℂ) := by
  have hc := (collapses_shiftGL_atTop h).comp (continuous_gl_smul (upperGL d₂)⁻¹)
    (continuous_gl_smul (upperGL d₁)) (q' := (d₂.puncture 0 : OnePoint ℂ)) (fun w hw ↦ by
      rw [inv_smul_eq_iff] at hw
      rw [hw, upperGL_smul_infty])
  rw [upperGL_smul_zero] at hc
  simpa only [levelGauge_symm_apply_eq_smul] using hc

/-- Two levels whose centres separate to `-∞`: the relative gauge collapses the sphere off the
input puncture of the lower level onto the output puncture of the upper level. -/
theorem collapses_levelGauge_atBot (d : ℕ → PolygonDomain 1) (d₁ d₂ : PolygonDomain 1)
    {c₁ c₂ : ℕ → ℝ} (h : Tendsto (fun m ↦ c₂ m - c₁ m) atTop atBot) :
    Collapses (fun m w ↦ (levelGauge (d m) d₁ (c₁ m)).symm (levelGauge (d m) d₂ (c₂ m) w))
      (d₂.puncture 1 : OnePoint ℂ) (d₁.puncture 0 : OnePoint ℂ) := by
  have hc := (collapses_shiftGL_atBot h).comp (continuous_gl_smul (upperGL d₂)⁻¹)
    (continuous_gl_smul (upperGL d₁)) (q' := (d₂.puncture 1 : OnePoint ℂ)) (fun w hw ↦ by
      rw [inv_smul_eq_iff] at hw
      rw [hw, upperGL_smul_zero])
  rw [upperGL_smul_infty] at hc
  simpa only [levelGauge_symm_apply_eq_smul] using hc

/-! ### The affine read of the gauge on the punctured disc -/

/-- The affine read `z ↦ (r z).elim 0 id` of a sphere map, as in `ParametrizedConverges`. -/
def affineRead (r : OnePoint ℂ → OnePoint ℂ) (z : ℂ) : ℂ := (r (z : OnePoint ℂ)).elim 0 id

theorem affineRead_levelGauge (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ} (hz : z ∈ d'.surface) :
    affineRead (levelGauge d d' c) z =
      unaryFullStripChart d ((unaryStripCoordinate d' z).1 + c, (unaryStripCoordinate d' z).2) := by
  rw [affineRead, levelGauge_coe_surface d d' c hz]
  rfl

theorem affineRead_levelGauge_mem (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ} (hz : z ∈ d'.surface) :
    affineRead (levelGauge d d' c) z ∈ d.surface := by
  rw [affineRead_levelGauge d d' c hz]
  exact (unaryFullStripChart_bijOn d).mapsTo
    (show ((unaryStripCoordinate d' z).1 + c, (unaryStripCoordinate d' z).2) ∈ closedStrip from
      unaryStripCoordinate_mem d' hz)

theorem coe_affineRead_levelGauge (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ} (hz : z ∈ d'.surface) :
    ((affineRead (levelGauge d d' c) z : ℂ) : OnePoint ℂ) = levelGauge d d' c (z : OnePoint ℂ) := by
  rw [affineRead_levelGauge d d' c hz, levelGauge_coe_surface d d' c hz]

/-- Near a point of the punctured disc, the affine read is the fractional linear formula. -/
theorem affineRead_levelGauge_eventuallyEq (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ}
    (hz : z ∈ d'.surface) :
    let g := levelGL d d' c
    g 1 0 * z + g 1 1 ≠ 0 ∧
      affineRead (levelGauge d d' c) =ᶠ[𝓝 z] fun w ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := by
  intro g
  have hfin : levelGauge d d' c (z : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [← coe_affineRead_levelGauge d d' c hz]
    exact OnePoint.coe_ne_infty _
  have hz0 : g 1 0 * z + g 1 1 ≠ 0 := by
    intro h0
    apply hfin
    rw [levelGauge_apply, OnePoint.smul_some_eq_ite, ite_eq_left h0]
  refine ⟨hz0, ?_⟩
  have hopen : IsOpen {w : ℂ | g 1 0 * w + g 1 1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hz0] with w hw
  rw [affineRead, levelGauge_apply, gl_smul_coe hw]
  rfl

theorem differentiableAt_affineRead_levelGauge (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ}
    (hz : z ∈ d'.surface) : DifferentiableAt ℂ (affineRead (levelGauge d d' c)) z := by
  obtain ⟨h0, he⟩ := affineRead_levelGauge_eventuallyEq d d' c hz
  refine DifferentiableAt.congr_of_eventuallyEq ?_ he
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ levelGL d d' c 0 0 * w + levelGL d d' c 0 1) z).div
    (by fun_prop) h0

/-- The intrinsic strip time is invariant under the gauge. -/
theorem unaryTime_affineRead_levelGauge (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ}
    (hz : z ∈ d'.surface) :
    unaryTime d (affineRead (levelGauge d d' c) z) = unaryTime d' z := by
  rw [affineRead_levelGauge d d' c hz,
    unaryTime_fullStripChart d (show ((unaryStripCoordinate d' z).1 + c,
      (unaryStripCoordinate d' z).2) ∈ closedStrip from unaryStripCoordinate_mem d' hz)]
  rfl

/-- The differential of the intrinsic strip time is invariant under the gauge, up to the sides. -/
theorem unaryTime_differential_affineRead_levelGauge (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ}
    (hz : z ∈ d'.surface) (v : ℂ) :
    fderiv ℝ (unaryTime d) (affineRead (levelGauge d d' c) z)
        (fderiv ℝ (affineRead (levelGauge d d' c)) z v) =
      fderiv ℝ (unaryTime d') z v := by
  set φ := affineRead (levelGauge d d' c)
  have hφ := ((differentiableAt_affineRead_levelGauge d d' c hz).restrictScalars ℝ).hasFDerivAt
  have ht := ((unaryTime_contDiffAt d (affineRead_levelGauge_mem d d' c hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hc := (ht.comp z hφ).hasFDerivWithinAt (s := d'.surface)
  have hc' := hc.congr' (fun w hw ↦ (unaryTime_affineRead_levelGauge d d' c hw).symm) hz
  have hD := ((unaryTime_contDiffAt d' hz).differentiableAt (by simp)).hasFDerivAt
  have huniq := (d'.uniqueDiffOn_surface z hz).eq hc' hD.hasFDerivWithinAt
  exact congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A v) huniq

/-- The gauge preserves each labelled side. -/
theorem affineRead_levelGauge_side (d d' : PolygonDomain 1) (c : ℝ) {j : Fin 2} {z : ℂ}
    (hz : z ∈ d'.side j) : affineRead (levelGauge d d' c) z ∈ d.side j := by
  have hs := d'.side_subset_surface j hz
  rw [affineRead_levelGauge d d' c hs]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have ht : (unaryStripCoordinate d' z).2 = 1 := unaryTime_onSide_zero d' hz
    rw [ht]
    exact (unaryFullStripChart_sides d _).2
  · have ht : (unaryStripCoordinate d' z).2 = 0 := unaryTime_onSide_one d' hz
    rw [ht]
    exact (unaryFullStripChart_sides d _).1

end JainFirst.Unconditional.Extraction
