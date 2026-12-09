module

public import JainFirst.Unconditional.DiscWindowData.Members
public import JainFirst.PaperFaithful.Pearl2.JointSmoothConvergence
import all JainFirst.Floer.Cards.ClassInvariant3Log
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The boundary rescaling windows collapse the strip time (statement C)

`boundaryWindowGauge d σ c ε` reads the closed disc in the upper half-plane,
`ζ = discToUpper z = i(1 + z)/(1 - z)` (`cayleyGL⁻¹`, the node flag `1` goes to `∞`), rescales
`ζ ↦ c + εζ`, translates by `σ` (`w ↦ exp(-πσ) w`) and maps to `d` by its upper half-plane chart
`upperGL d`. The strip time of a point `w ≠ 0` of the closed upper half-plane is
`upperTime w = (stripLog w).im`, independent of the domain and invariant under positive scaling.
Hence, for `ε > 0`, on the closed disc minus `1` and away from the one point where `c + εζ = 0`,
the pulled-back time is `windowTime c (ε, z) = upperTime (c + εζ(z))`
(`boundaryWindow_regular`), and this function is smooth in `(ε, z)` on an open set containing
`{0} × (ℂ \ {1})`, with constant value `upperTime c = t₀` at `ε = 0` for `c = 2t₀ - 1`.
Joint smoothness gives the convergence of every within derivative uniformly on compacts
(`joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn`): `boundaryWindowsCollapse`.
With statement B this gives `memberBoundaryWindowDataConverges` with no hypothesis on the data.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DiscWindowData

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.OrdinaryStage
  JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Coordinates -/

/-- The upper half-plane coordinate of a disc point, `cayleyGL⁻¹`. -/
def discToUpper (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

theorem cayleyGL_inv_smul_coe {z : ℂ} (hz : z ≠ 1) :
    cayleyGL⁻¹ • (z : OnePoint ℂ) = (discToUpper z : OnePoint ℂ) := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hsum : discToUpper z + I = 2 * I / (1 - z) := by
    rw [discToUpper]
    field_simp
    ring
  have hden' : discToUpper z + I ≠ 0 := by
    rw [hsum]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1
  have hden : cayleyGL 1 0 * discToUpper z + cayleyGL 1 1 ≠ 0 := by
    change 1 * discToUpper z + I ≠ 0
    rwa [one_mul]
  rw [inv_smul_eq_iff, gl_smul_coe hden]
  change ((z : ℂ) : OnePoint ℂ) =
    (((1 * discToUpper z + -I) / (1 * discToUpper z + I) : ℂ) : OnePoint ℂ)
  congr 1
  have key : z = (discToUpper z + -I) / (discToUpper z + I) := by
    rw [eq_div_iff hden', discToUpper]
    field_simp
    ring
  simpa only [one_mul] using key

theorem discToUpper_im_nonneg {z : ℂ} (hz : z ∈ closedDisc) :
    0 ≤ (discToUpper z).im := by
  have hn : z.re * z.re + z.im * z.im ≤ 1 := by
    have h := mem_closedBall_zero_iff.1 hz
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  rw [discToUpper, mul_div_assoc, Complex.I_mul_im, Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  nlinarith

theorem norm_discToUpper_le {z : ℂ} (hz : z ∈ closedDisc) {δ : ℝ} (hδ : 0 < δ)
    (hzδ : δ < ‖z - 1‖) : ‖discToUpper z‖ ≤ 2 / δ := by
  have h1 : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; gcongr; exact mem_closedBall_zero_iff.1 hz
      _ = 2 := by norm_num
  have h2 : δ < ‖1 - z‖ := by rwa [norm_sub_rev]
  rw [discToUpper, norm_div, norm_mul, Complex.norm_I, one_mul]
  calc ‖1 + z‖ / ‖1 - z‖ ≤ 2 / ‖1 - z‖ := by gcongr
    _ ≤ 2 / δ := by gcongr

theorem rescaleGL_smul_coe (c : ℂ) {ε : ℝ} (hε : ε ≠ 0) (ζ : ℂ) :
    rescaleGL c ε • (ζ : OnePoint ℂ) = ((c + ε * ζ : ℂ) : OnePoint ℂ) := by
  have hg : rescaleGL c ε = Matrix.GeneralLinearGroup.mkOfDetNeZero !![(ε : ℂ), c; 0, 1] (by
      simpa [Matrix.det_fin_two_of] using hε) := by
    simp [rescaleGL, hε]
  have hden : rescaleGL c ε 1 0 * ζ + rescaleGL c ε 1 1 ≠ 0 := by
    rw [hg]
    change 0 * ζ + 1 ≠ 0
    simp
  rw [gl_smul_coe hden, hg]
  change ((((ε : ℂ) * ζ + c) / (0 * ζ + 1) : ℂ) : OnePoint ℂ) = _
  congr 1
  ring

/-! ### The strip time of the upper half-plane -/

/-- The strip time of a point of the upper half-plane coordinate. -/
def upperTime (w : ℂ) : ℝ := (stripLog w).im

theorem upperTime_eq (w : ℂ) : upperTime w = -(-I * w).arg / Real.pi + 1 / 2 := by
  simp [upperTime, stripLog, Complex.div_ofReal_im, Complex.log_im]

theorem upperTime_real_mul {a : ℝ} (ha : 0 < a) (w : ℂ) :
    upperTime ((a : ℂ) * w) = upperTime w := by
  rw [upperTime_eq, upperTime_eq, show -I * ((a : ℂ) * w) = (a : ℂ) * (-I * w) by ring,
    Complex.arg_real_mul _ ha]

theorem upperTime_one : upperTime 1 = 1 := by
  rw [upperTime_eq, mul_one, Complex.arg_neg_I]
  field_simp
  ring

theorem upperTime_neg_one : upperTime (-1) = 0 := by
  rw [upperTime_eq, show -I * (-1 : ℂ) = I by ring, Complex.arg_I]
  field_simp
  ring

theorem contDiffAt_upperTime {w : ℂ} (hw : -I * w ∈ slitPlane) :
    ContDiffAt ℝ ∞ upperTime w := by
  have hlog : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.log (-I * z)) w :=
    ((analyticAt_clog hw).restrictScalars (𝕜 := ℝ)).contDiffAt.comp w
      (contDiffAt_const.mul contDiffAt_id)
  have h := Complex.imCLM.contDiff.contDiffAt.comp w
    ((hlog.neg.div_const (Real.pi : ℂ)).add (contDiffAt_const (c := I / 2)))
  exact h

/-! ### The time along the windows -/

/-- The pulled-back time along the boundary window of scale `p.1`, at the disc point `p.2`. -/
def windowTime (c : ℂ) (p : ℝ × ℂ) : ℝ := upperTime (c + (p.1 : ℂ) * discToUpper p.2)

/-- The open set of `(ε, z)` on which the window time is smooth. -/
def windowDomain (c : ℂ) : Set (ℝ × ℂ) :=
  {p | p.2 ≠ 1} ∩ (fun p : ℝ × ℂ ↦ -I * (c + (p.1 : ℂ) * discToUpper p.2)) ⁻¹' slitPlane

theorem contDiffAt_windowInner (c : ℂ) {p : ℝ × ℂ} (hp : p.2 ≠ 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ c + (p.1 : ℂ) * discToUpper p.2) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ (1 - p.2)⁻¹) p :=
    (contDiffAt_const.sub contDiffAt_snd).inv (sub_ne_zero.2 (Ne.symm hp))
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ I * (1 + p.2)) p :=
    contDiffAt_const.mul (contDiffAt_const.add contDiffAt_snd)
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ discToUpper p.2) p := by
    have h := h2.mul h1
    simpa only [discToUpper, div_eq_mul_inv] using h
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
  exact contDiffAt_const.add (h4.mul h3)

theorem isOpen_windowDomain (c : ℂ) : IsOpen (windowDomain c) := by
  refine ContinuousOn.isOpen_inter_preimage (fun p hp ↦ ?_) (isOpen_ne_fun continuous_snd
    continuous_const) isOpen_slitPlane
  exact (contDiffAt_const.mul (contDiffAt_windowInner c hp)).continuousAt.continuousWithinAt

theorem contDiffOn_windowTime (c : ℂ) : ContDiffOn ℝ ∞ (windowTime c) (windowDomain c) :=
  fun p hp ↦ ((contDiffAt_upperTime hp.2).comp p
    (contDiffAt_windowInner c hp.1)).contDiffWithinAt

/-- **The window at one point.** For `ε > 0`, a real centre `c` and a point `z` of the closed disc
other than `1` with `c + εζ ≠ 0`, the boundary window sends `z` into the punctured disc of `d`,
and the pulled-back strip time there is `windowTime c (ε, z)`, for every domain `d` and every
translation `σ`. -/
theorem boundaryWindow_regular (d : PolygonDomain 1) (σ : ℝ) {c : ℂ} (hc : c.im = 0) {ε : ℝ}
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ closedDisc) (hz1 : z ≠ 1)
    (hne : c + (ε : ℂ) * discToUpper z ≠ 0) :
    boundaryWindowGauge d σ c ε (z : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface ∧
      pulledTime d (boundaryWindowGauge d σ c ε) z = windowTime c (ε, z) := by
  set w₁ : ℂ := c + (ε : ℂ) * discToUpper z with hw₁
  set w : ℂ := (Real.exp (-Real.pi * σ) : ℂ) * w₁ with hw
  have him : 0 ≤ w.im := by
    have h₁ : 0 ≤ w₁.im := by
      rw [hw₁, Complex.add_im, hc, zero_add, Complex.im_ofReal_mul]
      exact mul_nonneg hε.le (discToUpper_im_nonneg hz)
    rw [hw, Complex.im_ofReal_mul]
    exact mul_nonneg (Real.exp_pos _).le h₁
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hne
  set p : ℝ × ℝ := ((stripLog w).re, (stripLog w).im) with hp
  have hpS : p ∈ JainFirst.Floer.closedStrip := stripLog_im_mem him
  have hgauge : boundaryWindowGauge d σ c ε (z : OnePoint ℂ) =
      (unaryFullStripChart d p : OnePoint ℂ) := by
    rw [boundaryWindowGauge, Diffeomorph.constSmul_apply, boundaryWindowGL, mul_smul, mul_smul,
      mul_smul, cayleyGL_inv_smul_coe hz1, rescaleGL_smul_coe c hε.ne', shiftGL_smul_coe]
    rw [← upperGL_smul_stripExp d hpS]
    congr 2
    exact (stripExp_stripLog hw0).symm
  refine ⟨⟨_, (unaryFullStripChart_bijOn d).mapsTo hpS, hgauge.symm⟩, ?_⟩
  have hread : affineRead (boundaryWindowGauge d σ c ε) z = unaryFullStripChart d p := by
    unfold affineRead
    rw [hgauge]
    rfl
  rw [pulledTime, hread, unaryTime_fullStripChart d hpS]
  change upperTime w = upperTime w₁
  exact upperTime_real_mul (Real.exp_pos _) w₁

/-! ### Collapse -/

theorem centre_spec {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ‖((2 * t₀ - 1 : ℝ) : ℂ)‖ = 1 ∧ (((2 * t₀ - 1 : ℝ) : ℂ)).im = 0 ∧
      upperTime ((2 * t₀ - 1 : ℝ) : ℂ) = t₀ ∧ -I * ((2 * t₀ - 1 : ℝ) : ℂ) ∈ slitPlane := by
  rcases ht₀ with rfl | rfl
  · refine ⟨by norm_num, by simp, ?_, ?_⟩
    · rw [show (((2 * 0 - 1 : ℝ)) : ℂ) = -1 by push_cast; ring]
      exact upperTime_neg_one
    · rw [mem_slitPlane_iff]
      right
      norm_num
  · refine ⟨by norm_num, by simp, ?_, ?_⟩
    · rw [show (((2 * 1 - 1 : ℝ)) : ℂ) = 1 by push_cast; ring]
      exact upperTime_one
    · rw [mem_slitPlane_iff]
      right
      norm_num

/-- **Statement C.** The boundary windows collapse the strip time to `t₀` on every locus with
unique derivatives inside the closed disc minus the node flag `1`. -/
theorem boundaryWindowsCollapse : BoundaryWindowsCollapse := by
  intro dseq σ ε t₀ locus ht₀ hε hε0 hloc hL K hK hKL
  obtain ⟨hc1, hcim, hct, hcslit⟩ := centre_spec ht₀
  set c : ℂ := ((2 * t₀ - 1 : ℝ) : ℂ) with hc
  -- A margin `δ` between `K` and the node flag.
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ z ∈ K, δ < ‖z - 1‖ := by
    have h1 : (1 : ℂ) ∈ Kᶜ := fun h ↦ (hloc (hKL h)).2 rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 1 h1
    refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
    by_contra hle
    have hle' := not_lt.1 hle
    exact hball (mem_ball.2 (by rw [dist_eq_norm]; linarith)) hz
  set W : Set ℂ := {z | δ < ‖z - 1‖} with hWdef
  have hW : IsOpen W := isOpen_lt continuous_const (continuous_norm.comp
    (continuous_id.sub continuous_const))
  have hεsmall : ∀ᶠ m in atTop, ε m < δ / 2 := hε0.eventually (gt_mem_nhds (half_pos hδ))
  -- On `locus ∩ W`, eventually the window is regular.
  have hreg : ∀ᶠ m in atTop, ∀ z ∈ locus ∩ W,
      boundaryWindowGauge (dseq m) (σ m) c (ε m) (z : OnePoint ℂ) ∈
          (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (dseq m).surface ∧
        pulledTime (dseq m) (boundaryWindowGauge (dseq m) (σ m) c (ε m)) z =
          windowTime c (ε m, z) := by
    filter_upwards [hεsmall] with m hm z hz
    have hzD : z ∈ closedDisc := (hloc hz.1).1
    have hz1 : z ≠ 1 := (hloc hz.1).2
    refine boundaryWindow_regular (dseq m) (σ m) hcim (hε m) hzD hz1 fun h0 ↦ ?_
    have hbound := norm_discToUpper_le hzD hδ hz.2
    have hsmall : ‖(ε m : ℂ) * discToUpper z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε m)]
      calc ε m * ‖discToUpper z‖ ≤ ε m * (2 / δ) := by gcongr; exact (hε m).le
        _ < δ / 2 * (2 / δ) := by gcongr
        _ = 1 := by field_simp
    have heq : (ε m : ℂ) * discToUpper z = -c := by linear_combination h0
    rw [heq, norm_neg, hc1] at hsmall
    exact lt_irrefl _ hsmall
  refine ⟨⟨W, hW, fun z hz ↦ hδK z hz, hreg.mono fun _ hm z hz ↦ (hm z hz).1⟩, fun k ↦ ?_⟩
  have hKU : ∀ z ∈ K, ((0 : ℝ), z) ∈ windowDomain c := fun z hz ↦
    ⟨(hloc (hKL hz)).2, by simpa using hcslit⟩
  have hjoint := joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn (isOpen_windowDomain c)
    (contDiffOn_windowTime c) hε0 hL hK hKL hKU k
  refine (hjoint.congr ?_).congr_right fun z hz ↦ ?_
  · filter_upwards [hreg] with m hm z hz
    rw [← iteratedFDerivWithin_inter_open (f := fun z ↦ windowTime c (ε m, z)) hW (hδK z hz),
      ← iteratedFDerivWithin_inter_open
        (f := pulledTime (dseq m) (boundaryWindowGauge (dseq m) (σ m) c (ε m))) hW (hδK z hz)]
    exact iteratedFDerivWithin_congr (fun z' hz' ↦ ((hm z' hz').2).symm) ⟨hKL hz, hδK z hz⟩ k
  · congr 1
    funext z'
    simp [windowTime, hct]

/-- The closed disc minus the node flag has unique derivatives. -/
theorem uniqueDiffOn_closedDisc_diff_one : UniqueDiffOn ℝ (closedDisc \ {(1 : ℂ)}) := by
  rw [sdiff_eq]
  exact (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩).inter
    isClosed_singleton.isOpen_compl

/-- **Statement C on the whole smooth locus** `closedDisc \ {1}` of a disc vertex with node
flag `1`. -/
theorem boundaryWindowsCollapse_closedDisc (dseq : ℕ → PolygonDomain 1) (σ ε : ℕ → ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0)) :
    TimeCollapses dseq (fun m ↦ boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m))
      (closedDisc \ {1}) t₀ :=
  boundaryWindowsCollapse dseq σ ε t₀ _ ht₀ hε hε0 subset_rfl uniqueDiffOn_closedDisc_diff_one

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **Unconditional member statement along the boundary windows.** -/
theorem memberBoundaryWindowDataConverges : MemberBoundaryWindowDataConverges G φ a F aL :=
  fun P s dseq σ εs t₀ locus ht₀ hε hε0 hloc hL ↦
    memberDiscWindowDataConverges G φ a F aL P s dseq _ locus t₀ ht₀ hL
      (boundaryWindowsCollapse dseq σ εs t₀ locus ht₀ hε hε0 hloc hL)

end JainFirst.Unconditional.DiscWindowData
