module

public import JainFirst.Floer.V4.PairExistence.StripSphereTransport
public import JainFirst.Floer.CompactLengthShiftCore
public import JainFirst.Floer.StripEndTopology
public import JainFirst.Floer.StripParameterInverse
public import JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceFunction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactified-square facts for the splice

The fixed cutoff `spliceCutoff` (`0` for `s ≤ -1`, `1` for `s ≥ 1` in strip coordinates), the
constant end matrices of a sphere strip transport whose end column is constant, thresholds for the
tail formulas of the spliced transport, the window classification of compactified longitudinal
coordinates, and the continuity of the pair rotation at the diagonal.
-/

@[expose] public noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Q" => ChordInterval × ChordInterval

/-- The raw coordinates of a sphere point. -/
abbrev rawPt (x : UnitSphere) : R³ := WithLp.ofLp (x : Vec3)

theorem rawPt_dotProduct_self (x : UnitSphere) : rawPt x ⬝ᵥ rawPt x = 1 :=
  unitSphere_dotProduct_self x

theorem norm_rawPt_sub_le (x y : UnitSphere) : ‖rawPt x - rawPt y‖ ≤ dist x y := by
  have h : rawPt x - rawPt y = WithLp.ofLp ((x : Vec3) - (y : Vec3)) := by simp [rawPt]
  rw [h, Subtype.dist_eq, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le _ i

theorem norm_rawPt_le_one (x : UnitSphere) : ‖rawPt x‖ ≤ 1 :=
  norm_le_one_of_dotProduct_self_le (rawPt_dotProduct_self x).le

theorem stripParameter_strictMono' : StrictMono stripParameter := by
  have h : StrictMono stripParameterHomeomorph := by
    refine stripParameterHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      stripParameterHomeomorph.injective
    rw [stripParameterHomeomorph_bot, stripParameterHomeomorph_top]
    exact zero_le_one
  intro a b hab
  simpa only [stripParameterHomeomorph_coe] using h (EReal.coe_lt_coe_iff.mpr hab)

theorem stripParameter_val_le {s s' : ℝ} :
    (stripParameter s : ℝ) ≤ stripParameter s' ↔ s ≤ s' :=
  (Subtype.coe_le_coe).trans stripParameter_strictMono'.le_iff_le

theorem chordInterval_cases (x : ChordInterval) :
    x = chordStart ∨ x = chordFinish ∨ ∃ s : ℝ, x = stripParameter s := by
  by_cases h₀ : (x : ℝ) = 0
  · exact Or.inl (Subtype.ext h₀)
  by_cases h₁ : (x : ℝ) = 1
  · exact Or.inr (Or.inl (Subtype.ext h₁))
  have hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne x.property.1 (Ne.symm h₀), lt_of_le_of_ne x.property.2 h₁⟩
  exact Or.inr (Or.inr ⟨_, (stripParameter_finiteStripParameter x hx).symm⟩)

theorem stripParameter_zero : stripParameter 0 = stripTransportMidpoint := by
  apply Subtype.ext
  simp [stripParameter]

theorem chordParameter_val (t : ChordInterval) : chordParameter (t : ℝ) = t :=
  Set.projIcc_val zero_le_one t

theorem chordParameter_half : chordParameter (1 / 2) = stripTransportMidpoint :=
  chordParameter_val stripTransportMidpoint

/-- Every compactified longitudinal coordinate is left of `s = -1`, right of `s = 1`, or a strip
coordinate in `[-1, 1]`. -/
theorem chordInterval_window_cases (x : ChordInterval) :
    (x : ℝ) ≤ stripParameter (-1) ∨ (stripParameter 1 : ℝ) ≤ x ∨
      ∃ s : ℝ, |s| ≤ 1 ∧ x = stripParameter s := by
  rcases chordInterval_cases x with rfl | rfl | ⟨s, rfl⟩
  · exact Or.inl (stripParameter_val_mem_Ioo (-1)).1.le
  · exact Or.inr (Or.inl (stripParameter_val_mem_Ioo 1).2.le)
  · by_cases hl : s ≤ -1
    · exact Or.inl (stripParameter_val_le.2 hl)
    by_cases hr : 1 ≤ s
    · exact Or.inr (Or.inl (stripParameter_val_le.2 hr))
    exact Or.inr (Or.inr ⟨s, abs_le.2 ⟨by linarith, by linarith⟩, rfl⟩)

/-! ## The cutoff -/

theorem stripParameter_gap : (stripParameter (-1) : ℝ) < stripParameter 1 :=
  stripParameter_strictMono' (by norm_num)

/-- The fixed longitudinal cutoff on the compactified interval. -/
def spliceCutoff (x : ChordInterval) : ℝ :=
  Real.smoothTransition (((x : ℝ) - stripParameter (-1)) /
    ((stripParameter 1 : ℝ) - stripParameter (-1)))

theorem continuous_spliceCutoff : Continuous spliceCutoff := by
  unfold spliceCutoff
  exact Real.smoothTransition.continuous.comp
    ((continuous_subtype_val.sub continuous_const).div_const _)

theorem spliceCutoff_mem (x : ChordInterval) : spliceCutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem spliceCutoff_eq_zero {x : ChordInterval} (hx : (x : ℝ) ≤ stripParameter (-1)) :
    spliceCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [stripParameter_gap]))

theorem spliceCutoff_eq_one {x : ChordInterval} (hx : (stripParameter 1 : ℝ) ≤ x) :
    spliceCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith [stripParameter_gap])).2 (by linarith))

theorem contDiff_spliceCutoff_strip : ContDiff ℝ ∞ (fun s : ℝ ↦ spliceCutoff (stripParameter s)) := by
  unfold spliceCutoff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_stripParameter_val.sub contDiff_const).div_const _)

/-- The strip-coordinate cutoff has bounded derivative. -/
theorem exists_spliceCutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × ℝ,
      ‖fderiv ℝ (fun w : ℝ × ℝ ↦ spliceCutoff (stripParameter w.1)) z‖ ≤ C := by
  let g := fun s : ℝ ↦ spliceCutoff (stripParameter s)
  have hg : ContDiff ℝ ∞ g := contDiff_spliceCutoff_strip
  have hcont : Continuous (fun s ↦ fderiv ℝ g s) := hg.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hzero : ∀ s : ℝ, s ∉ Icc (-1 : ℝ) 1 → fderiv ℝ g s = 0 := by
    intro s hs
    rcases not_and_or.1 hs with h | h
    · have hev : g =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with w hw
        exact spliceCutoff_eq_zero (stripParameter_val_le.2 (le_of_lt hw))
      rw [hev.fderiv_eq]; simp
    · have hev : g =ᶠ[𝓝 s] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with w hw
        exact spliceCutoff_eq_one (stripParameter_val_le.2 (le_of_lt hw))
      rw [hev.fderiv_eq]; simp
  have hbound : ∀ s : ℝ, ‖fderiv ℝ g s‖ ≤ max C 0 := by
    intro s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · exact (hC s hs).trans (le_max_left _ _)
    · rw [hzero s hs, norm_zero]; exact le_max_right _ _
  refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
  have hd : DifferentiableAt ℝ g z.1 := (hg.differentiable (by simp)) z.1
  have hcomp : fderiv ℝ (fun w : ℝ × ℝ ↦ g w.1) z =
      (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (hd.hasFDerivAt.comp z hasFDerivAt_fst).fderiv
  change ‖fderiv ℝ (fun w : ℝ × ℝ ↦ g w.1) z‖ ≤ _
  rw [hcomp]
  calc ‖(fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)‖
      ≤ ‖fderiv ℝ g z.1‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * 1 := mul_le_mul (hbound _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _)
        (le_max_right _ _)
    _ = max C 0 := mul_one _

/-! ## Constant ends of a transport -/

theorem matrix_finish_eq {u : C(Q, UnitSphere)} (T : SphereStripTransport u) {c : UnitSphere}
    (hu : ∀ t, u (chordFinish, t) = c) (t : ChordInterval) :
    T.matrix (chordFinish, t) = T.matrix (chordFinish, stripTransportMidpoint) := by
  obtain ⟨n, p, A, r, hr, h⟩ := T.tailFormula true
  have hr1 : r ≤ ((chordFinish : ChordInterval) : ℝ) := by
    simp only [ite_true] at hr
    exact hr.le
  rw [h (chordFinish, t) (by simpa using hr1), h (chordFinish, stripTransportMidpoint)
    (by simpa using hr1)]
  simp only [hu]

theorem matrix_start_eq {u : C(Q, UnitSphere)} (T : SphereStripTransport u) {c : UnitSphere}
    (hu : ∀ t, u (chordStart, t) = c) (t : ChordInterval) :
    T.matrix (chordStart, t) = T.matrix (chordStart, stripTransportMidpoint) := by
  obtain ⟨n, p, A, r, hr, h⟩ := T.tailFormula false
  have hr0 : ((chordStart : ChordInterval) : ℝ) ≤ r := by
    simp only [Bool.false_eq_true, ite_false] at hr
    exact hr.le
  rw [h (chordStart, t) (by simpa using hr0), h (chordStart, stripTransportMidpoint)
    (by simpa using hr0)]
  simp only [hu]

/-! ## Thresholds for the tail formulas -/

theorem exists_left_threshold {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ r' : ℝ, 0 < r' ∧ ∀ x : ChordInterval, (x : ℝ) ≤ r' →
      (x : ℝ) ≤ stripParameter (-1) ∧ ((lengthShift R x : ChordInterval) : ℝ) ≤ r := by
  let r₁ : ℝ := min r (1 / 2)
  have hr₁ : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let x₁ : ChordInterval := ⟨r₁, Ioo_subset_Icc_self hr₁⟩
  let s₁ := finiteStripParameter r₁
  have hs₁ : stripParameter s₁ = x₁ := stripParameter_finiteStripParameter x₁ hr₁
  let s' := min (-1) (s₁ - R)
  refine ⟨stripParameter s', (stripParameter_val_mem_Ioo s').1, fun x hx ↦ ?_⟩
  rcases chordInterval_cases x with rfl | rfl | ⟨s, rfl⟩
  · refine ⟨(stripParameter_val_mem_Ioo (-1)).1.le, ?_⟩
    rw [lengthShift_start]
    exact hr.le
  · exact absurd hx (not_le.2 (stripParameter_val_mem_Ioo s').2)
  · have hs : s ≤ s' := stripParameter_val_le.1 hx
    refine ⟨stripParameter_val_le.2 (hs.trans (min_le_left _ _)), ?_⟩
    rw [lengthShift_stripParameter]
    have h1 : (stripParameter (s + R) : ℝ) ≤ stripParameter s₁ :=
      stripParameter_val_le.2 (by linarith [hs.trans (min_le_right _ _)])
    rw [hs₁] at h1
    exact h1.trans (min_le_left _ _)

theorem exists_right_threshold {r : ℝ} (hr : r < 1) (R : ℝ) :
    ∃ r' : ℝ, r' < 1 ∧ ∀ x : ChordInterval, r' ≤ (x : ℝ) →
      (stripParameter 1 : ℝ) ≤ x ∧ r ≤ ((lengthShift (-R) x : ChordInterval) : ℝ) := by
  let r₁ : ℝ := max r (1 / 2)
  have hr₁ : r₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _), max_lt hr (by norm_num)⟩
  let x₁ : ChordInterval := ⟨r₁, Ioo_subset_Icc_self hr₁⟩
  let s₁ := finiteStripParameter r₁
  have hs₁ : stripParameter s₁ = x₁ := stripParameter_finiteStripParameter x₁ hr₁
  let s' := max 1 (s₁ + R)
  refine ⟨stripParameter s', (stripParameter_val_mem_Ioo s').2, fun x hx ↦ ?_⟩
  rcases chordInterval_cases x with rfl | rfl | ⟨s, rfl⟩
  · exact absurd hx (not_le.2 (stripParameter_val_mem_Ioo s').1)
  · refine ⟨(stripParameter_val_mem_Ioo 1).2.le, ?_⟩
    rw [lengthShift_finish]
    exact hr.le
  · have hs : s' ≤ s := stripParameter_val_le.1 hx
    refine ⟨stripParameter_val_le.2 ((le_max_left _ _).trans hs), ?_⟩
    rw [lengthShift_stripParameter]
    have h1 : (stripParameter s₁ : ℝ) ≤ stripParameter (s + -R) :=
      stripParameter_val_le.2 (by linarith [(le_max_right 1 (s₁ + R)).trans hs])
    rw [hs₁] at h1
    exact (le_max_left _ _).trans h1

/-! ## The pair rotation near the diagonal -/

theorem exists_pairRotation_near {c : R³} (hc : c ⬝ᵥ c = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ b : R³, ‖b - c‖ ≤ δ →
      (b + c) ⬝ᵥ (b + c) ≠ 0 ∧ ‖spherePairRotationMatrix b c - 1‖ ≤ ε := by
  let O : Set (R³ × R³) := {p | (p.1 + p.2) ⬝ᵥ (p.1 + p.2) ≠ 0}
  have hcont_dot : Continuous (fun p : R³ × R³ ↦ (p.1 + p.2) ⬝ᵥ (p.1 + p.2)) := by
    simp only [Matrix.vec3_dotProduct]
    fun_prop
  have hO : IsOpen O := isOpen_ne_fun hcont_dot continuous_const
  have hcc : (c, c) ∈ O := by
    change (c + c) ⬝ᵥ (c + c) ≠ 0
    simp only [add_dotProduct, dotProduct_add, hc]
    norm_num
  have hcontAt : ContinuousAt (fun p : R³ × R³ ↦ spherePairRotationMatrix p.1 p.2) (c, c) :=
    ((contDiffOn_spherePairRotationMatrix (n := 0)).continuousOn).continuousAt (hO.mem_nhds hcc)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hO (c, c) hcc
  obtain ⟨δ₂, hδ₂, hnear⟩ := Metric.continuousAt_iff.1 hcontAt ε hε
  refine ⟨min δ₁ δ₂ / 2, by positivity, fun b hb ↦ ?_⟩
  have hd : dist (b, c) (c, c) < min δ₁ δ₂ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    have : max ‖b - c‖ 0 = ‖b - c‖ := max_eq_left (norm_nonneg _)
    rw [this]
    linarith [lt_min hδ₁ hδ₂]
  refine ⟨hball (hd.trans_le (min_le_left _ _)), ?_⟩
  have h := hnear (hd.trans_le (min_le_right _ _))
  rw [spherePairRotationMatrix_self hc, dist_eq_norm] at h
  exact h.le

end JainFirst.Unconditional.StageGluing.Frames.Transport
