module

public import JainFirst.StripCapsChart
public import JainFirst.StripCapsSquare
public import JainFirst.StripCapsHomotopy
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsSquare
import all JainFirst.StripCapsHomotopy
import all JainFirst.StripRelativeClass

/-!
# Capped strip squares are homotopic to the compactified strip

A smooth capped square consists of a radial chart cap at the left cutoff `a`, the strip window
`[a, b] × [0, 1]`, and a reversed radial chart cap at the right cutoff `b`. Moving both cutoffs
to infinity in the compact coordinate of `EReal`, while keeping the caps radial in their charts,
gives a labelled homotopy. At infinity the caps are constant at the intersection points and the
window is a reparametrization of the compactified strip.

The chart hypotheses are those of a centred chart with linear boundary planes containing a
fixed ball around the image of every slice beyond the cutoff. Continuity at infinity is the
continuity of the compactification `v`.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "χ" => Real.smoothTransition
local notation "𝕀" => unitInterval

section Homotopic

variable {M : Type} [TopologicalSpace M] {L : Fin 2 → Set M} {xm xp : M}

namespace LabelledSquare.LabelledHomotopic

/-- Labelled homotopy is symmetric. -/
theorem symm {w₀ w₁ : LabelledSquare L xm xp} (h : w₀.LabelledHomotopic w₁) :
    w₁.LabelledHomotopic w₀ := by
  obtain ⟨H, h₀, h₁, hm, hp⟩ := h
  exact ⟨H.symm, fun τ s ↦ h₀ _ s, fun τ s ↦ h₁ _ s, fun τ t ↦ hm _ t, fun τ t ↦ hp _ t⟩

/-- Labelled homotopy is transitive. -/
theorem trans {w₀ w₁ w₂ : LabelledSquare L xm xp} (h₀₁ : w₀.LabelledHomotopic w₁)
    (h₁₂ : w₁.LabelledHomotopic w₂) : w₀.LabelledHomotopic w₂ := by
  obtain ⟨F, f₀, f₁, fm, fp⟩ := h₀₁
  obtain ⟨G, g₀, g₁, gm, gp⟩ := h₁₂
  refine ⟨F.trans G, ?_, ?_, ?_, ?_⟩ <;> intro τ s <;>
    rw [ContinuousMap.Homotopy.trans_apply] <;> split_ifs
  exacts [f₀ _ _, g₀ _ _, f₁ _ _, g₁ _ _, fm _ _, gm _ _, fp _ _, gp _ _]

end LabelledSquare.LabelledHomotopic

end Homotopic

section EndParameter

/-- The logistic function, inverse to the end parameter on real values. -/
def stripLogistic (s : ℝ) : ℝ := 1 / (1 + Real.exp (-s))

@[fun_prop] theorem continuous_stripLogistic : Continuous stripLogistic := by
  unfold stripLogistic
  fun_prop (disch := intro x; positivity)

theorem stripLogistic_pos (s : ℝ) : 0 < stripLogistic s := by
  unfold stripLogistic
  positivity

theorem stripLogistic_lt_one (s : ℝ) : stripLogistic s < 1 := by
  unfold stripLogistic
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-s)]

theorem stripLogistic_mem (s : ℝ) : stripLogistic s ∈ Icc (0 : ℝ) 1 :=
  ⟨(stripLogistic_pos s).le, (stripLogistic_lt_one s).le⟩

/-- The end parameter inverts the logistic function. -/
theorem stripEndParam_stripLogistic (s : ℝ) :
    stripEndParam ⟨stripLogistic s, stripLogistic_mem s⟩ = s := by
  have h : 0 < Real.exp (-s) := Real.exp_pos _
  have h1 : (0 : ℝ) < 1 + Real.exp (-s) := by linarith
  have hlog : Real.log (stripLogistic s / (1 - stripLogistic s)) = s := by
    have h1s : 1 - stripLogistic s = Real.exp (-s) / (1 + Real.exp (-s)) := by
      simp only [stripLogistic]
      field_simp
      ring
    rw [h1s, stripLogistic, div_div_div_cancel_right₀ h1.ne', one_div, ← Real.exp_neg,
      neg_neg]
    exact Real.log_exp s
  change stripEndParamFun _ = _
  simp only [stripEndParamFun, (stripLogistic_pos s).ne', (stripLogistic_lt_one s).ne,
    ite_false, hlog]

/-- The end parameter of a real number, clamped to the unit interval. -/
def stripEndParamReal (y : ℝ) : EReal :=
  stripEndParam (projIcc 0 1 zero_le_one y)

@[fun_prop] theorem continuous_stripEndParamReal : Continuous stripEndParamReal :=
  stripEndParam.continuous.comp continuous_projIcc

theorem stripEndParamReal_monotone : Monotone stripEndParamReal :=
  fun _ _ h ↦ stripEndParamFun_monotone (monotone_projIcc zero_le_one h)

theorem stripEndParamReal_stripLogistic (s : ℝ) :
    stripEndParamReal (stripLogistic s) = s := by
  rw [stripEndParamReal, projIcc_of_mem _ (stripLogistic_mem s),
    stripEndParam_stripLogistic]

theorem stripEndParamReal_zero : stripEndParamReal 0 = ⊥ := by
  rw [stripEndParamReal, projIcc_left]
  exact stripEndParam_zero

theorem stripEndParamReal_one : stripEndParamReal 1 = ⊤ := by
  rw [stripEndParamReal, projIcc_right]
  exact stripEndParam_one

theorem stripEndParamReal_le {y : ℝ} {s : ℝ} (h : y ≤ stripLogistic s) :
    stripEndParamReal y ≤ s :=
  (stripEndParamReal_monotone h).trans_eq (stripEndParamReal_stripLogistic s)

theorem le_stripEndParamReal {y : ℝ} {s : ℝ} (h : stripLogistic s ≤ y) :
    (s : EReal) ≤ stripEndParamReal y :=
  (stripEndParamReal_stripLogistic s).symm.trans_le (stripEndParamReal_monotone h)

end EndParameter

section Chart

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Radial contraction of a point of a chart ball by a factor in the unit interval stays in
the target. -/
theorem smoothTransition_smul_mem_target (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {r : ℝ} (hball : Metric.ball (0 : V) r ⊆ ψ.target) {y : M} (hy : ‖ψ y‖ < r) (c : ℝ) :
    χ c • ψ y ∈ ψ.target := by
  apply hball
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hy

/-- Radial contraction in a chart with a linear boundary plane preserves the boundary label. -/
theorem symm_smoothTransition_smul_mem (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {r : ℝ} (hball : Metric.ball (0 : V) r ⊆ ψ.target) {S : Set M} {Q : Submodule ℝ V}
    (hS : ψ.toOpenPartialHomeomorph.IsImage S Q) {y : M} (hy : y ∈ ψ.source)
    (hyr : ‖ψ y‖ < r) (hyS : y ∈ S) (c : ℝ) : ψ.symm (χ c • ψ y) ∈ S := by
  apply (hS.symm_apply_mem_iff (smoothTransition_smul_mem_target ψ hball hyr c)).mpr
  exact Q.smul_mem _ ((hS.apply_mem_iff hy).mpr hyS)

end Chart

section Main

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : Fin 2 → Set M} {xm xp : M}

/-- The slice of the compactification beyond a left cutoff lies in a centred chart ball. -/
private theorem compact_slice_left {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {r : ℝ}
    (hr : 0 < r) (hx : xm ∈ ψ.source) (hzero : ψ xm = 0)
    {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ∀ s ≤ a, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψ.source ∧ ‖ψ (u (s, t))‖ < r)
    {v : C(EReal × Icc (0 : ℝ) 1, M)} (hvu : ∀ (s : ℝ) t, v (s, t) = u (s, t))
    (hvm : ∀ t, v (⊥, t) = xm) {e : EReal} (he : e ≤ a) (t : Icc (0 : ℝ) 1) :
    v (e, t) ∈ ψ.source ∧ ‖ψ (v (e, t))‖ < r := by
  induction e using EReal.rec with
  | bot => rw [hvm, hzero, norm_zero]; exact ⟨hx, hr⟩
  | top => exact absurd he (by simp)
  | coe s => rw [hvu]; exact hu s (EReal.coe_le_coe_iff.mp he) t t.2

/-- The slice of the compactification beyond a right cutoff lies in a centred chart ball. -/
private theorem compact_slice_right {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {r : ℝ}
    (hr : 0 < r) (hx : xp ∈ ψ.source) (hzero : ψ xp = 0)
    {u : ℝ × ℝ → M} {b : ℝ}
    (hu : ∀ s, b ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψ.source ∧ ‖ψ (u (s, t))‖ < r)
    {v : C(EReal × Icc (0 : ℝ) 1, M)} (hvu : ∀ (s : ℝ) t, v (s, t) = u (s, t))
    (hvp : ∀ t, v (⊤, t) = xp) {e : EReal} (he : (b : EReal) ≤ e) (t : Icc (0 : ℝ) 1) :
    v (e, t) ∈ ψ.source ∧ ‖ψ (v (e, t))‖ < r := by
  induction e using EReal.rec with
  | bot => exact absurd he (by simp)
  | top => rw [hvp, hzero, norm_zero]; exact ⟨hx, hr⟩
  | coe s => rw [hvu]; exact hu s (EReal.coe_le_coe_iff.mp he) t t.2

private theorem chart_symm_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {y : M}
    (hy : y ∈ ψ.source) : ψ.symm (ψ y) = y :=
  ψ.left_inv hy

private theorem symm_zero {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {x : M}
    (hx : x ∈ ψ.source) (hzero : ψ x = 0) : ψ.symm 0 = x := by
  rw [← hzero]
  exact ψ.left_inv hx

/-- The window parameter of a capped strip square. -/
private def windowParam (a b x : ℝ) : ℝ := a + (b - a) * χ (6 * x - 5 / 2)

/-- The left cap at a variable cutoff in compact coordinates. -/
private def leftPiece (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (v : C(EReal × Icc (0 : ℝ) 1, M)) (a : ℝ) (p : 𝕀 × (𝕀 × 𝕀)) : M :=
  ψ.symm (χ (6 * p.2.1) • ψ (v (stripEndParamReal ((1 - p.1) * stripLogistic a),
    stripCapInterval p.2.2)))

/-- The window at a variable pair of cutoffs in compact coordinates. -/
private def windowPiece (v : C(EReal × Icc (0 : ℝ) 1, M)) (a b : ℝ) (p : 𝕀 × (𝕀 × 𝕀)) : M :=
  v (stripEndParamReal ((1 - p.1) * stripLogistic (windowParam a b p.2.1) +
    p.1 * (3 * p.2.1 - 1)), stripCapInterval p.2.2)

/-- The reversed right cap at a variable cutoff in compact coordinates. -/
private def rightPiece (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (v : C(EReal × Icc (0 : ℝ) 1, M)) (b : ℝ) (p : 𝕀 × (𝕀 × 𝕀)) : M :=
  ψ.symm (χ (6 * (1 - p.2.1)) • ψ (v (stripEndParamReal ((1 - p.1) * stripLogistic b + p.1),
    stripCapInterval p.2.2)))

/-- The homotopy moving both cutoffs to infinity. -/
private def capsHomotopyFun (ψm ψp : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (v : C(EReal × Icc (0 : ℝ) 1, M)) (a b : ℝ) (p : 𝕀 × (𝕀 × 𝕀)) : M :=
  if (p.2.1 : ℝ) ≤ 1 / 3 then leftPiece ψm v a p else
    if (p.2.1 : ℝ) ≤ 2 / 3 then windowPiece v a b p else rightPiece ψp v b p

private theorem left_cutoff_le (a : ℝ) (τ : 𝕀) :
    stripEndParamReal ((1 - τ) * stripLogistic a) ≤ a := by
  apply stripEndParamReal_le
  have := stripLogistic_pos a
  nlinarith [τ.2.1, τ.2.2]

private theorem right_cutoff_ge (b : ℝ) (τ : 𝕀) :
    (b : EReal) ≤ stripEndParamReal ((1 - τ) * stripLogistic b + τ) := by
  apply le_stripEndParamReal
  have := stripLogistic_lt_one b
  nlinarith [τ.2.1, τ.2.2]

/-- **Capped squares represent the compactified strip.** A smooth labelled square whose map is
the join of two radial chart caps and the strip window is homotopic, through labelled squares,
to the compactified strip. The charts are centred at the two ends, carry the two labels to
linear planes, and contain a fixed ball around every slice beyond the respective cutoff. -/
theorem labelledHomotopic_stripCapsJoin_compactStripSquare
    {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ F H'} [∀ j, ChartedSpace H' (L j)]
    {u : ℝ × ℝ → M} {a b : ℝ}
    (ψm ψp : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {rm rp : ℝ} (hrm : 0 < rm) (hrp : 0 < rp)
    (hxm : xm ∈ ψm.source) (hψm : ψm xm = 0) (hxp : xp ∈ ψp.source) (hψp : ψp xp = 0)
    (hballm : Metric.ball (0 : V) rm ⊆ ψm.target) (hballp : Metric.ball (0 : V) rp ⊆ ψp.target)
    {Qm₀ Qm₁ Qp₀ Qp₁ : Submodule ℝ V}
    (hLm₀ : ψm.toOpenPartialHomeomorph.IsImage (L 0) Qm₀)
    (hLm₁ : ψm.toOpenPartialHomeomorph.IsImage (L 1) Qm₁)
    (hLp₀ : ψp.toOpenPartialHomeomorph.IsImage (L 0) Qp₀)
    (hLp₁ : ψp.toOpenPartialHomeomorph.IsImage (L 1) Qp₁)
    (hum : ∀ s ≤ a, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψm.source ∧ ‖ψm (u (s, t))‖ < rm)
    (hup : ∀ s, b ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψp.source ∧ ‖ψp (u (s, t))‖ < rp)
    (v : C(EReal × Icc (0 : ℝ) 1, M)) (hvu : ∀ (s : ℝ) t, v (s, t) = u (s, t))
    (hvm : ∀ t, v (⊥, t) = xm) (hvp : ∀ t, v (⊤, t) = xp)
    (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1)
    (W : SmoothLabelledSquare I I' L xm xp)
    (hW : W.map = stripCapsJoin u (stripChartCap ψm u a) (stripChartCap ψp u b) a b) :
    W.toLabelledSquare.LabelledHomotopic (compactStripSquare v hvm hvp hv₀ hv₁) := by
  set cs := compactStripSquare v hvm hvp hv₀ hv₁
  -- the reparametrization of the infinite coordinate at the end of the homotopy
  let α : C(𝕀, 𝕀) := ⟨fun x ↦ projIcc 0 1 zero_le_one (3 * x - 1),
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩
  have hα₀ : α 0 = 0 := by
    change projIcc 0 1 zero_le_one (3 * 0 - 1) = 0
    exact projIcc_of_le_left _ (by norm_num)
  have hα₁ : α 1 = 1 := by
    change projIcc 0 1 zero_le_one (3 * 1 - 1) = 1
    exact projIcc_of_right_le _ (by norm_num)
  let cs' := cs.reparam α stripCapInterval hα₀ hα₁ stripCapInterval_zero stripCapInterval_one
  -- slices of the compactification beyond the cutoffs
  have hsm (τ : 𝕀) (t : Icc (0 : ℝ) 1) :=
    compact_slice_left hrm hxm hψm hum hvu hvm (left_cutoff_le a τ) t
  have hsp (τ : 𝕀) (t : Icc (0 : ℝ) 1) :=
    compact_slice_right hrp hxp hψp hup hvu hvp (right_cutoff_ge b τ) t
  -- continuity of the three pieces
  have hkm : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦
      v (stripEndParamReal ((1 - p.1) * stripLogistic a), stripCapInterval p.2.2) := by
    fun_prop
  have hkp : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦
      v (stripEndParamReal ((1 - p.1) * stripLogistic b + p.1), stripCapInterval p.2.2) := by
    fun_prop
  have hcm : Continuous (leftPiece ψm v a) := by
    have h₁ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ ψm (v (stripEndParamReal
        ((1 - p.1) * stripLogistic a), stripCapInterval p.2.2)) :=
      ψm.contMDiffOn.continuousOn.comp_continuous hkm fun p ↦ (hsm p.1 _).1
    have h₂ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ χ (6 * (p.2.1 : ℝ)) • ψm (v (stripEndParamReal
        ((1 - p.1) * stripLogistic a), stripCapInterval p.2.2)) :=
      (Real.smoothTransition.continuous.comp (by fun_prop)).smul h₁
    exact ψm.symm.contMDiffOn.continuousOn.comp_continuous h₂ fun p ↦
      smoothTransition_smul_mem_target ψm hballm (hsm p.1 _).2 _
  have hcp : Continuous (rightPiece ψp v b) := by
    have h₁ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ ψp (v (stripEndParamReal
        ((1 - p.1) * stripLogistic b + p.1), stripCapInterval p.2.2)) :=
      ψp.contMDiffOn.continuousOn.comp_continuous hkp fun p ↦ (hsp p.1 _).1
    have h₂ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ χ (6 * (1 - (p.2.1 : ℝ))) •
        ψp (v (stripEndParamReal ((1 - p.1) * stripLogistic b + p.1),
          stripCapInterval p.2.2)) :=
      (Real.smoothTransition.continuous.comp (by fun_prop)).smul h₁
    exact ψp.symm.contMDiffOn.continuousOn.comp_continuous h₂ fun p ↦
      smoothTransition_smul_mem_target ψp hballp (hsp p.1 _).2 _
  have hcw : Continuous (windowPiece v a b) := by
    have hg : Continuous fun x : ℝ ↦ windowParam a b x := by
      unfold windowParam
      have := Real.smoothTransition.continuous
      fun_prop
    unfold windowPiece
    fun_prop
  -- the two joins
  have hjoin₁ (p : 𝕀 × (𝕀 × 𝕀)) (hp : (p.2.1 : ℝ) = 1 / 3) :
      leftPiece ψm v a p = windowPiece v a b p := by
    have hw : windowParam a b (1 / 3) = a := by
      rw [windowParam, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero,
        add_zero]
    rw [leftPiece, windowPiece, hp, hw, Real.smoothTransition.one_of_one_le (by norm_num),
      one_smul, chart_symm_apply ψm (hsm p.1 _).1]
    ring_nf
  have hjoin₂ (p : 𝕀 × (𝕀 × 𝕀)) (hp : (p.2.1 : ℝ) = 2 / 3) :
      windowPiece v a b p = rightPiece ψp v b p := by
    have hw : windowParam a b (2 / 3) = b := by
      rw [windowParam, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
      ring
    rw [windowPiece, rightPiece, hp, hw, Real.smoothTransition.one_of_one_le
      (by norm_num), one_smul, chart_symm_apply ψp (hsp p.1 _).1]
    ring_nf
  have hcont : Continuous (capsHomotopyFun ψm ψp v a b) := by
    refine Continuous.if_le hcm (Continuous.if_le hcw hcp (by fun_prop) continuous_const
      hjoin₂) (by fun_prop) continuous_const fun p hp ↦ ?_
    have h : (p.2.1 : ℝ) ≤ 2 / 3 := by rw [hp]; norm_num
    simp only [h, ↓reduceIte]
    exact hjoin₁ p hp
  -- the two ends of the homotopy
  have hstart (q : 𝕀 × 𝕀) : capsHomotopyFun ψm ψp v a b (0, q) =
      W.toLabelledSquare.toContinuousMap q := by
    rw [W.apply_eq, hW]
    unfold capsHomotopyFun stripCapsJoin leftPiece windowPiece rightPiece stripChartCap
      stripCapRadial stripCapReparam stripCapSlice stripCapsWindow windowParam
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
      stripEndParamReal_stripLogistic, hvu]
    rfl
  have hend (q : 𝕀 × 𝕀) : capsHomotopyFun ψm ψp v a b (1, q) = cs'.toContinuousMap q := by
    change _ = v (stripEndParam (α q.1), stripCapInterval q.2)
    unfold capsHomotopyFun leftPiece windowPiece rightPiece
    simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    split_ifs with h₁ h₂
    · rw [stripEndParamReal_zero, hvm, hψm, smul_zero, symm_zero hxm hψm]
      have : α q.1 = 0 :=
        show projIcc 0 1 zero_le_one (3 * (q.1 : ℝ) - 1) = 0 from
          projIcc_of_le_left _ (by linarith)
      rw [this, stripEndParam_zero, hvm]
    · rfl
    · rw [stripEndParamReal_one, hvp, hψp, smul_zero, symm_zero hxp hψp]
      have : α q.1 = 1 :=
        show projIcc 0 1 zero_le_one (3 * (q.1 : ℝ) - 1) = 1 from
          projIcc_of_right_le _ (by linarith)
      rw [this, stripEndParam_one, hvp]
  let G : W.toLabelledSquare.toContinuousMap.Homotopy cs'.toContinuousMap :=
    { toFun := capsHomotopyFun ψm ψp v a b
      continuous_toFun := hcont
      map_zero_left := hstart
      map_one_left := hend }
  have hG : W.toLabelledSquare.LabelledHomotopic cs' := by
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro τ s
      change capsHomotopyFun ψm ψp v a b (τ, (s, 0)) ∈ L 0
      unfold capsHomotopyFun leftPiece windowPiece rightPiece
      simp only [stripCapInterval_zero]
      split_ifs
      · exact symm_smoothTransition_smul_mem ψm hballm hLm₀ (hsm τ 0).1 (hsm τ 0).2 (hv₀ _) _
      · exact hv₀ _
      · exact symm_smoothTransition_smul_mem ψp hballp hLp₀ (hsp τ 0).1 (hsp τ 0).2 (hv₀ _) _
    · intro τ s
      change capsHomotopyFun ψm ψp v a b (τ, (s, 1)) ∈ L 1
      unfold capsHomotopyFun leftPiece windowPiece rightPiece
      simp only [stripCapInterval_one]
      split_ifs
      · exact symm_smoothTransition_smul_mem ψm hballm hLm₁ (hsm τ 1).1 (hsm τ 1).2 (hv₁ _) _
      · exact hv₁ _
      · exact symm_smoothTransition_smul_mem ψp hballp hLp₁ (hsp τ 1).1 (hsp τ 1).2 (hv₁ _) _
    · intro τ t
      change capsHomotopyFun ψm ψp v a b (τ, (0, t)) = xm
      unfold capsHomotopyFun leftPiece
      simp only [Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 3 by norm_num, ↓reduceIte, mul_zero,
        Real.smoothTransition.zero, zero_smul]
      exact symm_zero hxm hψm
    · intro τ t
      change capsHomotopyFun ψm ψp v a b (τ, (1, t)) = xp
      unfold capsHomotopyFun rightPiece
      simp only [Set.Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 3 by norm_num,
        show ¬ (1 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte, sub_self, mul_zero,
        Real.smoothTransition.zero, zero_smul]
      exact symm_zero hxp hψp
  exact hG.trans (cs.labelledHomotopic_reparam α stripCapInterval hα₀ hα₁
    stripCapInterval_zero stripCapInterval_one).symm

end Main

end JainFirst
