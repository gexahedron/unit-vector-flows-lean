module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationCurvatureTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform all-neck curvature of the same moving relative homotopy

The actual Hamiltonian consists of two original admissible members translated
by the neck parameter, with the original scalar gate. Its longitudinal
curvature is exactly the gated sum of their translated curvatures. Both
translations preserve the strip measure, including when their supports
overlap. The original relative parameter multiplier is bounded by one, so
one affine norm bound works for every nonnegative neck.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationCurvature

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)

/-- The literal original longitudinal curvature of the assembled datum.
The term contributed by the autonomous base is zero. -/
theorem data_curvature (bplus bminus : Λ) (T : ℝ) (z : R2) (x : M) :
    (data Kplus Kminus bplus bminus T).curvature z x =
      gate T * ((Kplus.data bplus).curvature (z + (T, 0)) x +
        (Kminus.data bminus).curvature (z + (-T, 0)) x) := by
  rcases z with ⟨s, t⟩
  have hread :
      (fun r : ℝ ↦ (data Kplus Kminus bplus bminus T).hamiltonian ((r, t), x)) =
      fun r : ℝ ↦ gate T *
        ((Kplus.data bplus).hamiltonian ((r + T, t), x) +
          (Kminus.data bminus).hamiltonian ((r - T, t), x)) +
        (1 - 2 * gate T) * A.hamiltonian (t, x) := by
    funext r
    rw [data_hamiltonian, member_hamiltonian, member_hamiltonian]
    ring
  have hp := (hasDerivAt_hamiltonian_length (Kplus.data bplus) (s + T) t x).comp s
    ((hasDerivAt_id s).add_const T)
  have hm := (hasDerivAt_hamiltonian_length (Kminus.data bminus) (s - T) t x).comp s
    ((hasDerivAt_id s).sub_const T)
  have hd := ((hp.add hm).const_mul (gate T)).add_const
    ((1 - 2 * gate T) * A.hamiltonian (t, x))
  rw [curvature_eq_longitudinal_deriv, hread]
  simpa only [Function.comp_def, Pi.add_apply, id_eq, mul_one, Prod.mk_add_mk,
    add_zero, sub_eq_add_neg]
    using hd.deriv

/-- The pointwise bound keeps both profiles, with no disjointness premise. -/
theorem abs_data_curvature_le (bplus bminus : Λ) (T : ℝ) (z : R2) (x : M) :
    |(data Kplus Kminus bplus bminus T).curvature z x| ≤
      |(Kplus.data bplus).curvature (z + (T, 0)) x| +
        |(Kminus.data bminus).curvature (z + (-T, 0)) x| := by
  rw [data_curvature, abs_mul, abs_of_nonneg (gate_mem_Icc T).1]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (gate_mem_Icc T).1).trans
    (mul_le_of_le_one_left (by positivity) (gate_mem_Icc T).2)

/-- The full assembled curvature is integrable along every continuous map. -/
theorem integrable_data_curvature (bplus bminus : Λ) (T : ℝ)
    (v : R2 → M) (hv : Continuous v) :
    IntegrableOn
      (fun z ↦ (data Kplus Kminus bplus bminus T).curvature z (v z)) openStrip := by
  have hp := integrable_curvature_translate (Kplus.data bplus)
    (Kplus.cylindricalEnds bplus) T v hv
  have hm := integrable_curvature_translate (Kminus.data bminus)
    (Kminus.cylindricalEnds bminus) (-T) v hv
  simpa only [IntegrableOn, data_curvature, Pi.add_apply] using (hp.add hm).const_mul (gate T)

/-- Integration retains the same maps translated against the two original
profiles, at every real neck parameter. -/
theorem data_curvatureCost_le (bplus bminus : Λ) (T : ℝ)
    (v : R2 → M) (hv : Continuous v) :
    (∫ z in openStrip, |(data Kplus Kminus bplus bminus T).curvature z (v z)|) ≤
      (∫ z in openStrip, |(Kplus.data bplus).curvature z (v (z - (T, 0)))|) +
        ∫ z in openStrip, |(Kminus.data bminus).curvature z (v (z - (-T, 0)))| := by
  have hp := (integrable_curvature_translate (Kplus.data bplus)
    (Kplus.cylindricalEnds bplus) T v hv).abs
  have hm := (integrable_curvature_translate (Kminus.data bminus)
    (Kminus.cylindricalEnds bminus) (-T) v hv).abs
  have hd := (integrable_data_curvature Kplus Kminus bplus bminus T v hv).abs
  have hle := integral_mono_ae hd (hp.add hm)
    (Eventually.of_forall fun z ↦ abs_data_curvature_le Kplus Kminus bplus bminus T z (v z))
  simp only [Pi.add_apply] at hle
  rw [integral_add hp hm, integral_abs_curvature_translate,
    integral_abs_curvature_translate] at hle
  exact hle

/-- The actual two shifted original Hilbert parameters have a common bound
independent of the neck. -/
theorem norm_shiftedParameter_le (b c : Λ) {T : ℝ} (hT : 0 ≤ T) :
    ‖shiftedParameter b T c‖ ≤ ‖b‖ + ‖c‖ := by
  apply (norm_add_le b (relativeScale T • c)).trans
  apply add_le_add le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (relativeScale_nonneg T)]
  exact mul_le_of_le_one_left (norm_nonneg c) (relativeScale_le_one hT)

/-- The two Hamiltonian ends used in the correction are the literal
autonomous endpoints of this same translated relative datum. -/
theorem translatedData_cylindricalEnds (bplus bminus : Λ) {T : ℝ} (hT : 0 ≤ T)
    (c : Λ × Λ) :
    (translatedData Kplus Kminus bplus bminus T c).CylindricalEnds (T + 1)
      (fun t x ↦ A.hamiltonian (t, x)) (fun t x ↦ A.hamiltonian (t, x)) := by
  have h := translatedData_exact_tails Kplus Kminus bplus bminus hT c
  constructor
  · intro s hs t x
    exact h.hamiltonian s (Or.inl (by change s ≤ -T; linarith)) t x
  · intro s hs t x
    exact h.hamiltonian s (Or.inr (by change T + 1 ≤ s; exact hs.le)) t x

/-- One affine bound in the original relative parameter norm controls all
nonnegative neck lengths and every continuous map in the fixed target window. -/
theorem exists_translatedData_curvature_cost_bound (bplus bminus : Λ)
    {C : Set M} (hC : IsCompact C) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ T ≥ 0, ∀ (c : Λ × Λ) (v : R2 → M),
      Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip,
        |(translatedData Kplus Kminus bplus bminus T c).curvature z (v z)|) ≤
        B₀ + B₁ * ‖c‖ := by
  obtain ⟨Bp₀, Bp₁, hBp₀, hBp₁, hpCost⟩ := Kplus.curvature_bound hC
  obtain ⟨Bm₀, Bm₁, hBm₀, hBm₁, hmCost⟩ := Kminus.curvature_bound hC
  refine ⟨(Bp₀ + Bp₁ * ‖bplus‖) + (Bm₀ + Bm₁ * ‖bminus‖), Bp₁ + Bm₁,
    by positivity, add_nonneg hBp₁ hBm₁, fun T hT c v hv hvC ↦ ?_⟩
  have hvShift (r : ℝ) : ∀ z ∈ openStrip, v (z - (r, 0)) ∈ C := by
    intro z hz
    apply hvC
    simpa only [openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero] using hz
  have hp := hpCost (shiftedParameter bplus T c.1)
    (fun z ↦ v (z - (T, 0))) (hv.comp (continuous_id.sub continuous_const)) (hvShift T)
  have hm := hmCost (shiftedParameter bminus T c.2)
    (fun z ↦ v (z - (-T, 0))) (hv.comp (continuous_id.sub continuous_const)) (hvShift (-T))
  have hbp : ‖shiftedParameter bplus T c.1‖ ≤ ‖bplus‖ + ‖c‖ :=
    (norm_shiftedParameter_le bplus c.1 hT).trans (add_le_add le_rfl (norm_fst_le c))
  have hbm : ‖shiftedParameter bminus T c.2‖ ≤ ‖bminus‖ + ‖c‖ :=
    (norm_shiftedParameter_le bminus c.2 hT).trans (add_le_add le_rfl (norm_snd_le c))
  calc
    (∫ z in openStrip,
        |(translatedData Kplus Kminus bplus bminus T c).curvature z (v z)|) ≤
      (∫ z in openStrip,
        |(Kplus.data (shiftedParameter bplus T c.1)).curvature z (v (z - (T, 0)))|) +
        ∫ z in openStrip,
          |(Kminus.data (shiftedParameter bminus T c.2)).curvature z (v (z - (-T, 0)))| :=
      data_curvatureCost_le Kplus Kminus _ _ T v hv
    _ ≤ (Bp₀ + Bp₁ * (‖bplus‖ + ‖c‖)) + (Bm₀ + Bm₁ * (‖bminus‖ + ‖c‖)) :=
      add_le_add
        (hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbp hBp₁)))
        (hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbm hBm₁)))
    _ = _ := by ring

/-- Fixing one permitted relative-parameter ball produces one bound before
all neck parameters and all strips. No compactness of the Hilbert ball is used. -/
theorem exists_translatedData_uniform_curvature_cost_on_ball (bplus bminus : Λ)
    {C : Set M} (hC : IsCompact C) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T ≥ 0, ∀ c ∈ closedBall (0 : Λ × Λ) r,
      ∀ v : R2 → M, Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip,
        |(translatedData Kplus Kminus bplus bminus T c).curvature z (v z)|) ≤ B := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hcost⟩ :=
    exists_translatedData_curvature_cost_bound Kplus Kminus bplus bminus hC
  refine ⟨B₀ + B₁ * r, by positivity, fun T hT c hc v hv hvC ↦ ?_⟩
  have hnorm : ‖c‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hc
  exact (hcost T hT c v hv hvC).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hB₁))

end JainFirst.Pairwise.NativeRelativeContinuationMoving
