module

public import JainFirst.EmbeddedStripAreaBound
public import JainFirst.NativeStripDensityBound
public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
import all JainFirst.StripBubble3ManifoldJets
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessRescaling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Confined density bound and blow-up centers

Package P4 (first half) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copies of

* `exists_abs_eval₂_le_ambient_tangent_product` (`JainFirst/EmbeddedStripAreaBound.lean`),
* `exists_nativeComplexDensity_le_gradient_sq` and `exists_native_blowup_centers_of_concentrated_mass`
  (`JainFirst/NativeStripDensityBound.lean`)

for a target which need not be compact. The only use of compactness of the target in the base proofs is the finite
subcover of `univ` by the balls on which the pulled-back form is bounded; here the balls cover a compact set `K`,
so the form bound holds at the points of `K`, and the native density is dominated by the squared embedded gradient
for every strip with values in `K`, with one constant.
-/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Confined form bound.** Copy of `exists_abs_eval₂_le_ambient_tangent_product` for a target which need not
be compact: the evaluations of the actual smooth two-form are bounded by the product of the actual embedded tangent
norms, uniformly at the points of a compact set `K`. -/
theorem exists_abs_eval₂_le_ambient_tangent_product_confined
    (form : SmoothTwoForm I M) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ (v w : TangentSpace I x),
      |form.eval₂ x v w| ≤ C * (‖mvfderiv I e x v‖ * ‖mvfderiv I e x w‖) := by
  classical
  have hlocal (x : M) : ∃ r > 0, ∃ C > 0, ∀ y : M, e y ∈ ball (e x) r →
      ∀ v w : TangentSpace I y,
        |form.eval₂ y v w| ≤ C * (‖mvfderiv I e y v‖ * ‖mvfderiv I e y w‖) := by
    obtain ⟨U, hU, hx, re, hre, hid⟩ := (he'.isImmersionAt x).exists_contMDiffOn_retraction he
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU (e x) hx
    let α : W → W [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, W) I re form.val
    have hα : ContinuousOn α U := (form.contDiffOn_mpullback hU hre).continuousOn
    have hrU' : closedBall (e x) (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨C, hC⟩ := (isCompact_closedBall (e x) (r / 2)).exists_bound_of_continuousOn
      (hα.mono hrU')
    let B := max 1 C
    refine ⟨r / 2, half_pos hr, B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro y hy v w
    have hye : e y ∈ U := hrU' (ball_subset_closedBall hy)
    have heq : re ∘ e =ᶠ[𝓝 y] id := by
      filter_upwards [(hU.preimage he.continuous).mem_nhds hye] with p hp
      exact hid p hp
    have hd : MDifferentiableAt 𝓘(ℝ, W) I re (e y) :=
      (hre.contMDiffAt (hU.mem_nhds hye)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt I 𝓘(ℝ, W) e y := he'.contMDiff.mdifferentiable (by simp) y
    have hform : mpullback I 𝓘(ℝ, W) e α y = form.val y := by
      rw [show α = mpullback 𝓘(ℝ, W) I re form.val from rfl,
        ← mpullback_comp_at hde hd, heq.mpullback_eq, mpullback_id]
    have hEval : form.eval₂ y v w = α (e y) ![mvfderiv I e y v, mvfderiv I e y w] := by
      rw [SmoothBundleForm.eval₂_apply, ← hform, mpullback_apply_pair]
      rfl
    rw [hEval, ← Real.norm_eq_abs]
    have hnorm := (α (e y)).le_opNorm ![mvfderiv I e y v, mvfderiv I e y w]
    rw [Fin.prod_univ_two] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      ((hC _ (ball_subset_closedBall hy)).trans (le_max_right _ _)) (by positivity))
  choose r hr C hC hloc using hlocal
  let U (x : M) := e ⁻¹' ball (e x) (r x)
  have hU (x : M) : IsOpen (U x) := isOpen_ball.preimage he.continuous
  have hcover : K ⊆ ⋃ x, U x := fun x _ ↦
    mem_iUnion.2 ⟨x, mem_ball_self (hr x)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU hcover
  let B := 1 + ∑ x ∈ F, C x
  have hB : 0 < B := by
    dsimp [B]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ ↦ (hC x).le)
  refine ⟨B, hB, fun x hx v w ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF hx)
  have hCB : C y ≤ B := by
    have h := Finset.single_le_sum (f := C) (fun z _ ↦ (hC z).le) hy
    dsimp [B]
    linarith
  exact (hloc y x hxy v w).trans (mul_le_mul_of_nonneg_right hCB (by positivity))

variable {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- **Confined native density bound.** Copy of `exists_nativeComplexDensity_le_gradient_sq` for strips with
values in a compact set `K` of a target which need not be compact: the actual native area density is dominated by
the squared norm of the embedded within derivative, with one constant for all such strips. -/
theorem exists_nativeComplexDensity_le_gradient_sq_confined
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ (u : Floer.Strip D input output), range u.map ⊆ K → ∀ z : ℂ,
      u.complexDensity z ≤ C * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2 := by
  obtain ⟨C, hC, hω⟩ := exists_abs_eval₂_le_ambient_tangent_product_confined form he he' hK
  refine ⟨C, hC, fun u huK z ↦ ?_⟩
  by_cases hz : z.im ∈ Ioo (0 : ℝ) 1
  · let U := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}
    have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
    have hnd : complexStrip ∈ 𝓝 z := mem_of_superset (hU.mem_nhds hz)
      (fun _ ha ↦ Ioo_subset_Icc_self ha)
    have hu := ((u.complexMap_smoothOn (Ω := U) Subset.rfl).contMDiffAt
      (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    have hchain (a : ℂ) : mvfderiv I e (u.complexMap z)
        (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z a) =
        fderivWithin ℝ (e ∘ u.complexMap) complexStrip z a := by
      rw [fderivWithin_of_mem_nhds hnd, ← mvfderiv_eq_fderiv_apply,
        mvfderiv_comp_apply z (he'.contMDiff.mdifferentiable (by simp) _) hu]
    have ha := hω (u.complexMap z) (Strip.complexMap_mem_of_range_subset huK z)
      (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z Complex.I)
    rw [hchain 1, hchain Complex.I] at ha
    rw [← u.complexMap_areaDensity hH hz, boundaryAreaDensity, mfderivWithin_univ]
    refine (le_abs_self _).trans (ha.trans ?_)
    let L := fderivWithin ℝ (e ∘ u.complexMap) complexStrip z
    have h₁ : ‖L 1‖ ≤ ‖L‖ := by simpa only [norm_one, mul_one] using L.le_opNorm (1 : ℂ)
    have h₂ : ‖L Complex.I‖ ≤ ‖L‖ := by
      simpa only [Complex.norm_I, mul_one] using L.le_opNorm Complex.I
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)) hC.le
  · have hpre : z ∉ Complex.equivRealProdCLM ⁻¹' Floer.openStrip := hz
    rw [Floer.Strip.complexDensity, indicator_of_notMem hpre]
    positivity

/-- **Confined blow-up centers.** Copy of `exists_native_blowup_centers_of_concentrated_mass` for strips with
values in a compact set `K` of a target which need not be compact: at every concentration point there are actual
centers in the closed strip with embedded derivative tending to infinity. -/
theorem exists_native_blowup_centers_of_concentrated_mass_confined
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip D input output) (huK : ∀ n, range (u n).map ⊆ K)
    {δ : ℝ} (hδ : 0 < δ) {z₀ : ℂ}
    (hmass : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono σ ∧ (∀ n, z n ∈ complexStrip) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto (fun n ↦
        ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip (z n)‖) atTop atTop := by
  obtain ⟨C, hC, hbound⟩ := exists_nativeComplexDensity_le_gradient_sq_confined he he' hH hK
    (input := input) (output := output)
  obtain ⟨σ, hσ, z, hz, hlim, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n z ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖)
      hδ (measure_singleton z₀) ⟨1, one_pos, (measure_ball_lt_top).ne⟩
      (fun B ↦ ⟨C * (max B 0) ^ 2, fun n z _ hz ↦ (hbound (u n) (huK n) z).trans
        (mul_le_mul_of_nonneg_left (by gcongr; exact hz.trans (le_max_left _ _)) hC.le)⟩)
      hmass
  exact ⟨σ, z, hσ, hz, hlim, hblow⟩

end JainFirst.Unconditional.CrossBlock.Confined
