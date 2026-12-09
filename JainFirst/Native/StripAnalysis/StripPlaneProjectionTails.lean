module

public import JainFirst.Native.StripAnalysis.StripPlaneProjection
public import JainFirst.Native.StripAnalysis.TailC1Composition
public import TauCeti.Geometry.Symplectic.Duality
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import all JainFirst.Floer.Strip

/-!
# Projection and Lagrangian limits of actual strip boundary planes

An injective limiting frame gives a smooth orthogonal projector near the end value.
The actual frame's within-strip derivative controls the longitudinal derivative on each
edge. Lagrangianity of the limiting range follows from continuity of the same form.
-/

public noncomputable section

open Filter Function Metric Module Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open Floer

variable {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Pt" => (ℝ × ℝ)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The genuine one-variable derivative of a trace family is the horizontal
within-closed-strip derivative. -/
theorem hasDerivAt_closedStrip_horizontal {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Pt → Z} {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableWithinAt ℝ f closedStrip (s, t)) :
    HasDerivAt (fun r : ℝ ↦ f (r, t)) (fderivWithin ℝ f closedStrip (s, t) (1, 0)) s :=
  hf.hasFDerivWithinAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    (Eventually.of_forall fun _ ↦ ht)

private theorem eventually_nhds_of_eventually_tail (positive : Bool) {p : ℝ → Prop}
    (h : ∀ᶠ s in tail positive, p s) : ∀ᶠ s in tail positive, ∀ᶠ r in 𝓝 s, p r := by
  cases positive
  · obtain ⟨R, hR⟩ := eventually_atBot.mp h
    filter_upwards [eventually_lt_atBot R] with s hs
    filter_upwards [Iio_mem_nhds hs] with r hr
    exact hR r (le_of_lt hr)
  · obtain ⟨R, hR⟩ := eventually_atTop.mp h
    filter_upwards [eventually_gt_atTop R] with s hs
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact hR r (le_of_lt hr)

/-- A (C^1)-decaying end transition produces the same (C^1) decay for the exact
orthogonal projector onto the moving boundary ranges. -/
theorem exists_stripPlaneProjection_tail_C1
    (A : Pt → F →L[ℝ] V) (A₀ : F →L[ℝ] V) (hA₀ : Injective A₀)
    (positive : Bool) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0)) {C : ℝ} (hC : 0 < C)
    (hTail : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A closedStrip (s, t) ∧
      ‖A (s, t) - A₀‖ + ‖fderivWithin ℝ A closedStrip (s, t)‖ ≤ C * ρ s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (P : ℝ → Submodule ℝ V)
    (hP : ∀ᶠ s in tail positive, P s = (A (s, t)).range) :
    ∃ B > 0, ∀ᶠ s in tail positive, ‖(P s).starProjection - A₀.range.starProjection‖ +
      ‖deriv (fun r ↦ (P r).starProjection) s‖ ≤ B * ρ s := by
  let g := fun B : F →L[ℝ] V ↦ B.range.starProjection
  have hg : ContDiffAt ℝ 1 g A₀ := contDiffAt_id.starProjection_range hA₀
  obtain ⟨B, hB, hEst⟩ := exists_closedStrip_tail_C1_comp g hg hρ hC hTail
  have hNear : ∀ᶠ s in tail positive, ContDiffAt ℝ 1 g (A (s, t)) := by
    obtain ⟨O, hO, hG⟩ := hg.contDiffOn (le_refl 1) (by norm_num)
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp hO
    have hSmall : ∀ᶠ s in tail positive, C * ρ s < r := by
      have hl := hρ.const_mul C
      rw [mul_zero] at hl
      exact hl.eventually (Iio_mem_nhds hr)
    filter_upwards [hTail, hSmall] with s hs hSm
    have hBall : A (s, t) ∈ ball A₀ r := by
      rw [mem_ball, dist_eq_norm]
      exact ((le_add_of_nonneg_right (norm_nonneg (fderivWithin ℝ A closedStrip (s, t)))).trans (hs t ht).2).trans_lt hSm
    exact (hG.mono hrO).contDiffAt (isOpen_ball.mem_nhds hBall)
  -- The eventual equality is used locally on both principal strip end filters.
  have hEq : ∀ᶠ s in tail positive, (P s).starProjection = g (A (s, t)) :=
    hP.mono fun s hs ↦ congrArg (fun L : Submodule ℝ V ↦ L.starProjection) hs
  refine ⟨B, hB, ?_⟩
  filter_upwards [hTail, hEst, hNear, hEq, eventually_nhds_of_eventually_tail positive hEq]
    with s hs hE hD hEq₀ hLoc
  have hDiff : DifferentiableWithinAt ℝ (g ∘ A) closedStrip (s, t) :=
    hD.differentiableAt_one.comp_differentiableWithinAt (s, t) (hs t ht).1
  have hd := hasDerivAt_closedStrip_horizontal ht hDiff
  have hd' := hd.congr_of_eventuallyEq (show
    (fun r ↦ (P r).starProjection) =ᶠ[𝓝 s] (fun r ↦ (g ∘ A) (r, t)) from hLoc)
  rw [hEq₀, hd'.deriv]
  have hnorm := (fderivWithin ℝ (g ∘ A) closedStrip (s, t)).le_opNorm ((1 : ℝ), (0 : ℝ))
  rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by norm_num [Prod.norm_def], mul_one] at hnorm
  exact (add_le_add le_rfl hnorm).trans (hE t ht)

omit [FiniteDimensional ℝ F] in
/-- The limiting injective range of half rank is Lagrangian when the actual ranges
are eventually Lagrangian for the same fixed form. -/
theorem isLagrangian_range_of_tendsto
    (form : SymplecticForm V) (A : ℝ → F →L[ℝ] V) (A₀ : F →L[ℝ] V) (hA₀ : Injective A₀)
    (hRank : 2 * finrank ℝ F = finrank ℝ V) {ℓ : Filter ℝ} [ℓ.NeBot]
    (hA : Tendsto A ℓ (𝓝 A₀)) (hLag : ∀ᶠ s in ℓ, form.IsLagrangian (A s).range) :
    form.IsLagrangian A₀.range := by
  apply SymplecticForm.IsIsotropic.isLagrangian_of_finrank
  · apply SymplecticForm.isIsotropic_iff.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hc : Continuous (fun B : F →L[ℝ] V ↦ form (B x) (B y)) :=
      form.continuous_apply_comp (continuous_id.clm_apply continuous_const)
        (continuous_id.clm_apply continuous_const)
    have ht := (hc.continuousAt (x := A₀)).tendsto.comp hA
    have hzero : (fun s ↦ form (A s x) (A s y)) =ᶠ[ℓ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hLag] with s hs
      exact SymplecticForm.isIsotropic_iff.mp hs.isIsotropic _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hzero.symm)
  · rw [show finrank ℝ A₀.range = finrank ℝ F from LinearMap.finrank_range_of_inj hA₀]
    exact hRank

end JainFirst.Native.StripAnalysis

