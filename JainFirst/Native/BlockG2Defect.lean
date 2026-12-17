module

public import JainFirst.Native.BlockG2Preglue
public import JainFirst.GluingNativeResidual
public import JainFirst.StripGluingLp
import all JainFirst.StripGluingLp
import all TauCeti.Geometry.Symplectic.Floer.Pregluing
import all TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Exponential error on the actual block pregluing neck

The pushed-forward product structure is only required to be continuous near the
actual corner. Its arbitrary extension outside the chart is not assumed smooth.
The end estimates supplied by the native block pregluing theorem then bound the
actual coordinate Cauchy--Riemann residual on the neck exponentially.

This is the local geometric defect estimate. A completed native nonlinear chart,
its global bundle frame and the uniform inverse remain separate obligations.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open TauCeti.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem neckError_of_local_coefficient
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (form₀ : SymplecticForm V) (A : V → V →L[ℝ] V) (hA : ContinuousAt A 0)
    {u v : ℝ × ℝ → V} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
        ‖u (s, r)‖ + ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
        ‖v (s, r)‖ + ‖fderivWithin ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (δ * s)) :
    ∃ K > 0, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖form₀.floerOperator (fun _ ↦ A) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ 0) u v R) z‖ ≤ K * Real.exp (-(δ * R)) := by
  have hu' : ∀ᶠ s in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
        ‖u (s, r) - 0‖ + ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (-(δ * s)) := by simpa only [sub_zero] using hu
  have hv' : ∀ᶠ s in atBot, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
        ‖v (s, r) - 0‖ + ‖fderivWithin ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (δ * s) := by simpa only [sub_zero] using hv
  obtain ⟨B, hB, hends⟩ :=
    StripGluing.eventually_translated_within_end_bounds hC hδ hu' hv'
  have hbound : ∀ᶠ y in 𝓝 (0 : V), ‖A y‖ < ‖A 0‖ + 1 :=
    hA.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hbound
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(δ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hsmall : ∀ᶠ R : ℝ in atTop, 2 * B * Real.exp (-(δ * R)) < ε := by
    have hlim := hexp.const_mul (2 * B)
    simp only [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hε)
  obtain ⟨c, hc⟩ := exists_abs_deriv_pregluingCutoff_le
  let c' := max c 0
  let M := ‖A 0‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨(1 + M) * (1 + c') * (2 * B), by dsimp [c']; positivity, ?_⟩
  filter_upwards [hends, hsmall] with R hR hsmallR
  intro z hz
  have he := hR z hz
  have hval : ‖preglue (fun _ ↦ 0) u v R z‖ ≤
      2 * B * Real.exp (-(δ * R)) := by
    have hn := norm_preglue_sub_le (x := fun _ ↦ (0 : V))
      (u := u) (v := v) (R := R) (z := z)
    simp only [sub_zero] at hn he
    linarith [norm_nonneg (fderiv ℝ u (z + (R, 0))),
      norm_nonneg (fderiv ℝ v (z - (R, 0)))]
  have hAb : ‖A (preglue (fun _ ↦ 0) u v R z)‖ ≤ M :=
    (hball (mem_ball_zero_iff.mpr (hval.trans_lt hsmallR))).le
  have hF := form₀.norm_floerOperator_preglue_le (J := fun _ ↦ A)
    (H := fun _ _ ↦ 0) (x := fun _ ↦ 0) (B := c')
    (by simpa only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply] using
      hasDerivAt_const z.2 (0 : V)) he.1 he.2.1 hAb (L := 0) le_rfl
    (by simp only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply,
      sub_self, norm_zero, zero_mul, le_refl])
    ((hc z.1).trans (le_max_left _ _)) ((hc (-z.1)).trans (le_max_left _ _))
  simp only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply,
    ContinuousLinearMap.smulRight_zero, sub_zero, mul_zero, add_zero] at hF he
  have hsum := add_le_add he.2.2.1 he.2.2.2
  refine hF.trans ?_
  calc
    _ ≤ ((1 + M) * (1 + c')) * (2 * (B * Real.exp (-(δ * R)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp [c']; positivity)
    _ = _ := by ring

open Slice.Block

/-- The geometric U1 pregluing has an exponentially small coordinate equation on its
neck, for actual block strips. The coefficient is the pushed-forward actual product
structure; no global smooth extension of that partial-chart coefficient is assumed. -/
theorem exists_commonChart_neckError {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) {input output : Chord t}
    (u : NativeInterface.Strip (cornerChord p) output)
    (v : NativeInterface.Strip input (cornerChord p)) :
    let n := finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n)),
      p.val ∈ ψ.source ∧ ψ p.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (TiltedTorus.vertexTorus t) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      ∃ δ > 0, ∃ K > 0, ∀ᶠ R : ℝ in atTop,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
          (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u.map) (stripMap v.map) R) closedStrip ∧
        (∀ s, StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) R (s, 0) ∈ TiltedTorus.vertexTorus t) ∧
        (∀ s, StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) R (s, 1) ∈ trine) ∧
        ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          ‖(stripEndSymplecticForm n).floerOperator
            (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
              ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R) z‖ ≤
              K * Real.exp (-(δ * R)) := by
  obtain ⟨ψ, P₁, hp, hzero, hlo, hhi, hdisj, δ, hδ, C, hC, hu, hv, hglue⟩ :=
    exists_commonChart_pregluing ht0 ht p u v
  have hstrip : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp
  have htarget : (0 : BoundaryCoordinates _) ∈ ψ.target := hzero ▸ ψ.map_source hp
  have hA : ContinuousAt
      ((potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph) 0 :=
    ((potentialProductStructure (Fin 3)).contDiffOn_chartPushforward
      ψ.contMDiffOn ψ.symm.contMDiffOn).continuousOn.continuousAt
        (ψ.open_target.mem_nhds htarget)
  have hdu : ∀ᶠ s in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (ψ ∘ stripMap u.map)
        (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
      ‖(ψ ∘ stripMap u.map) (s, r)‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap u.map) (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (-(δ * s)) := by
    filter_upwards [hu] with s hs
    intro r hr
    refine ⟨?_, by simpa only [Function.comp_apply, ← hstrip, neg_mul] using (hs r hr).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (ψ.mdifferentiableAt (by simp) (hs r hr).1).comp_mdifferentiableWithinAt
    simpa only [← hstrip] using u.smooth.mdifferentiableOn (by simp) (s, r) hr
  have hdv : ∀ᶠ s in atBot, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (ψ ∘ stripMap v.map)
        (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
      ‖(ψ ∘ stripMap v.map) (s, r)‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap v.map) (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (δ * s) := by
    filter_upwards [hv] with s hs
    intro r hr
    refine ⟨?_, by simpa only [Function.comp_apply, ← hstrip] using (hs r hr).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (ψ.mdifferentiableAt (by simp) (hs r hr).1).comp_mdifferentiableWithinAt
    simpa only [← hstrip] using v.smooth.mdifferentiableOn (by simp) (s, r) hr
  obtain ⟨K, hK, herror⟩ := neckError_of_local_coefficient (stripEndSymplecticForm _)
    _ hA hC hδ hdu hdv
  refine ⟨ψ, P₁, hp, hzero, hlo, hhi, hdisj, δ, hδ, K, hK, ?_⟩
  filter_upwards [hglue, herror] with R hg he
  exact ⟨hg.1, hg.2.1, hg.2.2, he⟩

end JainFirst.Native.BlockG2
