module

public import JainFirst.Native.BlockG2Defect
public import JainFirst.StripGluingCoefficients
import all JainFirst.Native.BlockG2Preglue
import all JainFirst.StripGluingLp
import all JainFirst.StripGluingChartBounds
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The actual block neck's linearized coefficient

The pushed-forward product structure and its real derivative give the full
first-order jet coefficient, including the zeroth-order term multiplying the
base map's time derivative. This coefficient converges exponentially to the
stationary corner coefficient on the fixed neck. It is a geometric coefficient
estimate, not a declaration that the unspecified global strip derivative has a
right inverse. Identification with the completed nonlinear derivative and the
global splice commutator remain explicit obligations.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 TauCeti.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem preglue_C1_of_within_tails
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : ℝ × ℝ → V} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
        ‖u (s, r)‖ + ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, r) ∧
        ‖v (s, r)‖ + ‖fderivWithin ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, r)‖ ≤
          C * Real.exp (δ * s)) :
    ∃ B > 0, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖preglue (fun _ ↦ 0) u v R z‖ +
        ‖fderiv ℝ (preglue (fun _ ↦ 0) u v R) z‖ ≤ B * Real.exp (-(δ * R)) := by
  obtain ⟨K, hK, hends⟩ :=
    StripGluing.eventually_translated_within_end_bounds (u := u) (v := v) (a := (0 : V))
      hC hδ (by simpa only [sub_zero] using hu) (by simpa only [sub_zero] using hv)
  obtain ⟨c, hc⟩ := exists_abs_deriv_pregluingCutoff_le
  let c' := max c 0
  refine ⟨2 * (c' + 2) * K, by dsimp [c']; positivity, ?_⟩
  filter_upwards [hends] with R hR
  intro z hz
  have he := hR z hz
  simp only [sub_zero] at he
  have hval := norm_preglue_sub_le (x := fun _ ↦ (0 : V))
    (u := u) (v := v) (R := R) (z := z)
  have hd := norm_fderiv_preglue_sub_le (hasDerivAt_const z.2 (0 : V)) he.1 he.2.1
  simp only [sub_zero, ContinuousLinearMap.smulRight_zero] at hval hd
  have hb₀ : |deriv pregluingCutoff z.1| ≤ c' := (hc _).trans (le_max_left _ _)
  have hb₁ : |deriv pregluingCutoff (-z.1)| ≤ c' := (hc _).trans (le_max_left _ _)
  have hn₀ := mul_le_mul_of_nonneg_right hb₀ (norm_nonneg (u (z + (R, 0))))
  have hn₁ := mul_le_mul_of_nonneg_right hb₁ (norm_nonneg (v (z - (R, 0))))
  have he₀ := he.2.2.1
  have he₁ := he.2.2.2
  have hc' : 0 ≤ c' := le_max_right _ _
  nlinarith [norm_nonneg (u (z + (R, 0))), norm_nonneg (v (z - (R, 0))),
    norm_nonneg (fderiv ℝ u (z + (R, 0))), norm_nonneg (fderiv ℝ v (z - (R, 0)))]

private theorem neckCoefficient_of_C1_size
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → V →L[ℝ] V) (hA : ContDiffAt ℝ 1 A 0)
    (w : ℝ → ℝ × ℝ → V) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hw : ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖w R z‖ + ‖fderiv ℝ (w R) z‖ ≤ B * Real.exp (-(δ * R))) :
    ∃ K > 0, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖StripGluing.quasilinearJetCoefficient (A (w R z)) (fderiv ℝ A (w R z)) 0
          (fderiv ℝ (w R) z (0, 1)) -
        StripGluing.quasilinearJetCoefficient (A 0) 0 0 0‖ ≤
          K * Real.exp (-(δ * R)) := by
  obtain ⟨L, hL, r, hr, hlocal⟩ :=
    StripGluing.exists_local_C1_bound (g := fun y ↦ A y - A 0)
      (hA.sub contDiffAt_const) (sub_self _)
  have hexp : Tendsto (fun R : ℝ ↦ B * Real.exp (-(δ * R))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul B
  refine ⟨L * B, mul_pos hL hB, ?_⟩
  filter_upwards [hw, hexp.eventually (gt_mem_nhds hr)] with R hR hsmall
  intro z hz
  have hsize := hR z hz
  have hmem : w R z ∈ ball (0 : V) r :=
    mem_ball_zero_iff.mpr ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt
      (hsize.trans_lt hsmall))
  have h := hlocal _ hmem
  have hdA : ‖fderiv ℝ A (w R z)‖ ≤ L := by
    simpa only [fderiv_sub_const] using h.2.2
  have ht : ‖fderiv ℝ (w R) z (0, 1)‖ ≤ ‖fderiv ℝ (w R) z‖ := by
    simpa using (fderiv ℝ (w R) z).le_opNorm (0, 1)
  have hc := StripGluing.norm_quasilinearJetCoefficient_sub_le
    (A (w R z)) (A 0) (fderiv ℝ A (w R z)) 0 0 0
      (fderiv ℝ (w R) z (0, 1)) 0
  have hc' :
      ‖StripGluing.quasilinearJetCoefficient (A (w R z)) (fderiv ℝ A (w R z)) 0
          (fderiv ℝ (w R) z (0, 1)) -
        StripGluing.quasilinearJetCoefficient (A 0) 0 0 0‖ ≤
      ‖A (w R z) - A 0‖ + ‖fderiv ℝ A (w R z)‖ *
        ‖fderiv ℝ (w R) z (0, 1)‖ := by
    have hz : ‖(0 : V →L[ℝ] V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
    have hz' : ‖(0 : V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
    simpa only [sub_zero, hz, hz', zero_mul, add_zero] using hc
  calc
    _ ≤ L * ‖w R z‖ + L * ‖fderiv ℝ (w R) z‖ := by
      exact hc'.trans (add_le_add h.2.1 (mul_le_mul hdA ht (norm_nonneg _) hL.le))
    _ ≤ (L * B) * Real.exp (-(δ * R)) := by nlinarith

open Slice.Block

/-- The actual geometric block pregluing has an exponentially converging full neck
jet coefficient in its common chart. This is a coefficient estimate for the native
product structure, with no hypothesis asserting operator comparison or invertibility. -/
theorem exists_commonChart_neckLinearization {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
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
      let A := (potentialProductStructure (Fin 3)).chartPushforward
        ψ.toOpenPartialHomeomorph
      let w := fun R ↦ preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
      ∃ δ > 0, ∃ K > 0, ∀ᶠ R : ℝ in atTop,
        ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          ‖StripGluing.quasilinearJetCoefficient (A (w R z)) (fderiv ℝ A (w R z)) 0
              (fderiv ℝ (w R) z (0, 1)) -
            StripGluing.quasilinearJetCoefficient (A 0) 0 0 0‖ ≤
              K * Real.exp (-(δ * R)) := by
  obtain ⟨ψ, P₁, hp, hzero, hlo, hhi, hdisj, δ, hδ, C, hC, hu, hv, _⟩ :=
    exists_commonChart_pregluing ht0 ht p u v
  have hstrip : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp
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
  obtain ⟨B, hB, hw⟩ := preglue_C1_of_within_tails hC hδ hdu hdv
  have htarget : (0 : BoundaryCoordinates _) ∈ ψ.target := hzero ▸ ψ.map_source hp
  have hA : ContDiffAt ℝ 1
      ((potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph) 0 :=
    (((potentialProductStructure (Fin 3)).contDiffOn_chartPushforward
      ψ.contMDiffOn ψ.symm.contMDiffOn).of_le (by simp)).contDiffAt
        (ψ.open_target.mem_nhds htarget)
  obtain ⟨K, hK, hlin⟩ := neckCoefficient_of_C1_size _ hA _ hB hδ hw
  exact ⟨ψ, P₁, hp, hzero, hlo, hhi, hdisj, δ, hδ, K, hK, hlin⟩

end JainFirst.Native.BlockG2
