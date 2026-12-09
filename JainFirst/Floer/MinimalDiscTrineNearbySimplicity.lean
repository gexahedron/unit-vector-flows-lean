module

public import JainFirst.Floer.MinimalDiscTrineCompactChart
public import JainFirst.Floer.MinimalDiscSimplicityLocal
import JainFirst.StripBubble4Regularity
import Mathlib.Analysis.Calculus.MeanValue
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# Every nearby minimal trine disc is simple, with closed-source injectivity

A fixed linear coordinate readout sends the literal cyclic reference map to
the identity on the closed disc. First-jet convergence makes the difference
from the identity have Lipschitz constant less than one on the convex closed
source. This proves injectivity even at boundary points, and hence actual
simplicity for all sufficiently late tame structures approaching J₀.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates

private theorem uniqueDiff_closedDisc : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

private def modelReadout (i : Fin 3) : V →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ trineDiscScale⁻¹).comp
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
      (triangleFactorRotation i).symm.toContinuousLinearMap)).restrictScalars ℝ

private theorem modelReadout_triangleDiscCoordinates (i : Fin 3) (z : ℂ) :
    modelReadout i (triangleDiscCoordinates i z) = z := by
  change trineDiscScale⁻¹ * ((triangleFactorRotation i).symm
    (triangleFactorRotation i (0, trineDiscScale * z, -(trineDiscScale * z)))).2.1 = z
  rw [ContinuousLinearEquiv.symm_apply_apply, ← mul_assoc, inv_mul_cancel₀ trineDiscScale_ne_zero, one_mul]

private theorem modelReadout_derivative (i : Fin 3) {z : ℂ} (hz : z ∈ closedDisc) :
    (modelReadout i).comp (fderivWithin ℝ (triangleDiscCoordinates i) closedDisc z) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hd := ((differentiable_triangleDiscCoordinates i).restrictScalars ℝ z).differentiableWithinAt
    (s := closedDisc)
  have he : (modelReadout i) ∘ triangleDiscCoordinates i = id :=
    funext (modelReadout_triangleDiscCoordinates i)
  have hc := (modelReadout i).hasFDerivAt.comp_hasFDerivWithinAt z hd.hasFDerivWithinAt
  rw [he] at hc
  exact (hc.fderivWithin (uniqueDiff_closedDisc z hz)).symm.trans
    ((hasFDerivWithinAt_id z closedDisc).fderivWithin (uniqueDiff_closedDisc z hz))

private theorem injOn_readout_of_closeDeriv (i : Fin 3) {f : ℂ → V}
    (hf : DifferentiableOn ℝ f closedDisc)
    (hB : ∀ z ∈ closedDisc,
      ‖(modelReadout i).comp (fderivWithin ℝ f closedDisc z) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    InjOn f closedDisc := by
  let g : ℂ → ℂ := fun z ↦ modelReadout i (f z) - z
  have hd (z : ℂ) (hz : z ∈ closedDisc) : HasFDerivWithinAt g
      ((modelReadout i).comp (fderivWithin ℝ f closedDisc z) - ContinuousLinearMap.id ℝ ℂ) closedDisc z :=
    ((modelReadout i).hasFDerivAt.comp_hasFDerivWithinAt z (hf z hz).hasFDerivWithinAt).sub
      (hasFDerivWithinAt_id z closedDisc)
  intro x hx y hy he
  have hb := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hB hx hy
  have he' : g y - g x = x - y := by dsimp [g]; rw [he]; abel
  rw [he', norm_sub_rev] at hb
  have hn : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

private theorem eventually_injOn_of_trineModel_firstJets (i : Fin 3) {f : ℕ → ℂ → V}
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℝ (f n) closedDisc)
    (hD : TendstoUniformlyOn (fun n ↦ fderivWithin ℝ (f n) closedDisc)
      (fderivWithin ℝ (triangleDiscCoordinates i) closedDisc) atTop closedDisc) :
    ∀ᶠ n in atTop, InjOn (f n) closedDisc := by
  let R := modelReadout i
  let ε := (1 / 2 : ℝ) / (‖R‖ + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεeq : ε * (‖R‖ + 1) = 1 / 2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hD ε hε] with n hn hdist
  apply injOn_readout_of_closeDeriv i hn
  intro z hz
  let D := fderivWithin ℝ (f n) closedDisc z
  let D₀ := fderivWithin ℝ (triangleDiscCoordinates i) closedDisc z
  have hdiff : ‖D - D₀‖ ≤ ε := by
    simpa only [dist_comm, dist_eq_norm] using (hdist z hz).le
  change ‖R.comp D - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2
  rw [← modelReadout_derivative i hz, show modelReadout i = R from rfl, ← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (calc
    ‖R‖ * ‖D - D₀‖ ≤ ‖R‖ * ε := mul_le_mul_of_nonneg_left hdiff (norm_nonneg R)
    _ ≤ (‖R‖ + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
    _ = 1 / 2 := (mul_comm _ _).trans hεeq)

/-- Along any smoothly convergent tame sequence through the product structure,
every sufficiently late actual Maslov-two trine disc is injective on its whole
closed source, and is simple. No simplicity or regularity premise is assumed. -/
theorem eventually_trine_maslovTwo_injOn_simple
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure) :
    ∀ᶠ n in atTop, ∀ u : HolomorphicDisc triangleModel triangle (J n),
      trineRelativeMaslov u.val.relClass = 2 → InjOn u.val closedDisc ∧ u.val.Simple := by
  classical
  suffices hinj : ∀ᶠ n in atTop, ∀ u : HolomorphicDisc triangleModel triangle (J n),
      trineRelativeMaslov u.val.relClass = 2 → InjOn u.val closedDisc by
    filter_upwards [hinj] with n hn u hμ
    have hi := hn u hμ
    let a : closedDisc := ⟨0, by simp⟩
    let b : closedDisc := ⟨1, by simp⟩
    have hnc : u.val.Nonconstant := ⟨a, b, fun h ↦ zero_ne_one (hi a.property b.property h)⟩
    exact ⟨hi, u.property.simple_of_injOn hnc hi⟩
  by_contra H
  have hbad : ∃ᶠ n in atTop, ∃ u : HolomorphicDisc triangleModel triangle (J n),
      trineRelativeMaslov u.val.relClass = 2 ∧ ¬ InjOn u.val closedDisc := by
    apply (not_eventually.1 H).mono
    intro n hn
    push Not at hn
    exact hn
  obtain ⟨s, hs, hu⟩ := extraction_of_frequently_atTop hbad
  choose u hμ hbad' using hu
  have hconv' : StructuresConverge (J ∘ s) triangleProductStructure := by
    intro p S hS hT k
    exact (hconv p S hS hT k).seq_tendstoUniformlyOn s hs.tendsto_atTop
  obtain ⟨σ, i, g, ρ, -, hU, hj⟩ := trine_maslovTwo_rotatedAffine_limit (J ∘ s)
    (fun n ↦ hJ (s n)) hconv' u hμ
  let ψ := trineRotatedAffineChart i g
  let F (n : ℕ) := (u (σ n)).val ∘ (ρ n).toFun
  have hF : ∀ᶠ n in atTop, DifferentiableOn ℝ (ψ ∘ F n) closedDisc := by
    filter_upwards [hU] with n hn
    have hsm : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (F n) closedDisc :=
      ((u (σ n)).val.reparametrize (ρ n)).smooth
    exact (contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp hsm hn.1)).differentiableOn (by simp)
  have hD := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
    (JainFirst.HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
      uniqueDiff_closedDisc (hj 1).tendstoLocallyUniformlyOn)
  obtain ⟨n, hn⟩ := (eventually_injOn_of_trineModel_firstJets i hF hD).exists
  apply hbad' (σ n)
  intro a ha b hb heq
  have h1 := (ρ n).inverse.2 ha
  have h2 := (ρ n).inverse.2 hb
  have he := hn ((ρ n).mapsTo_closed_inv ha) ((ρ n).mapsTo_closed_inv hb) (by
    change ψ ((u (σ n)).val ((ρ n).toFun ((ρ n).invFun a))) =
      ψ ((u (σ n)).val ((ρ n).toFun ((ρ n).invFun b)))
    rw [h1, h2, heq])
  exact h1.symm.trans ((congrArg (ρ n).toFun he).trans h2)

end JainFirst.PaperFaithful.Pearl2
