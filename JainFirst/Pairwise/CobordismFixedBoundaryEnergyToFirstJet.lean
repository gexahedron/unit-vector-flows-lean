module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndEnergy
public import JainFirst.Floer.V4.PairExistence.ChordWindowGradient
import all JainFirst.Floer.V4.PairExistence.ChordTailReflection
import all JainFirst.StripEndsc

/-!
# Quantitative first-jet decay from true fixed-boundary energy

A uniform second jet and exponentially small genuine area on a native
end give value and first-jet decay. The negative end uses the half-turn
on the source, preserving energy and all closed-strip derivative norms.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal Pointwise

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "R" => JainFirst.reverseStrip
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The physical half-turn keeps the norm of every true within derivative. -/
private theorem cobordismFixedBoundary_norm_iterated_rev (f : Point → V) (k : ℕ)
    {Q : Set Point} (hQ' : UniqueDiffOn ℝ (R ⁻¹' Q)) {z : Point} (hz : R z ∈ Q) :
    ‖iteratedFDerivWithin ℝ k (f ∘ R) (R ⁻¹' Q) z‖ = ‖iteratedFDerivWithin ℝ k f Q (R z)‖ := by
  let A := LinearIsometryEquiv.neg ℝ (E := Point)
  let b : Point := (0, 1)
  let U := (fun x : Point ↦ b + x) ⁻¹' Q
  have hR (w : Point) : R w = b + A w := by simp [JainFirst.reverseStrip, b, A, sub_eq_add_neg]
  have he : f ∘ R = (fun w : Point ↦ f (b + w)) ∘ A := funext (fun w ↦ congrArg f (hR w))
  have hs : A ⁻¹' U = R ⁻¹' Q := by
    ext w
    change b + A w ∈ Q ↔ R w ∈ Q
    rw [hR w]
  have hU : UniqueDiffOn ℝ U := A.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mp (by
    change UniqueDiffOn ℝ (A ⁻¹' U)
    rwa [hs])
  have hAz : A z ∈ U := by change b + A z ∈ Q; rwa [← hR]
  have ht : b +ᵥ U = Q := by
    change (fun w : Point ↦ b + w) '' ((fun w : Point ↦ b + w) ⁻¹' Q) = Q
    exact image_preimage_eq _ (add_left_surjective b)
  rw [← hs, he, A.norm_iteratedFDerivWithin_comp_right _ hU hAz k,
    iteratedFDerivWithin_comp_add_left k b (A z), ht, ← hR]

omit [FiniteDimensional ℝ V] in
private theorem fixedBoundary_norm_second (f : Point → V) {Q : Set Point} (hQ : UniqueDiffOn ℝ Q)
    {z : Point} (hz : z ∈ Q) :
    ‖fderivWithin ℝ (fderivWithin ℝ f Q) Q z‖ = ‖iteratedFDerivWithin ℝ 2 f Q z‖ := by
  rw [← norm_iteratedFDerivWithin_one _ (hQ z hz), norm_iteratedFDerivWithin_fderivWithin hQ hz]

/-- Uniform first and second coordinate jets plus the exponentially
small actual energy give uniform pointwise C¹ decay across the closed width.
The rate is one quarter of the area exponent on either end. -/
theorem exists_cobordismFixedBoundary_C1_of_endEnergy_and_uniformSecond
    {f : Point → V} {e : Point → ℝ} {P₀ P₁ : Submodule ℝ V} (hdisj : Disjoint P₀ P₁)
    (out : Bool) {a α B₁ B₂ C β : ℝ} (_hα : 0 < α) (hC : 0 < C) (hβ : 0 ≤ β)
    (hf : ContDiffOn ℝ 2 f (cobordismFixedBoundary_endRay out a ×ˢ Width))
    (h₀ : ∀ s ∈ cobordismFixedBoundary_endRay out a, f (s, 0) ∈ P₀)
    (h₁ : ∀ s ∈ cobordismFixedBoundary_endRay out a, f (s, 1) ∈ P₁)
    (he : IntegrableOn e (cobordismFixedBoundary_endRay out a ×ˢ Width))
    (h₁jet : ∀ z ∈ cobordismFixedBoundary_endRay out a ×ˢ Width,
      ‖iteratedFDerivWithin ℝ 1 f (cobordismFixedBoundary_endRay out a ×ˢ Width) z‖ ≤ B₁)
    (h₂jet : ∀ z ∈ cobordismFixedBoundary_endRay out a ×ˢ Width,
      ‖iteratedFDerivWithin ℝ 2 f (cobordismFixedBoundary_endRay out a ×ˢ Width) z‖ ≤ B₂)
    (hcoe : ∀ z ∈ cobordismFixedBoundary_endRay out a ×ˢ Width,
      C * ‖fderivWithin ℝ f (cobordismFixedBoundary_endRay out a ×ˢ Width) z‖ ^ 2 ≤ e z)
    (hE : ∀ s ∈ cobordismFixedBoundary_endRay out a,
      (∫ z in cobordismFixedBoundary_endRay out s ×ˢ Width, e z) ≤ β * Real.exp (-(α * |s - a|))) :
    ∃ B > 0, ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖f (s, t)‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ B * Real.exp (-(α / 4) * |s|) := by
  have hsmoothQ : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hM : 0 ≤ B₂ := (norm_nonneg _).trans (h₂jet (a, 0) (by cases out <;> simp [cobordismFixedBoundary_endRay]))
  let M : ℝ≥0 := ⟨B₂, hM⟩
  have hscale (s b : ℝ) (hs : b ≤ s) :
      Real.exp (-(α * |s - b|)) = Real.exp (α * b) * Real.exp (-α * s) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs), ← Real.exp_add]
    congr 1
    ring
  cases out
  · let Q := Ici a ×ˢ Width
    have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ici _).prod uniqueDiffOn_Icc_zero_one
    have hd₁ (z : Point) (hz : z ∈ Q) : ‖fderivWithin ℝ f Q z‖ ≤ B₁ := by
      rw [← norm_iteratedFDerivWithin_one f (hQ z hz)]
      exact h₁jet z hz
    have hd₂ (z : Point) (hz : z ∈ Q) : ‖fderivWithin ℝ (fderivWithin ℝ f Q) Q z‖₊ ≤ M := by
      change ‖fderivWithin ℝ (fderivWithin ℝ f Q) Q z‖ ≤ B₂
      rw [fixedBoundary_norm_second f hQ hz]
      exact h₂jet z hz
    have hE' (s : ℝ) (hs : a ≤ s) : (∫ z in Ici s ×ˢ Width, e z) ≤
        (β * Real.exp (α * a)) * Real.exp (-α * s) := by
      have H := hE s hs
      rwa [hscale s a hs, ← mul_assoc] at H
    obtain ⟨B, hB, h⟩ := exists_stripEnd_C1_of_area_exp_and_uniform_second hdisj hf h₀ h₁ hd₁ hd₂ hC
      (mul_nonneg hβ (Real.exp_nonneg _)) he hcoe hE'
    refine ⟨B, hB, ?_⟩
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonneg hnon] using hs t ht
  · let Q := Iic a ×ˢ Width
    let Q' := Ici (-a) ×ˢ Width
    let g := f ∘ R
    let e' := e ∘ R
    have hQ' : UniqueDiffOn ℝ Q' := (uniqueDiffOn_Ici _).prod uniqueDiffOn_Icc_zero_one
    have hPre : R ⁻¹' Q = Q' := reverseStrip_preimage_negativeTail a
    have hmap : MapsTo R Q' Q := fun z hz ↦ show z ∈ R ⁻¹' Q by rw [hPre]; exact hz
    have hsm : ContDiff ℝ 2 R := contDiff_const.sub contDiff_id
    have hg : ContDiffOn ℝ 2 g Q' := hf.comp hsm.contDiffOn hmap
    have hNorm (n : ℕ) (z : Point) (hz : z ∈ Q') :
        ‖iteratedFDerivWithin ℝ n g Q' z‖ = ‖iteratedFDerivWithin ℝ n f Q (R z)‖ := by
      have hu : UniqueDiffOn ℝ (R ⁻¹' Q) := by rw [hPre]; exact hQ'
      rw [← hPre]
      exact cobordismFixedBoundary_norm_iterated_rev f n hu (hmap hz)
    have hd₁ (z : Point) (hz : z ∈ Q') : ‖fderivWithin ℝ g Q' z‖ ≤ B₁ := by
      rw [← norm_iteratedFDerivWithin_one g (hQ' z hz), hNorm 1 z hz]
      exact h₁jet _ (hmap hz)
    have hd₂ (z : Point) (hz : z ∈ Q') : ‖fderivWithin ℝ (fderivWithin ℝ g Q') Q' z‖₊ ≤ M := by
      change ‖fderivWithin ℝ (fderivWithin ℝ g Q') Q' z‖ ≤ B₂
      rw [fixedBoundary_norm_second g hQ' hz, hNorm 2 z hz]
      exact h₂jet _ (hmap hz)
    have hg₀ (s : ℝ) (hs : -a ≤ s) : g (s, 0) ∈ P₁ := by
      simpa [g, reverseStrip_apply] using h₁ (-s) (show -s ≤ a by linarith)
    have hg₁ (s : ℝ) (hs : -a ≤ s) : g (s, 1) ∈ P₀ := by
      simpa [g, reverseStrip_apply] using h₀ (-s) (show -s ≤ a by linarith)
    have he' : IntegrableOn e' Q' :=
      ((measurePreserving_reverseStrip_negativeTail a).integrable_comp_emb measurableEmbedding_reverseStrip).2 he
    have hQg : UniqueDiffOn ℝ Q := (uniqueDiffOn_Iic _).prod uniqueDiffOn_Icc_zero_one
    have hcoe' (z : Point) (hz : z ∈ Q') : C * ‖fderivWithin ℝ g Q' z‖ ^ 2 ≤ e' z := by
      rw [← norm_iteratedFDerivWithin_one g (hQ' z hz), hNorm 1 z hz,
        norm_iteratedFDerivWithin_one f (hQg (R z) (hmap hz))]
      exact hcoe (R z) (hmap hz)
    have hE' (s : ℝ) (hs : -a ≤ s) : (∫ z in Ici s ×ˢ Width, e' z) ≤
        (β * Real.exp (α * -a)) * Real.exp (-α * s) := by
      have h := hE (-s) (show -s ≤ a by linarith)
      have hn : |(-s) - a| = |s - (-a)| := by
        rw [show (-s) - a = -(s - (-a)) by ring, abs_neg]
      have hint : (∫ z in Ici s ×ˢ Width, e' z) = ∫ z in Iic (-s) ×ˢ Width, e z := by
        simpa only [e', comp_apply, neg_neg] using
          (measurePreserving_reverseStrip_negativeTail (-s)).integral_comp measurableEmbedding_reverseStrip e
      rw [hint, mul_assoc, ← hscale s (-a) hs, ← hn]
      exact h
    obtain ⟨B, hB, h⟩ := exists_stripEnd_C1_of_area_exp_and_uniform_second hdisj.symm hg hg₀ hg₁ hd₁ hd₂ hC
      (mul_nonneg hβ (Real.exp_nonneg _)) he' hcoe' hE'
    have hPreS : R ⁻¹' S = S := Set.ext fun _ ↦ reverseStrip_mem
    refine ⟨B, hB, ?_⟩
    filter_upwards [tendsto_neg_atBot_atTop.eventually h, eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    have ht' : 1 - t ∈ Width := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hz : R (-s, 1 - t) = (s, t) := by ext <;> simp [reverseStrip_apply]
    have hS : R (-s, 1 - t) ∈ S := by rw [hz]; exact ⟨mem_univ _, ht⟩
    have hNormS := cobordismFixedBoundary_norm_iterated_rev f 1 (by rw [hPreS]; exact hsmoothQ) hS
    rw [hPreS, norm_iteratedFDerivWithin_one g (hsmoothQ _ ⟨mem_univ _, ht'⟩),
      norm_iteratedFDerivWithin_one f (hsmoothQ _ hS), hz] at hNormS
    have h := hs (1 - t) ht'
    change ‖f (R (-s, 1 - t))‖ + ‖fderivWithin ℝ g S (-s, 1 - t)‖ ≤ _ at h
    simpa only [hz, hNormS, abs_of_nonpos hnon] using h

end JainFirst.Pairwise
