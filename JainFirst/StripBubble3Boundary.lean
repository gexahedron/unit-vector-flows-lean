module

public import JainFirst.StripBubble2Higher
public import JainFirst.StableExtraction3Cayley
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Analysis.CStarAlgebra.Classes
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.Floer.Strip

/-!
# Native boundary transport in the zero-Hamiltonian model

Holomorphic source changes transport the actual native equation, smoothness,
full embedded derivatives and area density up to either closed strip edge.
The upper edge uses a holomorphic half-turn, so its equation has the same sign.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

/-- A holomorphic source coordinate pointing into either strip boundary. -/
@[expose]
def boundaryAffine (upper : Bool) (s ε : ℝ) (z : ℂ) : ℂ :=
  if upper then (s : ℂ) + I - (ε : ℂ) * z else (s : ℂ) + (ε : ℂ) * z

/-- The source coordinate is holomorphic, with derivative of modulus `|ε|`. -/
theorem hasDerivAt_boundaryAffine (upper : Bool) (s ε : ℝ) (z : ℂ) :
    HasDerivAt (boundaryAffine upper s ε)
      (if upper then -(ε : ℂ) else (ε : ℂ)) z := by
  cases upper
  · change HasDerivAt (fun w : ℂ ↦ (s : ℂ) + (ε : ℂ) * w) (ε : ℂ) z
    exact (hasDerivAt_const_mul (x := z) (ε : ℂ)).const_add (s : ℂ)
  · change HasDerivAt (fun w : ℂ ↦ (s : ℂ) + I - (ε : ℂ) * w) (-(ε : ℂ)) z
    exact (hasDerivAt_const_mul (x := z) (ε : ℂ)).const_sub ((s : ℂ) + I)

/-- A small positive boundary dilation stays in the actual closed strip. -/
theorem boundaryAffine_mem_strip (upper : Bool) (s : ℝ) {ε R : ℝ}
    (hε : 0 ≤ ε) (hR : ε * R ≤ 1) {z : ℂ}
    (hz : z ∈ boundaryHalfPlane ∩ closedBall 0 R) :
    boundaryAffine upper s ε z ∈ complexStrip := by
  have hzi : 0 ≤ z.im := hz.1
  have hziR : z.im ≤ R := (le_abs_self z.im).trans
    ((abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz.2))
  have hprod := mul_le_mul_of_nonneg_left hziR hε
  have hnon := mul_nonneg hε hzi
  cases upper
  · change (boundaryAffine false s ε z).im ∈ Icc (0 : ℝ) 1
    simpa [boundaryAffine] using And.intro hnon (hprod.trans hR)
  · change (boundaryAffine true s ε z).im ∈ Icc (0 : ℝ) 1
    simp only [boundaryAffine, ↓reduceIte, sub_im, add_im, ofReal_im, I_im, mul_im,
      ofReal_re, zero_mul, add_zero, zero_add]
    constructor <;> linarith

end JainFirst.StripCompactness

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- A holomorphic change of source transports the native closed-strip equation.
The structure is evaluated at the actual image time, including both edges. -/
theorem Strip.complexMap_comp_equationWithin (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {g : ℂ → ℂ} {S : Set ℂ} {z : ℂ} (hz : z ∈ S)
    (hS : UniqueDiffWithinAt ℝ S z)
    (hm : MapsTo g S StripCompactness.complexStrip) (hg : DifferentiableAt ℂ g z) :
    mfderivWithin 𝓘(ℝ, ℂ) I (u.complexMap ∘ g) S z Complex.I =
      D.complexStructure.freezeSmooth (g z).im ((u.complexMap ∘ g) z)
        (mfderivWithin 𝓘(ℝ, ℂ) I (u.complexMap ∘ g) S z (1 : ℂ)) := by
  apply StableExtraction.cauchyRiemann_comp_complex hS hm hg
    (u.complexMap_smooth.mdifferentiableOn (by simp) _ (hm hz))
  have h := u.complexMap_equationWithin hH (g z) (hm hz)
  change _ = (D.complexStructure.freezeSmooth (g z).im).toEndomorphism _ _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact h

/-- The full embedded derivative has the exact conformal scale, even on a
closed source boundary and at the upper strip edge. -/
theorem Strip.norm_boundaryAffine_derivative (u : Strip D input output)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) 1 e)
    (upper : Bool) (s ε : ℝ) {S : Set ℂ} {z : ℂ}
    (hz : z ∈ S) (hS : UniqueDiffWithinAt ℝ S z)
    (hm : MapsTo (StripCompactness.boundaryAffine upper s ε) S
      StripCompactness.complexStrip) :
    ‖fderivWithin ℝ (e ∘ u.complexMap ∘ StripCompactness.boundaryAffine upper s ε) S z‖ =
      |ε| * ‖fderivWithin ℝ (e ∘ u.complexMap) StripCompactness.complexStrip
        (StripCompactness.boundaryAffine upper s ε z)‖ := by
  have h := StableExtraction.norm_fderivWithin_comp_complex hS hm
    (StripCompactness.hasDerivAt_boundaryAffine upper s ε z).differentiableAt
    ((contMDiffOn_iff_contDiffOn.1
      (he.comp_contMDiffOn (u.complexMap_smooth.of_le (by simp)))).differentiableOn_one
        _ (hm hz))
  rw [(StripCompactness.hasDerivAt_boundaryAffine upper s ε z).deriv] at h
  cases upper <;> simpa [mul_comm, Function.comp_assoc] using h

/-- Symplectic area density transports quadratically through either native
boundary coordinate. The equality includes the real source boundary. -/
theorem Strip.boundaryAffine_areaDensity (u : Strip D input output)
    (upper : Bool) (s ε : ℝ) {S : Set ℂ} {z : ℂ}
    (hz : z ∈ S) (hS : UniqueDiffWithinAt ℝ S z)
    (hm : MapsTo (StripCompactness.boundaryAffine upper s ε) S
      StripCompactness.complexStrip) :
    boundaryAreaDensity form (u.complexMap ∘ StripCompactness.boundaryAffine upper s ε) S z =
      ε ^ 2 * boundaryAreaDensity form u.complexMap StripCompactness.complexStrip
        (StripCompactness.boundaryAffine upper s ε z) := by
  have h := StableExtraction.boundaryAreaDensity_comp_complex form hS hm
    (StripCompactness.hasDerivAt_boundaryAffine upper s ε z).differentiableAt
    (u.complexMap_smooth.mdifferentiableOn (by simp) _ (hm hz))
  rw [(StripCompactness.hasDerivAt_boundaryAffine upper s ε z).deriv] at h
  cases upper <;> simpa [sq_abs, smul_eq_mul] using h

/-- The real trace of a native boundary rescaling lies on its actual brane. -/
theorem Strip.boundaryAffine_boundary (u : Strip D input output)
    (upper : Bool) (s ε : ℝ) {z : ℂ} (hz : z.im = 0) :
    u.complexMap (StripCompactness.boundaryAffine upper s ε z) ∈
      if upper then L₁ else L₀ := by
  have heq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [heq]
  cases upper
  · simpa [StripCompactness.boundaryAffine, ← ofReal_mul, ← ofReal_add] using
      u.complexMap_lower (s + ε * z.re)
  · have hs : StripCompactness.boundaryAffine true s ε (z.re : ℂ) =
        ((s - ε * z.re : ℝ) : ℂ) + Complex.I := by
      simp only [StripCompactness.boundaryAffine, ↓reduceIte, ofReal_sub, ofReal_mul]
      ring
    rw [hs]
    exact u.complexMap_upper (s - ε * z.re)

end JainFirst.Floer
