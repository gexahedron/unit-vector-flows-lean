module

public import JainFirst.Floer.BoundaryScaleDiscCap
public import JainFirst.StripBubble3Boundary
import all JainFirst.Floer.BoundaryScaleDiscCap
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.DiscAreaClassSource

/-!
# Physical readback of finite half-plane caps

The localization radii are read in the literal normalized affine source of
a Hamiltonian strip bubble. The Cayley map takes the whole closed upper
half-plane into the closed disc, and the two cutoff inequalities are
exactly the physical normalized radial inequalities.
-/

public noncomputable section

open CategoryTheory Complex Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private theorem halfPlane_add_I_ne_zero {z : ℂ} (hz : z ∈ boundaryHalfPlane) : z + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  change 0 ≤ z.im at hz
  linarith only [him, hz]

/-- The actual closed-source Cayley parametrization of the normalized
half-plane used in boundary rescaling. -/
def boundaryScaleCayley (z : ℂ) (hz : z ∈ boundaryHalfPlane) : closedDisc := by
  refine ⟨(z - Complex.I) / (z + Complex.I), mem_closedBall_zero_iff.2 ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.2 (halfPlane_add_I_ne_zero hz))]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  have he : Complex.normSq (z + Complex.I) - Complex.normSq (z - Complex.I) = 4 * z.im := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, add_zero, sub_zero]
    ring
  change 0 ≤ z.im at hz
  linarith only [he, hz]

@[simp] theorem boundaryScaleCayley_coe (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
    (boundaryScaleCayley z hz).val = (z - Complex.I) / (z + Complex.I) := by
  simp [boundaryScaleCayley]

/-- No asymptotic comparison is used: the Cayley radius exactly equals
normalized Euclidean source radius after multiplication by `‖1-w‖`. -/
theorem boundaryScaleCayley_radius (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
    ‖1 + (boundaryScaleCayley z hz).val‖ = ‖z‖ * ‖1 - (boundaryScaleCayley z hz).val‖ := by
  have h := halfPlane_add_I_ne_zero hz
  rw [boundaryScaleCayley_coe,
    show 1 + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) by field_simp; ring,
    show 1 - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) by field_simp; ring,
    norm_div, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one]
  ring

/-- A boundary-scale terminal cap agrees with the literal limiting half-plane
disc on the entire inner normalized footprint. -/
theorem Disc.boundaryScaleCap_read_inside
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {L : Set M} (u : Disc IM L) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {z : ℂ} (hz : z ∈ boundaryHalfPlane) (hzr : ‖z‖ ≤ r) :
    u.closedMap (boundaryScaleDeformation hr hrR (1, boundaryScaleCayley z hz)) =
      u ((z - Complex.I) / (z + Complex.I)) := by
  rw [boundaryScaleDeformation_inside hr hrR 1 (by
    rw [boundaryScaleCayley_radius z hz]
    exact mul_le_mul_of_nonneg_right hzr (norm_nonneg _))]
  rfl

/-- At every normalized point outside the prescribed finite radius the
terminal cap is exactly its node value. -/
theorem Disc.boundaryScaleCap_read_outside
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {L : Set M} (u : Disc IM L) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {z : ℂ} (hz : z ∈ boundaryHalfPlane) (hzR : R ≤ ‖z‖) :
    u.closedMap (boundaryScaleDeformation hr hrR (1, boundaryScaleCayley z hz)) = u 1 := by
  change u (boundaryScaleDeformation hr hrR (1, boundaryScaleCayley z hz)).val = u 1
  rw [boundaryScaleDeformation_outside hr hrR (by
    rw [boundaryScaleCayley_radius z hz]
    exact mul_le_mul_of_nonneg_right hzR (norm_nonneg _))]

end JainFirst.Floer
