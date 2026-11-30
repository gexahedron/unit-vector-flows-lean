module

public import JainFirst.Floer.SphereProduct
public import JainFirst.Floer.Disc
public import JainFirst.CliffordSmithBridge
public import JainFirst.Floer.V3.Weights
public import JainFirst.RiemannSphereRoundTangent
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all JainFirst.SphereProductMaslovSections
import all JainFirst.CliffordSmithBridge
import all JainFirst.Floer.V3.Weights

/-!
# The fixed product structure for disc potentials

The almost complex structure is transported from the product of complex spheres by
the established oriented round-sphere coordinates. No perturbation of disc data occurs.
-/

public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

private theorem pi_self_model (𝕜 F ι : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] :
    ModelWithCorners.pi (fun _ : ι ↦ 𝓘(𝕜, F)) = 𝓘(𝕜, ι → F) := by
  ext1 <;> simp [ModelWithCorners.pi]

/-- Product complex charts read in the untagged complex vector-space model. -/
@[reducible] instance potentialComplexProductChartedSpace (ι : Type) [Fintype ι] :
    ChartedSpace (ι → ℂ) (ι → OnePoint ℂ) :=
  piChartedSpace (fun _ : ι ↦ ℂ) (fun _ : ι ↦ OnePoint ℂ)

/-- The coordinatewise oriented complex-sphere coordinates on the round product. -/
def potentialSphereCoordinates (ι : Type) [Fintype ι] :
    (ι → UnitSphere) ≃ₘ⟮sphereProductModel ι, 𝓘(ℝ, ι → ℂ)⟯ (ι → OnePoint ℂ) where
  toFun p i := sphereDiffeomorph.symm (p i)
  invFun p i := sphereDiffeomorph (p i)
  left_inv p := funext fun i ↦ sphereDiffeomorph.apply_symm_apply (p i)
  right_inv p := funext fun i ↦ sphereDiffeomorph.symm_apply_apply (p i)
  contMDiff_toFun := by
    rw [← pi_self_model ℝ ℂ ι]
    exact contMDiff_pi_iff.2 fun i ↦ sphereDiffeomorph.symm.contMDiff.comp contMDiff_apply
  contMDiff_invFun := by
    rw [← pi_self_model ℝ ℂ ι]
    exact contMDiff_pi_iff.2 fun i ↦ sphereDiffeomorph.contMDiff.comp contMDiff_apply

/-- These coordinates are exactly the sphere homeomorphism used in V3's torus card. -/
@[simp] theorem potentialSphereCoordinates_apply {ι : Type} [Fintype ι]
    (p : ι → UnitSphere) (i : ι) :
    potentialSphereCoordinates ι p i = OnePoint.homeomorphSphere.symm (p i) :=
  roundRiemannSphere_symm_apply (p i)

/-- The inverse coordinates agree with the normalized round hemisphere maps. -/
@[simp] theorem potentialSphereCoordinates_symm_apply {ι : Type} [Fintype ι]
    (p : ι → OnePoint ℂ) (i : ι) :
    (potentialSphereCoordinates ι).symm p i = OnePoint.homeomorphSphere (p i) :=
  roundRiemannSphere_apply (p i)

/-- The product complex atlas on the finite family of Riemann spheres is smooth. -/
instance potentialComplexProductManifold (ι : Type) [Fintype ι] :
    IsManifold 𝓘(ℂ, ι → ℂ) ∞ (ι → OnePoint ℂ) := by
  rw [← pi_self_model ℂ ℂ ι]
  exact TauCeti.instIsManifoldPi (I := fun _ : ι ↦ 𝓘(ℂ, ℂ))
    (M := fun _ : ι ↦ OnePoint ℂ)

/-- The single product complex structure `J₀` on the actual round sphere product. -/
def potentialProductStructure (ι : Type) [Fintype ι] :
    SmoothAlmostComplexStructure (sphereProductModel ι) (ι → UnitSphere) :=
  SmoothAlmostComplexStructure.pullback (potentialSphereCoordinates ι)
    (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ))

/-- The two-vector disc equation implies the full pseudoholomorphic derivative equation. -/
theorem potentialDisc_isPseudoholomorphicAt
    {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}
    {J : SmoothAlmostComplexStructure I M} (u : HolomorphicDisc I L J)
    {z : ℂ} (hz : z ∈ openDisc) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J u.val z := by
  refine isPseudoholomorphicAt_iff_mfderiv.mpr
    ⟨(u.val.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).mdifferentiableAt (by simp), ?_⟩
  intro w
  have hI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) z w =
      Complex.I * (show ℂ from w) := by
    simpa only [smul_eq_mul] using
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) z w)
  refine (congrArg (mfderiv 𝓘(ℝ, ℂ) I u.val z) hI).trans ?_
  rw [mul_comm Complex.I (show ℂ from w)]
  exact (mfderiv 𝓘(ℝ, ℂ) I u.val z).toLinearMap.apply_mul_I_eq_of_apply_I_eq
    (A := (J.toEndomorphism (u.val z)).toLinearMap) (u.property z hz)
    (J.apply_apply (u.val z)) w

/-- A `J₀` disc becomes a holomorphic map in the actual product sphere coordinates. -/
theorem potentialDisc_coordinates_holomorphic {ι : Type} [Fintype ι]
    {L : Set (ι → UnitSphere)}
    (u : HolomorphicDisc (sphereProductModel ι) L (potentialProductStructure ι)) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ι → ℂ)
      (potentialSphereCoordinates ι ∘ u.val) openDisc := by
  intro z hz
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply isPseudoholomorphicAt_ofComplexManifold_iff.mp
  have hc : IsPseudoholomorphicAt (potentialProductStructure ι)
      (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ))
      (potentialSphereCoordinates ι) (u.val z) :=
    isPseudoholomorphicAt_iff_mfderiv.2
      ⟨(potentialSphereCoordinates ι).mdifferentiable (by simp) _,
        SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
  exact hc.comp (potentialDisc_isPseudoholomorphicAt u hz)

/-- Holomorphicity in these fixed complex coordinates implies the actual `J₀` equation. -/
theorem potentialDisc_isHolomorphic_of_coordinates {ι : Type} [Fintype ι]
    {L : Set (ι → UnitSphere)} (u : Disc (sphereProductModel ι) L)
    (h : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ι → ℂ)
      (potentialSphereCoordinates ι ∘ u) openDisc) :
    u.IsHolomorphic (potentialProductStructure ι) := by
  intro z hz
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (sphereProductModel ι) u z :=
    (u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).mdifferentiableAt (by simp)
  have hh := isPseudoholomorphicAt_ofComplexManifold_iff.mpr
    ((h z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz))
  have hl := (isPseudoholomorphicAt_iff_mfderiv.mp hh).2 (1 : ℂ)
  rw [mfderiv_comp z ((potentialSphereCoordinates ι).mdifferentiable (by simp) _) hd] at hl
  change
    mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ) (potentialSphereCoordinates ι) (u z)
      (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel ι) u z
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z (1 : ℂ))) =
      SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ)
        (potentialSphereCoordinates ι (u z))
        (mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ) (potentialSphereCoordinates ι) (u z)
          (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel ι) u z (1 : ℂ))) at hl
  apply ((potentialSphereCoordinates ι).isInvertible_mfderiv (by simp)).injective
  have hl' :
      mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ) (potentialSphereCoordinates ι) (u z)
          (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel ι) u z Complex.I) =
        SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ)
          (potentialSphereCoordinates ι (u z))
          (mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
            (potentialSphereCoordinates ι) (u z)
              (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel ι) u z (1 : ℂ))) := by
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul,
      mul_one, ContinuousLinearMap.comp_apply] using hl
  exact hl'.trans (SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (potentialSphereCoordinates ι)
    (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ))
    (u z) (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel ι) u z (1 : ℂ))).symm

/-- Each sphere projection of an actual `J₀` torus disc is an equator disc. -/
def potentialEquatorDisc {ι : Type} [Fintype ι]
    (u : HolomorphicDisc (sphereProductModel ι) (cliffordTorus ι)
      (potentialProductStructure ι)) (i : ι) : EquatorDisc where
  toFun z := potentialSphereCoordinates ι (u.val z) i
  continuousOn := (continuous_apply i).comp_continuousOn
    ((potentialSphereCoordinates ι).continuous.comp_continuousOn u.val.smooth.continuousOn)
  holomorphic := by
    intro z hz
    have hd := (potentialDisc_coordinates_holomorphic u z hz).mdifferentiableAt
      (isOpen_ball.mem_nhds hz)
    have hi : MDifferentiableAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ℂ)
        (fun p : ι → OnePoint ℂ ↦ p i) (potentialSphereCoordinates ι (u.val z)) := by
      rw [← pi_self_model ℂ ℂ ι]
      exact mdifferentiableAt_apply
    exact (hi.comp z hd).mdifferentiableWithinAt
  boundary z hz := by
    apply (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
    simpa using u.val.boundary hz i

end JainFirst.Floer.V4
