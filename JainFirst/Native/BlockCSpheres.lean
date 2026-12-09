module

public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.J0TriangleSphereArea
public import JainFirst.StripBubbleEnergy
import all JainFirst.J0TriangleSphereArea
import all JainFirst.TrineLagrangian
import all JainFirst.TrineRelativeArea
import all JainFirst.Floer.DiscAnalysis
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Sphere area quantization in the actual block coordinates

The checked trine sphere-period proof is transported to the indexed product of
three spheres used by the block. Regrouping coordinates preserves the actual
round two-form. Thus every native block sphere has area in `4π ℤ`, and every
nonconstant sphere has area at least `4π`.

This gives the geometric sphere threshold. Excluding spheres in an index-two
stable strip still requires the actual index balance and component index
comparison; an arbitrary energy upper bound alone is insufficient.
-/

public noncomputable section

open CategoryTheory Complex Filter Function HomologicalComplex Manifold MeasureTheory
open Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private def nestedCoordinates (p : Fin 3 → UnitSphere) : TrineProduct :=
  (p 0, p 1, p 2)

private theorem nestedCoordinates_smooth :
    ContMDiff (sphereProductModel (Fin 3)) triangleModel ∞ nestedCoordinates :=
  contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)

private theorem nestedCoordinates_derivative (p : Fin 3 → UnitSphere)
    (v : TangentSpace (sphereProductModel (Fin 3)) p) :
    mfderiv (sphereProductModel (Fin 3)) triangleModel nestedCoordinates p v =
      (v 0, v 1, v 2) := by
  have h := ((TauCeti.hasMFDerivAt_apply (I := fun _ : Fin 3 ↦ 𝓡 2) 0 p).prodMk
    ((TauCeti.hasMFDerivAt_apply (I := fun _ : Fin 3 ↦ 𝓡 2) 1 p).prodMk
      (TauCeti.hasMFDerivAt_apply (I := fun _ : Fin 3 ↦ 𝓡 2) 2 p))).mfderiv
  exact DFunLike.congr_fun h v

private theorem nestedCoordinates_preserves_form (p : Fin 3 → UnitSphere)
    (v w : TangentSpace (sphereProductModel (Fin 3)) p) :
    trineProductForm.eval₂ (nestedCoordinates p)
      (mfderiv (sphereProductModel (Fin 3)) triangleModel nestedCoordinates p v)
      (mfderiv (sphereProductModel (Fin 3)) triangleModel nestedCoordinates p w) =
        (sphereProductForm (Fin 3)).eval₂ p v w := by
  rw [nestedCoordinates_derivative, nestedCoordinates_derivative,
    trineProductForm, SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod,
    sphereProductForm_eval, Fin.sum_univ_three]
  simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply (I := 𝓡 2)
      (J := (𝓡 2).prod (𝓡 2)),
    TauCeti.Manifold.tangentSpaceProdEquiv_apply (I := 𝓡 2) (J := 𝓡 2), nestedCoordinates]
  ring

private theorem smooth_nested_sphere_period {u : OnePoint ℂ → TrineProduct}
    (hu : ContMDiff 𝓘(ℝ, ℂ) triangleModel ∞ u) :
    ∃ n : ℤ, (∫ z : ℂ,
      boundaryAreaDensity trineProductForm (fun w : ℂ ↦ u (w : OnePoint ℂ)) univ z) =
        (4 * Real.pi) * (n : ℝ) := by
  open JainFirst.SphereAreaComparison in
    obtain ⟨z, hz⟩ := exists_normalized_cycle
  let a := ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩
    ((smoothSingularHomologyIso 𝓘(ℝ, ℂ) (OnePoint ℂ) (ModuleCat.of ℤ ℤ) 2).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, ℂ) (OnePoint ℂ) : SSet).chainComplex
        (ModuleCat.of ℤ ℤ)).homologyπ 2 z))
  obtain ⟨n, hn⟩ := trineRelativeArea_absolute_mem_four_pi a
  refine ⟨n, ?_⟩
  rw [← hn, ← JainFirst.SphereAreaComparison.integral_eq_affine_area trineProductForm hu]
  have hperiod := relativeArea_singularHomologyπ_map_of_smooth_cycle
    contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel hu z
  change trineRelativeArea ((trinePair.singularHomologyπ (ModuleCat.of ℤ ℤ) 2).hom a) = _
    at hperiod
  rw [hperiod]
  simpa only [SmoothForm.coe_mpullback] using
    JainFirst.SphereAreaComparison.integral_eq_cycle z hz
      (SmoothForm.mpullback u hu trineProductForm)

/-- The actual affine area of every native block sphere is an integral multiple of `4π`. -/
theorem block_sphere_area_mem_four_pi
    (u : HolomorphicSphere (potentialProductStructure (Fin 3))) :
    ∃ n : ℤ, u.area (sphereProductForm (Fin 3)) = (4 * Real.pi) * (n : ℝ) := by
  have hu := nestedCoordinates_smooth.comp u.property.1
  obtain ⟨n, hn⟩ := smooth_nested_sphere_period hu
  refine ⟨n, ?_⟩
  convert hn using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun w : ℂ ↦ (w : OnePoint ℂ)) z :=
    (OnePoint.hasMFDerivAt_coe z).mdifferentiableAt
  have hd := (u.property.1.mdifferentiable (by simp) _).comp z hc
  have hg := mfderiv_comp z (nestedCoordinates_smooth.mdifferentiable (by simp) _) hd
  change boundaryAreaDensity (sphereProductForm (Fin 3))
      (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) univ z = _
  simp only [boundaryAreaDensity, mfderivWithin_univ]
  have heq (v : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) triangleModel
        (fun w : ℂ ↦ nestedCoordinates (u.val (w : OnePoint ℂ))) z v =
      mfderiv (sphereProductModel (Fin 3)) triangleModel nestedCoordinates
        (u.val (z : OnePoint ℂ))
        (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Fin 3))
          (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) z v) :=
    DFunLike.congr_fun hg v
  have harea := congrArg₂ (fun v w : TangentSpace triangleModel
      (nestedCoordinates (u.val (z : OnePoint ℂ))) ↦
      trineProductForm.eval₂ (nestedCoordinates (u.val (z : OnePoint ℂ))) v w)
    (heq 1) (heq Complex.I)
  exact (nestedCoordinates_preserves_form _ _ _).symm.trans harea.symm

/-- Every nonconstant native block sphere has strictly positive actual area. -/
theorem block_sphere_area_pos
    (u : HolomorphicSphere (potentialProductStructure (Fin 3)))
    (hu : ∃ x y, u.val x ≠ u.val y) :
    0 < u.area (sphereProductForm (Fin 3)) := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_sphere_area_gap
    (productStructure_compatible (Fin 3)).tames
  apply hε.trans_le
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  apply hgap u.property.1.continuous ((u.property.1.of_le (by simp)).comp hc)
    u.property.2 (StripCompactness.integrable_sphere_areaDensity u)
  rintro ⟨p, hp⟩
  obtain ⟨x, y, hxy⟩ := hu
  exact hxy ((hp x).trans (hp y).symm)

/-- A nonconstant sphere in the block consumes at least `4π` of actual energy. -/
theorem block_sphere_four_pi_le_area
    (u : HolomorphicSphere (potentialProductStructure (Fin 3)))
    (hu : ∃ x y, u.val x ≠ u.val y) :
    4 * Real.pi ≤ u.area (sphereProductForm (Fin 3)) := by
  obtain ⟨n, hn⟩ := block_sphere_area_mem_four_pi u
  have hp := block_sphere_area_pos u hu
  rw [hn] at hp ⊢
  have hnp : 0 < (n : ℝ) := pos_of_mul_pos_right hp (by positivity)
  have hnint : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hnp
    omega
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hnint
  nlinarith [Real.pi_pos]

end JainFirst.Native.Slice.Block
