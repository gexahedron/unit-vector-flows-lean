module

public import JainFirst.Floer.Strip
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.SphereProductMaslovSections
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# Compatible unperturbed strip data on a vertex block

The fixed product structure acts coordinatewise and is compatible with the actual
round product form. This constructs native strip data with identically zero Hamiltonian.
No strip regularity, compactification, or gluing assertion is assumed in the construction.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem coordinates_derivative {ι : Type} [Fintype ι]
    (p : ι → UnitSphere) (v : TangentSpace (sphereProductModel ι) p) (i : ι) :
    mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
        (potentialSphereCoordinates ι) p v i =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm (p i) (v i) := by
  change mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
    (fun q : ι → UnitSphere ↦ fun j ↦ sphereDiffeomorph.symm (q j)) p v i = _
  rw [← pi_self_model ℝ ℂ ι]
  have hd (j : ι) : MDifferentiableAt (sphereProductModel ι) 𝓘(ℝ, ℂ)
      (fun q : ι → UnitSphere ↦ sphereDiffeomorph.symm (q j)) p :=
    (sphereDiffeomorph.symm.mdifferentiable (by simp) _).comp p
      ((mdifferentiable_apply (i := j)).mdifferentiableAt)
  rw [TauCeti.mfderiv_pi hd]
  change mfderiv (sphereProductModel ι) 𝓘(ℝ, ℂ)
    (sphereDiffeomorph.symm ∘ fun q : ι → UnitSphere ↦ q i) p v = _
  rw [mfderiv_comp p (sphereDiffeomorph.symm.mdifferentiable (by simp) _)
    ((mdifferentiable_apply (i := i)).mdifferentiableAt), TauCeti.mfderiv_apply]
  rfl

/-- The fixed product structure acts separately on the round sphere tangent spaces. -/
theorem productStructure_apply {ι : Type} [Fintype ι]
    (p : ι → UnitSphere) (v : TangentSpace (sphereProductModel ι) p) (i : ι) :
    potentialProductStructure ι p v i = TiltedTorus.sphereStructure (p i) (v i) := by
  apply (sphereDiffeomorph.symm.isInvertible_mfderiv (by simp)).injective
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (potentialSphereCoordinates ι)
    (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ)) p v
  have hi := congrFun h i
  rw [coordinates_derivative, SmoothAlmostComplexStructure.ofComplexManifold_apply] at hi
  change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm (p i)
    (potentialProductStructure ι p v i) =
      Complex.I • (mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
        (potentialSphereCoordinates ι) p v i) at hi
  rw [coordinates_derivative] at hi
  have hs := SmoothAlmostComplexStructure.mfderiv_pullback_apply sphereDiffeomorph.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (p i) (v i)
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hs
  exact hi.trans hs.symm

private theorem sphere_compatible :
    sphereAreaForm.Compatible TiltedTorus.sphereStructure := by
  have hc : sphereForm.Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
    refine ⟨SmoothTwoForm.invariant_iff.2 ?_, SmoothTwoForm.tames_iff.2 ?_⟩
    · intro p v w
      simp only [sphereForm, SmoothForm.eval₂_smul]
      rw [SmoothTwoForm.invariant_iff.1 OnePoint.compatible_fubiniStudyForm.invariant]
    · intro p v hv
      simp only [sphereForm, SmoothForm.eval₂_smul, smul_eq_mul]
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (SmoothTwoForm.tames_iff.1 OnePoint.compatible_fubiniStudyForm.tames p v hv)
  have h := hc.pullback sphereDiffeomorph.symm
  have hform : SmoothForm.mpullback sphereDiffeomorph.symm
      sphereDiffeomorph.symm.contMDiff sphereForm = sphereAreaForm := by
    rw [← sphereDiffeomorph_pullback]
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      ← mpullback_comp (sphereDiffeomorph.symm.mdifferentiable (by simp))
        (sphereDiffeomorph.mdifferentiable (by simp))]
    change mpullback (𝓡 2) (𝓡 2) (sphereDiffeomorph ∘ sphereDiffeomorph.symm)
      sphereAreaForm.val = sphereAreaForm.val
    rw [show sphereDiffeomorph ∘ sphereDiffeomorph.symm = id from
      funext sphereDiffeomorph.apply_symm_apply, mpullback_id]
  rw [hform] at h
  exact h

/-- The actual round product form is compatible with the fixed product structure. -/
theorem productStructure_compatible (ι : Type) [Fintype ι] :
    (sphereProductForm ι).Compatible (potentialProductStructure ι) := by
  classical
  refine ⟨SmoothTwoForm.invariant_iff.2 ?_, SmoothTwoForm.tames_iff.2 ?_⟩
  · intro p v w
    rw [sphereProductForm_eval, sphereProductForm_eval]
    apply Finset.sum_congr rfl
    intro i _
    rw [productStructure_apply, productStructure_apply]
    exact SmoothTwoForm.invariant_iff.1 sphere_compatible.invariant (p i) (v i) (w i)
  · intro p v hv
    rw [sphereProductForm_eval]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    apply Finset.sum_pos'
    · intro j _
      rw [productStructure_apply]
      by_cases hj : v j = 0
      · simp [hj]
      · exact (SmoothTwoForm.tames_iff.1 sphere_compatible.tames (p j) (v j) hj).le
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [productStructure_apply]
      exact SmoothTwoForm.tames_iff.1 sphere_compatible.tames (p i) (v i) hi

/-- Native strip data on the three spheres with `H = 0` and constant structure `J₀`. -/
@[expose] def stripData : StripData (sphereProductForm (Fin 3)) where
  hamiltonian := 0
  complexStructure := ContMDiffAlmostComplexStructureFamily.const
    ((potentialProductStructure (Fin 3)).toContMDiff ⊤)
  tame := by
    intro t p v hv
    change 0 < (sphereProductForm (Fin 3)).eval₂ p v
      ((potentialProductStructure (Fin 3)).toEndomorphism p v)
    exact SmoothTwoForm.tames_iff.1
      (productStructure_compatible (Fin 3)).tames p v hv
  invariant := by
    intro t p v w
    change (sphereProductForm (Fin 3)).eval₂ p
      ((potentialProductStructure (Fin 3)).toEndomorphism p v)
      ((potentialProductStructure (Fin 3)).toEndomorphism p w) = _
    exact SmoothTwoForm.invariant_iff.1
      (productStructure_compatible (Fin 3)).invariant p v w

/-- The chosen Hamiltonian vanishes at every time and target point. -/
@[simp] theorem stripData_hamiltonian (t : ℝ) (p : Fin 3 → UnitSphere) :
    stripData.hamiltonian (t, p) = 0 := rfl

/-- On the whole strip the chosen structure is exactly the fixed product structure. -/
@[simp] theorem stripData_complexStructure (t : ℝ) (p : Fin 3 → UnitSphere)
    (v : TangentSpace (sphereProductModel (Fin 3)) p) :
    stripData.complexStructure.tangentEndomorphism (t, p) v =
      potentialProductStructure (Fin 3) p v := by
  rfl

end JainFirst.Native.Slice.Block
