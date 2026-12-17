module

public import JainFirst.Native.StripReversal

/-!
# Reversal data from an odd Hamiltonian

For an anti-symplectic map, oddness of the Hamiltonian implies equivariance of
its Hamiltonian vector field. Thus the literal native strip reversal can be
constructed from the usual geometric identities without a separate assertion
about Hamiltonian chords or flows.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form)

include D in
private theorem form_nondegenerate : form.IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x v hv
  by_contra hne
  exact (D.tame 0 x v hne).ne' (hv (D.complexStructure.tangentEndomorphism (0, x) v))

variable [FiniteDimensional ℝ E]

/-- An anti-symplectic smooth map carries the Hamiltonian vector field of an
odd Hamiltonian to itself. This is a pointwise consequence of nondegeneracy and
the chain rule. -/
theorem mfderiv_hamiltonianVectorField_of_antiForm_of_odd
    (ρ : C^∞⟮I, M; I, M⟯)
    (hform : ∀ (x : M) (v w : TangentSpace I x),
      form.eval₂ (ρ x) (mfderiv I I ρ x v) (mfderiv I I ρ x w) = -form.eval₂ x v w)
    (hodd : ∀ (t : ℝ) (x : M), D.hamiltonian (t, ρ x) = -D.hamiltonian (t, x))
    (t : ℝ) (x : M) :
    mfderiv I I ρ x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) =
      form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) (ρ x) := by
  have hσ := form_nondegenerate D
  have hinj : Injective (mfderiv I I ρ x) :=
    (injective_iff_map_eq_zero (mfderiv I I ρ x)).2 fun v hv ↦
      SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hσ x v fun w ↦ by
        have he := hform x v w
        rw [hv, SmoothBundleForm.eval₂_zero_left] at he
        exact neg_eq_zero.mp he.symm
  have hsurj : Surjective (mfderiv I I ρ x) :=
    (LinearMap.injective_iff_surjective
      (f := ((mfderiv I I ρ x).toLinearMap : E →ₗ[ℝ] E))).1 hinj
  apply (hσ.isInvertible_flat (ρ x)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hsurj w
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, hform,
    hσ.eval₂_hamiltonianVectorField, hσ.eval₂_hamiltonianVectorField]
  have hH : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ D.hamiltonian (t, y)) (ρ x) :=
    (D.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [← mvfderiv_comp_apply x hH (ρ.contMDiff.mdifferentiableAt (by simp))]
  have he : (fun y ↦ D.hamiltonian (t, y)) ∘ ρ = -(fun y ↦ D.hamiltonian (t, y)) :=
    funext (hodd t)
  rw [he, mvfderiv_neg]
  rfl

/-- Construct the concrete reversal data from an anti-symplectic involution,
an anti-invariant almost-complex structure and an odd Hamiltonian. -/
def StripAntiSymmetry.ofOddHamiltonian (L₀ L₁ : Set M)
    (ρ : C^∞⟮I, M; I, M⟯) (hρ : Involutive ρ)
    (hlower : MapsTo ρ L₀ L₀) (hupper : MapsTo ρ L₁ L₁)
    (hform : ∀ (x : M) (v w : TangentSpace I x),
      form.eval₂ (ρ x) (mfderiv I I ρ x v) (mfderiv I I ρ x w) = -form.eval₂ x v w)
    (hJ : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
      D.complexStructure.tangentEndomorphism (t, ρ x) (mfderiv I I ρ x v) =
        -mfderiv I I ρ x (D.complexStructure.tangentEndomorphism (t, x) v))
    (hodd : ∀ (t : ℝ) (x : M), D.hamiltonian (t, ρ x) = -D.hamiltonian (t, x)) :
    StripAntiSymmetry D L₀ L₁ where
  map := ρ
  involutive := hρ
  lower := hlower
  upper := hupper
  antiForm := hform
  antiComplex := hJ
  hamiltonian := mfderiv_hamiltonianVectorField_of_antiForm_of_odd D ρ hform hodd

end JainFirst.Floer
