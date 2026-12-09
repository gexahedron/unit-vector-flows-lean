module

public import JainFirst.PeriodicCohomologyBaseChange
public import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# The support condition in completion invariance

Flat completion commutes with cohomology, but does not make an arbitrary module equal
to its scalar extension. For a finite module over a Noetherian ring, a power of the
completion ideal annihilating the module is sufficient. This applies both to the
equator Jacobian and, once its coefficient action is identified, to the generator
endomorphism cohomology in Smith's Corollary 7.2. The required support condition is
explicit below; no completion invariance is inferred from flatness alone.
-/

public noncomputable section

open scoped TensorProduct

namespace JainFirst.SmithComparison

universe u

variable {A M : Type u} [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- The unit of extension to adic coefficients is bijective on a finite module with
nilpotent support at the completion ideal. -/
theorem completionUnit_bijective_of_nilpotent_support (I : Ideal A) {n : ℕ}
    (hSupport : I ^ n • (⊤ : Submodule A M) = ⊥) :
    Function.Bijective (fun x : M ↦ (1 : AdicCompletion I A) ⊗ₜ[A] x) := by
  let : IsAdicComplete I M := TauCeti.isAdicComplete_of_pow_smul_eq_bot hSupport
  have hunit (x : M) :
      AdicCompletion.ofTensorProduct I M (1 ⊗ₜ[A] x) = AdicCompletion.of I M x := by
    simp [AdicCompletion.ofTensorProduct_tmul]
  have hTensor := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I M
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · apply AdicCompletion.of_injective I M
    simpa only [hunit] using congrArg (AdicCompletion.ofTensorProduct I M) hxy
  · obtain ⟨x, hx⟩ := AdicCompletion.of_surjective I M
      (AdicCompletion.ofTensorProduct I M z)
    exact ⟨x, hTensor.injective ((hunit x).trans hx)⟩

section Periodic

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **Completion invariance with its support hypothesis.** In each parity, the canonical
cohomological scalar-extension map is bijective when the finite cohomology module is
annihilated by a power of the completion ideal. Flatness gives the cohomology comparison;
the support condition gives bijectivity of its input map. -/
theorem completedPeriodicCohomology_bijective_of_nilpotent_support (I : Ideal R)
    (C : CochainComplex (ModuleCat.{u} R) (ZMod 2)) (p : ZMod 2)
    [Module.Finite R (C.homology p)] {n : ℕ}
    (hSupport : I ^ n • (⊤ : Submodule R (C.homology p)) = ⊥) :
    Function.Bijective (fun x : C.homology p ↦
      (periodicCohomologyBaseChangeIso R (AdicCompletion I R) C p).hom (1 ⊗ₜ[R] x)) :=
  (periodicCohomologyBaseChangeIso R (AdicCompletion I R) C p).toLinearEquiv.bijective.comp
    (completionUnit_bijective_of_nilpotent_support I hSupport)

end Periodic

end JainFirst.SmithComparison
