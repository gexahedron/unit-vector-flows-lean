module

public import JainFirst.DeterminantSquareMap
import all JainFirst.DeterminantSquareSection

/-!
# Transport of determinant rays between different models

A fixed complex equivalence carrying the source reference real form to the
target reference real form fixes the relative determinant convention. The
squared relative determinant of an actual fibre map then carries the source
tangent determinant ray to the target tangent determinant ray.
-/

@[expose] public noncomputable section

open TauCeti
open scoped ComplexConjugate

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Maslov phase is invariant under a simultaneous complex equivalence of
two possibly different model spaces. -/
theorem maslovPhase_eq_of_linearEquiv
    {L₀ L : Submodule ℝ F} {M₀ M : Submodule ℝ G}
    (hL₀ : IsComplexRealForm L₀) (hL : IsComplexRealForm L)
    (hM₀ : IsComplexRealForm M₀) (hM : IsComplexRealForm M)
    (e : F ≃ₗ[ℂ] G)
    (he₀ : L₀.map (e.toLinearMap.restrictScalars ℝ) = M₀)
    (he : L.map (e.toLinearMap.restrictScalars ℝ) = M) :
    hM₀.maslovPhase hM = hL₀.maslovPhase hL := by
  obtain ⟨A, hA⟩ := hL₀.exists_linearEquiv_map_eq hL
  let B : G ≃ₗ[ℂ] G := e.symm.trans (A.trans e)
  have hB : M₀.map (B.toLinearMap.restrictScalars ℝ) = M := by
    calc
      _ = (L₀.map (e.toLinearMap.restrictScalars ℝ)).map
          (B.toLinearMap.restrictScalars ℝ) := by rw [he₀]
      _ = (L₀.map (A.toLinearMap.restrictScalars ℝ)).map
          (e.toLinearMap.restrictScalars ℝ) := by
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        congr 1
        ext x
        simp [B]
      _ = M := by rw [hA, he]
  have hdet : LinearMap.det (B : G →ₗ[ℂ] G) = LinearMap.det (A : F →ₗ[ℂ] F) := by
    simpa only [B, LinearEquiv.coe_trans, LinearMap.comp_assoc] using
      (LinearMap.det_conj (A : F →ₗ[ℂ] F) e)
  rw [← hM₀.maslovPhase_congr (hM₀.map_linearEquiv B) hM hB,
    hM₀.maslovPhase_map, hdet]
  exact (hL₀.maslovPhase_map A).symm.trans
    (hL₀.maslovPhase_congr (hL₀.map_linearEquiv A) hL hA)

/-- The squared determinant relative to a reference-compatible model
equivalence carries the actual source tangent ray to the target tangent ray. -/
theorem mul_detSq_mem_determinantSquareRay_equiv
    {L₀ L : Submodule ℝ F} {M₀ M : Submodule ℝ G}
    (hL₀ : IsComplexRealForm L₀) (hL : IsComplexRealForm L)
    (hM₀ : IsComplexRealForm M₀) (hM : IsComplexRealForm M)
    (e A : F ≃L[ℂ] G)
    (he : L₀.map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) = M₀)
    (hA : L.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) = M)
    {z : ℂ} (hz : z ∈ determinantSquareRay hL₀ hL) :
    (((e.symm : G →L[ℂ] F).comp (A : F →L[ℂ] G)).det) ^ 2 * z ∈
      determinantSquareRay hM₀ hM := by
  let R := A.trans e.symm
  have hmap : (L.map (R.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) = M := by
    rw [← Submodule.map_comp]
    convert hA using 1
    congr 1
    ext x
    simp [R]
  have hp := maslovPhase_eq_of_linearEquiv hL₀
    (hL.map_linearEquiv R.toLinearEquiv) hM₀ hM e.toLinearEquiv he hmap
  have hr := mul_mem_determinantSquareRay_map hL₀ hL R.toLinearEquiv hz
  rw [determinantSquareRay, hp]
  exact hr

end JainFirst
