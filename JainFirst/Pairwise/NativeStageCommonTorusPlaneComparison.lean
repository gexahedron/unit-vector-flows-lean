module

public import JainFirst.Pairwise.ConstantComplexPlaneExtension
public import JainFirst.Pairwise.NativeStageCommonTorusGaussRange

/-!
# One actual constant complex map for the common stage torus

SOURCE-ONLY, UNCOMPILED. The range-decomposition import is a contained
source draft. Its two identities are derived from the genuine native stage
and original torus differentials. The actual full planes are complex real
forms, so their fixed active factors are complex real forms as well. Choose
one complex map between those fixed factors, extend by the identity on the
common varying inactive factor, and conjugate by the literal dart split.
No numerical determinant, winding, degree or index equality is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.NativeStageCommonTorus

open Floer GraphCoefficients

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Finset E)

/-- One actual complex-linear map carries every original torus Gauss plane
to the native stage Gauss plane on the common carrier. Every inactive dart
coordinate is literally fixed. There is no supplied plane-map certificate:
the actual differential range decompositions derive the map. -/
theorem exists_commonTorus_constant_complex_plane_map_with_inactive :
    ∃ A : (Dart E → ℂ) ≃L[ℂ] (Dart E → ℂ),
      (∀ p : commonTorusCarrier s,
        (commonTorusOriginalTorusPlane G φ s p).map
            (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          commonTorusStagePlane G φ s p) ∧
      (∀ (x : Dart E → ℂ) (d : Dart E), d.1 ∉ s → A x d = x d) := by
  obtain ⟨A, hA, hInactive⟩ := exists_constant_complex_map_of_fixed_factors
    (stageComplexSplit s)
    (commonTorusOriginalTorusPlane G φ s)
    (commonTorusStagePlane G φ s)
    (fixedTorusActiveComplexPlane G φ s)
    (fixedStageActiveComplexPlane s)
    (commonInactiveComplexPlane s)
    (commonTorusOriginalTorusPlane_isRealForm G φ s)
    (commonTorusStagePlane_isRealForm G φ s)
    (commonTorusOriginalTorusPlane_map_stageComplexSplit G φ s)
    (commonTorusStagePlane_map_stageComplexSplit G φ s)
    (fun _ ↦ (1 : Circle))
  refine ⟨A, hA, ?_⟩
  intro x d hd
  have h := congrFun (hInactive x) (⟨d, hd⟩ : StageEquatorDart s)
  simpa only [stageComplexSplit_apply] using h

/-- The exact constant-plane-map interface consumed by the scalar
determinant-section comparison, proved from the original native geometry. -/
theorem exists_commonTorus_constant_complex_plane_map :
    ∃ A : (Dart E → ℂ) ≃L[ℂ] (Dart E → ℂ),
      ∀ p : commonTorusCarrier s,
        (commonTorusOriginalTorusPlane G φ s p).map
            (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          commonTorusStagePlane G φ s p := by
  obtain ⟨A, hA, _⟩ := exists_commonTorus_constant_complex_plane_map_with_inactive G φ s
  exact ⟨A, hA⟩

end JainFirst.Pairwise.NativeStageCommonTorus
