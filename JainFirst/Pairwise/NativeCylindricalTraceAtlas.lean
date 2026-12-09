module

public import JainFirst.Pairwise.NativeCylindricalTrace
public import JainFirst.Pairwise.NativePlaneHandleLift

/-! The global cylindrical trace as a proper native Lagrangian three-manifold. -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option autoImplicit false

/-- The actual closed cylindrical trace has its subspace topology and a smooth
three-dimensional atlas. Its single inclusion includes the nonpolar circle
bundle, both polar products, and the complete exterior and outgoing cylinders. -/
theorem cylindricalTrace_isProperLagrangian {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < (1 : ℝ) / 2) :
    ∃ c : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR),
      letI := c
      IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) ∧
        nativeLiftedCollarNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, (ℝ × ℝ) × ℝ)
          (Subtype.val : cylindricalTrace hR → ℂ × (UnitSphere × UnitSphere)) ∧
        IsProperMap (Subtype.val : cylindricalTrace hR → ℂ × (UnitSphere × UnitSphere)) := by
  classical
  obtain ⟨c, hc, hL, -⟩ := planeHandle_isProperLagrangian hR hsmall
  let : ChartedSpace Plane (planeHandle hR) := c
  let : IsManifold 𝓘(ℝ, Plane) ∞ (planeHandle hR) := hc
  have hlift := nativeSurfaceLift_of_annulus_isLagrangianEmbedding hL
  have hpolar := polarArc_isLagrangianEmbedding
    (horizontalPlanarArc_isSmoothEmbedding hR 1 horizontalTraceRotation_ne_zero)
  have hpatch : ∀ s : cylindricalTrace hR,
      ∃ (V : Opens ((ℝ × ℝ) × ℝ)) (ψ : V → cylindricalTrace hR),
        IsOpenEmbedding ψ ∧ s ∈ range ψ ∧
          nativeLiftedCollarNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, (ℝ × ℝ) × ℝ)
            ((Subtype.val : cylindricalTrace hR → ℂ × (UnitSphere × UnitSphere)) ∘ ψ) := by
    intro s
    rcases cylindricalTrace_piece_cover hR s with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [← hp]
      let e : (Plane × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
        (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
          (by simp [Plane, Module.finrank_prod])).some
      exact JainFirst.Pairwise.exists_lagrangianModelPatch_of_openEmbedding
        nativeLiftedCollarNondegenerate _ _
        (nonpolarCylindricalTracePiece_isOpenEmbedding hR hsmall) hlift e p
    · rw [← hp]
      let e : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
        (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
          (by simp [Module.finrank_prod])).some
      exact JainFirst.Pairwise.exists_lagrangianModelPatch_of_openEmbedding
        nativeLiftedCollarNondegenerate _ _
        (polarCylindricalTracePiece_isOpenEmbedding hR hsmall)
        (hpolar.comp_subtype_val polarCylindricalTraceSource) e p
  choose V ψ hψ hcover hLag using hpatch
  exact JainFirst.Pairwise.exists_lagrangianSubsetAtlas_of_openPieces
    nativeLiftedCollarNondegenerate (cylindricalTrace hR)
    (isClosed_cylindricalTrace hR hsmall) ψ hψ (fun s ↦ ⟨s, hcover s⟩) hLag

end JainFirst.Pairwise.GraphTrace
