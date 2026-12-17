module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
public import JainFirst.SphereProductMaslovSections
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.SphereProductMaslovSections
import all JainFirst.DeterminantSquareSection

/-!
# The actual complex tangent regrouping of three spheres

The finite-product and nested-product presentations are related by their
literal coordinate regrouping. Its complex differential is continuous in the
actual tangent bundle topologies, and hence induces the corresponding map of
squared determinant bundles.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The holomorphic regrouping of the three complex sphere factors. -/
def complexTripleRegrouping :
    (Fin 3 → OnePoint ℂ) ≃ₘ⟮𝓘(ℂ, Fin 3 → ℂ), 𝓘(ℂ, TrineComplexCoordinates)⟯
      RiemannTrineProduct where
  toFun p := (p 0, p 1, p 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [← pi_self_model ℂ ℂ (Fin 3), modelWithCornersSelf_prod,
      modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  contMDiff_invFun := by
    rw [← pi_self_model ℂ ℂ (Fin 3), modelWithCornersSelf_prod,
      modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact contMDiff_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact contMDiff_fst
      · exact contMDiff_fst.comp contMDiff_snd
      · exact contMDiff_snd.comp contMDiff_snd

/-- The corresponding regrouping of the actual round spheres. -/
def sphereTripleRegrouping : C((Fin 3 → UnitSphere), TrineProduct) :=
  ⟨fun p ↦ (p 0, p 1, p 2),
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))⟩

/-- Fixed round complex coordinates commute with literal regrouping. -/
theorem sphereTripleRegrouping_coordinates (p : Fin 3 → UnitSphere) :
    trineRiemannCoordinates (sphereTripleRegrouping p) =
      complexTripleRegrouping (potentialSphereCoordinates (Fin 3) p) := by
  rw [trineRiemannCoordinates_apply]
  exact Prod.ext (potentialSphereCoordinates_apply p 0).symm
    (Prod.ext (potentialSphereCoordinates_apply p 1).symm
      (potentialSphereCoordinates_apply p 2).symm)

/-- The actual complex differential of regrouping in the preferred tangent
models, over the corresponding physical sphere points. -/
def complexTangentTripleRegrouping (p : Fin 3 → UnitSphere) :
    (Fin 3 → ℂ) ≃L[ℂ] TrineComplexCoordinates :=
  (tangentSpaceCastModel 𝓘(ℂ, Fin 3 → ℂ)
      (potentialSphereCoordinates (Fin 3) p)).symm.trans
    ((complexTripleRegrouping.mfderivToContinuousLinearEquiv (by simp)
      (potentialSphereCoordinates (Fin 3) p)).trans
      (tangentSpaceCastModel 𝓘(ℂ, TrineComplexCoordinates)
        (complexTripleRegrouping (potentialSphereCoordinates (Fin 3) p))))

theorem complexTangentTripleRegrouping_apply (p : Fin 3 → UnitSphere) (x : Fin 3 → ℂ) :
    complexTangentTripleRegrouping p x =
      (mfderiv 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, TrineComplexCoordinates)
        complexTripleRegrouping (potentialSphereCoordinates (Fin 3) p) x :
          TrineComplexCoordinates) := by
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) x

/-- The tangent map is continuous in the two original complex tangent cores;
no trivialization or phase equality is supplied as extra data. -/
theorem continuous_complexTangentTripleRegrouping :
    Continuous (fun z : (sphereProductComplexTangentCore (Fin 3)).TotalSpace ↦
      (⟨sphereTripleRegrouping z.proj, complexTangentTripleRegrouping z.proj z.2⟩ :
        (pairComplexTangentCore (P := trinePair) (F := TrineComplexCoordinates)
          trineRiemannCoordinates).TotalSpace)) := by
  let C := sphereProductComplexTangentCore (Fin 3)
  let pbase : C(C.TotalSpace, Fin 3 → UnitSphere) := ⟨TotalSpace.proj, C.continuous_proj⟩
  have hsource : Continuous (fun z : C.TotalSpace ↦
      (⟨potentialSphereCoordinates (Fin 3) z.proj, z.2⟩ :
        (tangentBundleCore 𝓘(ℂ, Fin 3 → ℂ) (Fin 3 → OnePoint ℂ)).TotalSpace)) :=
    (continuous_lift_pullbackBundleCore_mk_iff
      (tangentBundleCore 𝓘(ℂ, Fin 3 → ℂ) (Fin 3 → OnePoint ℂ))
      ⟨potentialSphereCoordinates (Fin 3), (potentialSphereCoordinates (Fin 3)).continuous⟩
      pbase (fun z ↦ z.2)).1 continuous_id
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, TrineComplexCoordinates) RiemannTrineProduct)
    trineRiemannCoordinates (sphereTripleRegrouping.comp pbase)
    (fun z ↦ complexTangentTripleRegrouping z.proj z.2)).2
  have h := (complexTripleRegrouping.contMDiff.continuous_tangentMap (by simp)).comp hsource
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap]
  apply TotalSpace.ext
  · exact (sphereTripleRegrouping_coordinates z.proj).symm
  · exact heq_of_eq (complexTangentTripleRegrouping_apply z.proj z.2).symm

end JainFirst.Floer.V4
