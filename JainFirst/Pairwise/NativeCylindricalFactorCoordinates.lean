module

public import JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex
public import JainFirst.Unconditional.CrossBlock.Energy.FactorWinding
public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
public import JainFirst.DeterminantSquareMap
public import JainFirst.Floer.V4.PairExistence.SphereProductComplexRegrouping
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore

/-!
# Actual complex tangent regrouping at the selected cylindrical edge

The complex coordinate change reads the selected two sphere coordinates and
every remaining dart. Its derivative is a genuine continuous complex bundle
isomorphism. It therefore supplies the original positive-normalized squared
determinant map, without a Maslov or winding identity as input.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "D" => Dart E
local notation "RD" => RemainingDart edge
local notation "Fₖ" => (ℂ × ℂ) × (RD → ℂ)
local notation "Yₖ" => RiemannSphereProduct × (RD → OnePoint ℂ)

local instance factorCoordinateCharts : ChartedSpace Fₖ Yₖ :=
  prodChartedSpace (ℂ × ℂ) RiemannSphereProduct (RD → ℂ) (RD → OnePoint ℂ)

local instance factorCoordinateManifold : IsManifold 𝓘(ℂ, Fₖ) ∞ Yₖ := by
  rw [modelWithCornersSelf_prod (E := ℂ × ℂ) (F := RD → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ × ℂ)) (I' := 𝓘(ℂ, RD → ℂ))
    RiemannSphereProduct (RD → OnePoint ℂ)

/-- The original compact-factor complex coordinate diffeomorphism, viewed
as a continuous map for its actual pulled-back tangent core. -/
def compactComplexCoordinates : C(Compact edge, Yₖ) :=
  ⟨mixedStageCobordismRelativeCompactCoordinates RD,
    (mixedStageCobordismRelativeCompactCoordinates RD).continuous⟩

/-- The literal holomorphic regrouping of the selected pair and untouched
coordinates, including poles and an empty untouched factor. -/
def complexEdgeRegrouping :
    (D → OnePoint ℂ) ≃ₘ⟮𝓘(ℂ, D → ℂ), 𝓘(ℂ, Fₖ)⟯ Yₖ where
  toFun p := ((p (edge, false), p (edge, true)), fun d ↦ p d.val)
  invFun p d := if h : d.1 = edge then if d.2 then p.1.2 else p.1.1 else p.2 ⟨d, h⟩
  left_inv p := by
    funext d
    rcases d with ⟨e, b⟩
    by_cases h : e = edge
    · subst e
      cases b <;> simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · funext d
      simp [d.property]
  contMDiff_toFun := by
    rw [← pi_self_model ℂ ℂ D, modelWithCornersSelf_prod,
      modelWithCornersSelf_prod (E := ℂ) (F := ℂ), ← pi_self_model ℂ ℂ RD]
    exact (contMDiff_apply.prodMk contMDiff_apply).prodMk
      (contMDiff_pi_iff.mpr fun _ ↦ contMDiff_apply)
  contMDiff_invFun := by
    rw [← pi_self_model ℂ ℂ D, modelWithCornersSelf_prod,
      modelWithCornersSelf_prod (E := ℂ) (F := ℂ), ← pi_self_model ℂ ℂ RD]
    apply contMDiff_pi_iff.mpr
    intro d
    change ContMDiff ((𝓘(ℂ).prod 𝓘(ℂ)).prod (ModelWithCorners.pi fun _ : RD ↦ 𝓘(ℂ)))
      𝓘(ℂ) ∞ (fun p : Yₖ ↦ if h : d.1 = edge then
        if d.2 then p.1.2 else p.1.1 else p.2 ⟨d, h⟩)
    by_cases hd : d.1 = edge
    · by_cases hb : d.2 = true
      · simp only [dite_eq_left hd, ite_eq_left hb]
        exact contMDiff_snd.comp contMDiff_fst
      · simp only [dite_eq_left hd, ite_eq_right hb]
        exact contMDiff_fst.comp contMDiff_fst
    · simp only [dite_eq_right hd]
      exact contMDiff_apply.comp contMDiff_snd

/-- The same regrouping of the actual sphere points. -/
def edgeCoordinates : C((D → UnitSphere), Compact edge) :=
  ⟨coordinates edge, (contMDiff_coordinates edge).continuous⟩

/-- Fixed complex coordinates commute with the actual physical regrouping. -/
theorem edgeCoordinates_complex (p : D → UnitSphere) :
    compactComplexCoordinates edge (edgeCoordinates edge p) =
      complexEdgeRegrouping edge (potentialSphereCoordinates D p) := by
  change mixedStageCobordismRelativeCompactCoordinates RD (coordinates edge p) =
    ((potentialSphereCoordinates D p (edge, false), potentialSphereCoordinates D p (edge, true)),
      fun d ↦ potentialSphereCoordinates D p d.val)
  rw [mixedStageCobordismRelativeCompactCoordinates_apply]
  apply Prod.ext
  · rw [antidiagonalRiemannCoordinates_apply]
    exact Prod.ext (potentialSphereCoordinates_apply p (edge, false)).symm
      (potentialSphereCoordinates_apply p (edge, true)).symm
  · funext d
    change potentialSphereCoordinates RD (fun d ↦ p d.val) d =
      potentialSphereCoordinates D p d.val
    simp only [potentialSphereCoordinates_apply]

/-- A fixed model equivalence for the determinant convention. It extracts
the very same dart coordinates as the physical map. -/
def edgeFibreRegrouping : (D → ℂ) ≃L[ℂ] Fₖ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p ↦ ((p (edge, false), p (edge, true)), fun d ↦ p d.val)
    invFun := fun p d ↦ if h : d.1 = edge then if d.2 then p.1.2 else p.1.1 else p.2 ⟨d, h⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := by
      intro p
      funext d
      rcases d with ⟨e, b⟩
      by_cases h : e = edge
      · subst e
        cases b <;> simp
      · simp [h]
    right_inv := by
      intro p
      apply Prod.ext
      · apply Prod.ext <;> simp
      · funext d
        simp [d.property] }

/-- The actual complex derivative, in the preferred tangent models. -/
def edgeTangentRegrouping (p : D → UnitSphere) : (D → ℂ) ≃L[ℂ] Fₖ :=
  (tangentSpaceCastModel 𝓘(ℂ, D → ℂ) (potentialSphereCoordinates D p)).symm.trans
    (((complexEdgeRegrouping edge).mfderivToContinuousLinearEquiv (by simp)
      (potentialSphereCoordinates D p)).trans
      (tangentSpaceCastModel 𝓘(ℂ, Fₖ)
        (complexEdgeRegrouping edge (potentialSphereCoordinates D p))))

theorem edgeTangentRegrouping_apply (p : D → UnitSphere) (v : D → ℂ) :
    edgeTangentRegrouping edge p v =
      (mfderiv 𝓘(ℂ, D → ℂ) 𝓘(ℂ, Fₖ) (complexEdgeRegrouping edge)
        (potentialSphereCoordinates D p) v : Fₖ) := by
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) v

/-- Continuity uses the genuine tangent bundle topology across all preferred
charts. No globally trivialized tangent bundle is assumed. -/
theorem continuous_edgeTangentRegrouping :
    Continuous fun z : (sphereProductComplexTangentCore D).TotalSpace ↦
      (⟨edgeCoordinates edge z.proj, edgeTangentRegrouping edge z.proj z.2⟩ :
        (pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ)
          (compactComplexCoordinates edge)).TotalSpace) := by
  let C := sphereProductComplexTangentCore D
  let pbase : C(C.TotalSpace, D → UnitSphere) := ⟨TotalSpace.proj, C.continuous_proj⟩
  have hsource : Continuous fun z : C.TotalSpace ↦
      (⟨potentialSphereCoordinates D z.proj, z.2⟩ :
        (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace) :=
    (continuous_lift_pullbackBundleCore_mk_iff
      (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
      ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
      pbase (fun z ↦ z.2)).1 continuous_id
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ) (compactComplexCoordinates edge)
    ((edgeCoordinates edge).comp pbase)
    (fun z ↦ edgeTangentRegrouping edge z.proj z.2)).2
  have h := ((complexEdgeRegrouping edge).contMDiff.continuous_tangentMap (by simp)).comp hsource
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap]
  apply TotalSpace.ext
  · exact (edgeCoordinates_complex edge z.proj).symm
  · exact heq_of_eq (edgeTangentRegrouping_apply edge z.proj z.2).symm

/-- The resulting map of the actual squared determinant Thom pairs. -/
def edgeDeterminantRegrouping :
    thomPair ℂ (squaredDeterminantCore (sphereProductComplexTangentCore D)).Fiber ⟶
      thomPair ℂ (coordDetCore (F := Fₖ) (compactComplexCoordinates edge)).Fiber :=
  determinantSquareThomPairMap (sphereProductComplexTangentCore D)
    (pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ) (compactComplexCoordinates edge))
    (edgeCoordinates edge) (edgeFibreRegrouping edge) (edgeTangentRegrouping edge)
    (continuous_edgeTangentRegrouping edge)

end JainFirst.Pairwise.NativeCylindricalFactor
