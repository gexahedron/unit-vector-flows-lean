module

public import JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry
public import JainFirst.Pairwise.NativeCylindricalFactorCoordinates
public import JainFirst.Pairwise.MixedStageMaslovSections
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import all JainFirst.SphereProductMaslovSections

/-!
# The original full-stage tangent at a remaining-factor slice

Differentiate the actual selected-edge coordinate regrouping and the actual
full-stage product parametrization. The resulting plane is the product of
the selected antidiagonal tangent and the untouched factor tangent. The
same-range smooth-embedding theorem removes the native support's choice of
parameter witness, without replacing the original Gauss plane.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex CylindricalGraphBraneAttachment
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "D" => Dart E
local notation "RD" => RemainingDart edge
local notation "Fₖ" => (ℂ × ℂ) × (RD → ℂ)
local notation "Yₖ" => RiemannSphereProduct × (RD → OnePoint ℂ)

local instance remainingCoordinateCharts : ChartedSpace Fₖ Yₖ :=
  prodChartedSpace (ℂ × ℂ) RiemannSphereProduct (RD → ℂ) (RD → OnePoint ℂ)

local instance remainingCoordinateManifold : IsManifold 𝓘(ℂ, Fₖ) ∞ Yₖ := by
  rw [modelWithCornersSelf_prod (E := ℂ × ℂ) (F := RD → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ × ℂ)) (I' := 𝓘(ℂ, RD → ℂ))
    RiemannSphereProduct (RD → OnePoint ℂ)

/-- Restriction of scalars identifies the real derivative used by the
native brane tangent with the actual complex tangent regrouping. -/
theorem remaining_edgeTangentRegrouping_real_apply (p : (Dart E → UnitSphere)) (x : D → ℂ) :
    edgeTangentRegrouping edge p x =
      (mfderiv 𝓘(ℝ, D → ℂ) 𝓘(ℝ, Fₖ) (complexEdgeRegrouping edge)
        (potentialSphereCoordinates D p) x : Fₖ) := by
  rw [edgeTangentRegrouping_apply]
  exact (DFunLike.congr_fun
    (((complexEdgeRegrouping edge).mdifferentiable (by simp) _).mfderiv_restrictScalars ℝ) x).symm

/-- The derivative range of the actual product parametrization splits into
its two literal complex tangent images. -/
theorem remainingStageProduct_complexTangent (s : Finset E)
    (z : UnitSphere × NativeStageCarrier (remainingActive edge s)) :
    (mfderiv ((𝓡 2).prod (nativeStageModel (remainingActive edge s)))
      𝓘(ℝ, Fₖ) (compactComplexCoordinates edge ∘ remainingStageProductParam edge s) z).range =
      (antidiagonalRiemannTangentPlane z.1).prod
        (factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD) (remainingEmbedding edge s) z.2) := by
  let f : UnitSphere → RiemannSphereProduct :=
    fun p ↦ antidiagonalRiemannCoordinates (p, -p)
  let g : NativeStageCarrier (remainingActive edge s) → (RD → OnePoint ℂ) :=
    fun q ↦ potentialSphereCoordinates RD (remainingEmbedding edge s q)
  have he : compactComplexCoordinates edge ∘ remainingStageProductParam edge s = Prod.map f g := by
    funext q
    exact mixedStageCobordismRelativeCompactCoordinates_apply RD
      (remainingStageProductParam edge s q)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℂ) ∞ f := contMDiff_antidiagonalRiemannEmbedding
  have hg : ContMDiff (nativeStageModel (remainingActive edge s)) 𝓘(ℝ, RD → ℂ) ∞ g :=
    (potentialSphereCoordinates RD).contMDiff.comp (remainingEmbedding edge s).contMDiff
  have hd : (mfderiv ((𝓡 2).prod (nativeStageModel (remainingActive edge s)))
      𝓘(ℝ, Fₖ) (Prod.map f g) z : _ →L[ℝ] Fₖ) =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ) f z.1).prodMap
        (mfderiv (nativeStageModel (remainingActive edge s)) 𝓘(ℝ, RD → ℂ) g z.2) := by
    rw [modelWithCornersSelf_prod (E := ℂ × ℂ) (F := RD → ℂ)]
    exact mfderiv_prodMap (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [he, hd]
  change ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ) f z.1).toLinearMap.prodMap
    (mfderiv (nativeStageModel (remainingActive edge s)) 𝓘(ℝ, RD → ℂ) g z.2).toLinearMap).range = _
  rw [LinearMap.range_prodMap]
  rfl

/-- The physical regrouping sends the full-stage tangent to the actual
selected antidiagonal tangent times the actual remaining tangent. -/
theorem remainingStageFull_complexTangent_map (s : Finset E)
    (z : UnitSphere × NativeStageCarrier (remainingActive edge s)) :
    ((mfderiv ((𝓡 2).prod (nativeStageModel (remainingActive edge s))) 𝓘(ℝ, D → ℂ)
      (potentialSphereCoordinates D ∘ remainingStageFullEmbedding edge s) z).range).map
      ((edgeTangentRegrouping edge (remainingStageFullEmbedding edge s z)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (antidiagonalRiemannTangentPlane z.1).prod
        (factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD) (remainingEmbedding edge s) z.2) := by
  let J := (𝓡 2).prod (nativeStageModel (remainingActive edge s))
  let k := potentialSphereCoordinates D ∘ remainingStageFullEmbedding edge s
  have hk : MDifferentiable J 𝓘(ℝ, D → ℂ) k :=
    ((potentialSphereCoordinates D).contMDiff.comp
      (remainingStageFullEmbedding edge s).contMDiff).mdifferentiable (by simp)
  have hfactor : compactComplexCoordinates edge ∘ remainingStageProductParam edge s =
      complexEdgeRegrouping edge ∘ k := by
    funext q
    have h := edgeCoordinates_complex edge (remainingStageFullEmbedding edge s q)
    have hp : edgeCoordinates edge (remainingStageFullEmbedding edge s q) =
        remainingStageProductParam edge s q := by
      rw [remainingStageFullEmbedding_apply]
      exact coordinates_assemble edge _
    rw [hp] at h
    exact h
  have hcomp : (mfderiv J 𝓘(ℝ, Fₖ) (complexEdgeRegrouping edge ∘ k) z : _ →L[ℝ] Fₖ) =
      ((edgeTangentRegrouping edge (remainingStageFullEmbedding edge s z)).toContinuousLinearMap.restrictScalars ℝ).comp
        (mfderiv J 𝓘(ℝ, D → ℂ) k z) := by
    rw [mfderiv_comp z
      (((complexEdgeRegrouping edge).mdifferentiable (by simp) _).restrictScalars ℝ) (hk z)]
    apply ContinuousLinearMap.ext
    intro x
    exact (remaining_edgeTangentRegrouping_real_apply edge
      (remainingStageFullEmbedding edge s z) _).symm
  rw [← remainingStageProduct_complexTangent edge s z, hfactor, hcomp]
  exact (LinearMap.range_comp _ _).symm

variable {V : Type} [Fintype V] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The tangent used by the original full-graph Maslov character has this
same product decomposition. No alternate graph on the remaining edges is used. -/
theorem remainingStage_nativeTangent_map (s : Finset E)
    (z : UnitSphere × NativeStageCarrier (remainingActive edge s))
    (hz : remainingStageFullEmbedding edge s z ∈ edgeStage (insert edge s)) :
    (mixedStageComplexTangentPlane G φ (some (insert edge s))
      ⟨remainingStageFullEmbedding edge s z, hz⟩).map
      ((edgeTangentRegrouping edge (remainingStageFullEmbedding edge s z)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (antidiagonalRiemannTangentPlane z.1).prod
        (factorPlane (F := RD → ℂ) (potentialSphereCoordinates RD) (remainingEmbedding edge s) z.2) := by
  let B := mixedStageLabelBrane G φ (some (insert edge s))
  let x : B.support := ⟨remainingStageFullEmbedding edge s z,
    (mixedStageLabelBrane_support G φ (some (insert edge s))).symm ▸ hz⟩
  let y := x.property.choose
  have hy : B.embedding y = remainingStageFullEmbedding edge s z := x.property.choose_spec
  have hrange : range B.embedding = range (remainingStageFullEmbedding edge s) := by
    change range (nativeStageParam (insert edge s)) = _
    rw [range_nativeStageParam, remainingStageFullEmbedding_range]
  have hplane := range_mfderiv_comp_eq_of_range_eq
    (mixedStageLabelBrane_valid G φ (some (insert edge s))).2.1.isSmoothEmbedding
    (remainingStageFullEmbedding edge s).isSmoothEmbedding hrange
    (potentialSphereCoordinates D).contMDiff hy
  change ((mfderiv B.model 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D ∘ B.embedding) y).range).map _ = _
  rw [hplane]
  exact remainingStageFull_complexTangent_map edge s z

end JainFirst.Pairwise.NativeCylindricalFactor
