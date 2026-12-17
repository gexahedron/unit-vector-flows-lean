module

public import JainFirst.Unconditional.FirstTorusOrder.Coordinate
import all TauCeti.Topology.Category.TopPair
import all JainFirst.Pairwise.NativeGraphDegrees
import all JainFirst.Pairwise.NativeGraphCoefficientTopology

/-! The two vertex projections commute with the local permutation as maps of pairs. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Unconditional.FirstTorusOrder

open JainFirst.Pairwise JainFirst.Pairwise.NativeTrineWeights
  JainFirst.Pairwise.NativeTorusWeights JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.CanonicalDoubleWeights JainFirst.Pairwise.GraphCoefficients

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ


variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ ψ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "orderAt" v:max => (ψ v).trans (φ v).symm

theorem projection_comp (v : V) :
    vertexPairProjection G φ v ≫ permutePair (orderAt v) = vertexPairProjection G ψ v := by
  unfold vertexPairProjection permutePair
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  have h (i : Fin 3) :
      trineSphereProjection i (permute (orderAt v) (vertexProjection G φ v x)) =
        trineSphereProjection i (vertexProjection G ψ v x) := by
    have hc := DFunLike.congr_fun (projection (orderAt v) i) (vertexProjection G φ v x)
    refine hc.trans ?_
    have he := (vertexProjection_coordinate G φ v ((orderAt v) i)).trans
      ((congrArg (fun d : G.Incident v ↦ (ContinuousMap.eval d.val :
        C(Ambient E, UnitSphere))) ((φ v).apply_symm_apply (ψ v i))).trans
        (vertexProjection_coordinate G ψ v i).symm)
    exact DFunLike.congr_fun he x
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem dart_degree (d : Dart E) : vertexDartDegree G φ d = vertexDartDegree G ψ d := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro B
  let v := G.vertex d
  let i := (ψ v).symm ⟨d,rfl⟩
  let X := TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B
  have he : (orderAt v) i = (φ v).symm ⟨d,rfl⟩ := by
    change (φ v).symm (ψ v ((ψ v).symm _)) = _
    rw [Equiv.apply_symm_apply]
  have hc : relative (orderAt v) X =
      TopPair.singularHomologyMap (vertexPairProjection G ψ v) Zₘ 2 B := by
    rw [← projection_comp G φ ψ v,TopPair.singularHomologyMap_comp]
    rfl
  have h := degree_permute (orderAt v) X i
  rw [hc,he] at h
  exact h.symm

theorem same_degrees : vertexDegrees G φ = vertexDegrees G ψ := by
  have h : vertexDartDegree G φ = vertexDartDegree G ψ := funext (dart_degree G φ ψ)
  unfold vertexDegrees
  rw [h]

end JainFirst.Unconditional.FirstTorusOrder
