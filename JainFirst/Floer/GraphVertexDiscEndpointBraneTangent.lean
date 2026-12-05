module

public import JainFirst.Floer.GraphDiscEndpointTangent
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
public import JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.GraphDiscEndpointBranes
import all JainFirst.Floer.GraphDiscEndpointTangent
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# The original graph-vertex brane tangent under its literal regrouping

The original carrier is the product of the original trine carriers.  Its
embedding is the inverse regrouping of their literal inclusions.  The
manifold chain rule therefore identifies the actual `BraneData.TangentAt`
with that of the finite product, including the original intrinsic points.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Bπ" => graphDiscEndpointPiBrane (fun _ : V ↦ roundTrineEndpointBrane)
local notation "Iπ" => ModelWithCorners.pi fun _ : V ↦ triangleModel
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Ψ" => graphVertexRegroupDiffeomorph G φ
local notation "R" => graphVertexRegroupLinear G φ

/-- Smoothness is obtained from the original Lagrangian trine embedding
in each factor, in its actual intrinsic atlas. -/
theorem graphVertexDiscEndpointFactor_mdifferentiable :
    MDifferentiable roundTrineEndpointBrane.model triangleModel roundTrineEndpointBrane.embedding :=
  fun y ↦ (isLagrangianEmbedding_trineLevel.isImmersion.contMDiff y).mdifferentiableAt (by simp)

/-- The actual graph-vertex tangent agrees with the literal regrouped
product tangent, at every ambient point and every physical velocity. -/
theorem graphVertexDiscEndpointBrane_tangentAt (y : V → TrineProduct)
    (v : TangentSpace Iₛ ((Ψ).symm y)) :
    (graphBranes G φ Floer.V2.Label.vertex).TangentAt ((Ψ).symm y) v ↔
      (Bπ).TangentAt y ((R) v) := by
  let : ChartedSpace (Bπ).chartSpace (V → TrineLevel) := (Bπ).charts
  have hB : MDifferentiable (Bπ).model Iπ (Bπ).embedding := by
    apply mdifferentiable_pi_iff.2
    intro j
    exact graphVertexDiscEndpointFactor_mdifferentiable.comp mdifferentiable_apply
  have hemb : vertexBraneParam G φ = (Ψ).symm ∘ (Bπ).embedding := rfl
  have hD (a : V → TrineLevel) :
      mfderiv (Bπ).model Iₛ (vertexBraneParam G φ) a =
        (R).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (mfderiv (Bπ).model Iπ (Bπ).embedding a) := by
    rw [hemb, mfderiv_comp a ((Ψ).symm.contMDiff.mdifferentiableAt (by simp)) (hB a),
      graphVertexRegroup_symm_mfderiv]
  constructor
  · rintro ⟨a, ha, w, hw, hwv⟩
    change w = v at hwv
    subst w
    have ha' : (Bπ).embedding a = y := by
      apply (Ψ).symm.injective
      exact ha
    obtain ⟨b, hb⟩ := hw
    change mfderiv (Bπ).model Iₛ (vertexBraneParam G φ) a b = v at hb
    rw [hD] at hb
    change (R).symm (mfderiv (Bπ).model Iπ (Bπ).embedding a b) = v at hb
    refine ⟨a, ha', (R) v, ⟨b, ?_⟩, rfl⟩
    exact (R).symm_apply_eq.mp hb
  · rintro ⟨a, ha, w, hw, hwv⟩
    change w = (R) v at hwv
    obtain ⟨b, hb⟩ := hw
    refine ⟨a, congrArg (Ψ).symm ha, v, ⟨b, ?_⟩, rfl⟩
    change mfderiv (Bπ).model Iₛ (vertexBraneParam G φ) a b = v
    rw [hD]
    change (R).symm (mfderiv (Bπ).model Iπ (Bπ).embedding a b) = v
    exact (congrArg (R).symm (hb.trans hwv)).trans ((R).symm_apply_apply v)

end JainFirst.NativeInterface.V2
