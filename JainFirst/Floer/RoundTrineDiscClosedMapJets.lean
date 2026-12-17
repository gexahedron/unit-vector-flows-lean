module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.PaperFaithful.Pearl2.DiscJetsInSmoothChart
public import JainFirst.HigherJetDiscBounds
import JainFirst.J0TriangleTameness
import TauCeti.Geometry.Manifold.Immersion.Differential
import all JainFirst.Floer.Disc
import all JainFirst.StableExtractionReparametrize

/-!
# Ordinary closed-map topology controls actual round disc graph coordinates

For the fixed round structure, compact-open convergence of actual
parametrized holomorphic discs controls all closed-source affine jets
whenever the limit is in the rotated physical chart. This allows the
known continuous section of the actual marked quotient to enter the
strong graph chart, without a smooth source-composition assertion.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 2800000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private theorem roundTrineRange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
  ext x
  simp [triangle]

private def roundTrineDiscInRange (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    HolomorphicDisc triangleModel (range (Subtype.val : TrineLevel → TrineProduct)) triangleProductStructure :=
  ⟨⟨u.val.toFun, u.val.smooth, by rw [roundTrineRange]; exact u.val.boundary⟩, u.property⟩

/-- All affine jets of actual uniformly converging round discs converge in
the same physical target chart whose source contains the entire limit. -/
theorem tendsto_roundTrineAffineJets_of_closedMap (i : Fin 3) (g : TriangleRotationGroup)
    (u : ℕ → HolomorphicDisc triangleModel triangle triangleProductStructure)
    (v : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hval : Tendsto (fun n ↦ (u n).val.closedMap) atTop (𝓝 v.val.closedMap))
    (hv : MapsTo v.val closedDisc (trineRotatedAffineChart i g).source) :
    (∀ᶠ n in atTop, MapsTo (u n).val closedDisc (trineRotatedAffineChart i g).source) ∧
    ∀ k, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (trineRotatedAffineChart i g ∘ (u n).val) closedDisc)
      (iteratedFDerivWithin ℝ k (trineRotatedAffineChart i g ∘ v.val) closedDisc) atTop closedDisc := by
  have hU : TendstoUniformlyOn (fun n ↦ (u n).val) v.val atTop closedDisc := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hval ε hε] with n hn z hz
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := (u n).val.closedMap) (g := v.val.closedMap) ⟨z, hz⟩).trans_lt hn
  obtain ⟨d, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact
    (I := triangleModel) (M := TrineProduct)
  have he' := he.isImmersion_of_injective_mfderiv (by simp) hinj
  have hJ : StructuresConverge (fun _ : ℕ ↦ triangleProductStructure) triangleProductStructure := by
    intro x S hS hT k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  have hhigh := higher_convergence_of_reparametrized_holomorphic_discs
    hemb.isEmbedding he' isLagrangianEmbedding_trineLevel triangleProductStructure_tames hJ
    (fun n ↦ roundTrineDiscInRange (u n)) (roundTrineDiscInRange v)
    (fun _ ↦ DiscAutomorphism.refl) hU
  have hD : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos
  exact discJets_tendstoUniformlyOn_inSmoothChart (trineRotatedAffineChart i g)
    (isCompact_closedBall _ _) hD (fun n ↦ (u n).val.smooth) v.val.smooth hv hU hhigh

end JainFirst.PaperFaithful.Pearl2
