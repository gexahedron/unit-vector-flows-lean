module

public import JainFirst.J0TriangleDiscCompactness
public import JainFirst.Floer.TriangleDiscCounts
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.StableExtraction3ClosedExtraction
import all JainFirst.StableExtraction2Minimal
import all JainFirst.HigherJetDiscBounds
import all JainFirst.TrineLagrangian
import TauCeti.Geometry.Manifold.Immersion.Differential

/-! The trine's minimal disc and sphere thresholds give actual smooth
unbubbled compactness as tame structures converge to the product structure. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

section TameLimit

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

private theorem minimal_tameDisc_limit
    (hL : hform.IsLagrangianEmbedding I' j) (hclosed : form.IsClosed)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hconv : StructuresConverge J J₀) {A : ℝ} (hA : 0 < A) {L : Set M} (hRange : range j = L)
    (hdisc : ∀ v : HolomorphicDisc I L J₀, v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J₀, (∃ x y, v.val x ≠ v.val y) → A < v.area form)
    (u : (n : ℕ) → HolomorphicDisc I L (J n)) (hu : ∀ n, (u n).val.area form = A) :
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc I L J₀), StrictMono σ ∧ v.val.area form = A ∧
      DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val ∧
      ∀ᶠ n in atTop, (u (σ n)).val.relClass = v.val.relClass := by
  subst L
  obtain ⟨d, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he' := he.isImmersion_of_injective_mfderiv (by simp) hinj
  obtain ⟨σ, ρ, v, Z, hσ, hnc, _, hval, hder⟩ := StableExtraction.exists_disc_C1_component_of_isClosed
    hemb.isEmbedding he' hclosed hL hJ hJ₀ hconv hA hdisc hsphere u hu
  obtain ⟨v', hvA, hwhole, hclass⟩ := StableExtraction.exists_single_disc_stable_data_of_embedded_C1_limit
    hemb.isEmbedding he' hL hJ hJ₀ hconv hdisc u hu hσ ρ v Z hnc hval hder
  have hconv' : StructuresConverge (J ∘ σ) J₀ := by
    intro x S hS hsrc k U hU
    exact hσ.tendsto_atTop.eventually (hconv x S hS hsrc k U hU)
  exact ⟨σ, v', hσ, hvA, ⟨ρ, hwhole,
    higher_convergence_of_reparametrized_holomorphic_discs hemb.isEmbedding he' hL hJ₀ hconv'
      (fun n ↦ u (σ n)) v' ρ hwhole⟩, hclass⟩

end TameLimit

private theorem triangleDisc_area_maslov (u : Disc triangleModel triangle) :
    u.area trineProductForm = Real.pi * (trineRelativeMaslov u.relClass : ℝ) :=
  (j0R4_triangleDisc_area_eq_relativeArea u).trans (trineRelativeArea_eq_pi_mul_maslov _)

/-- For an actual Maslov-two sequence the whole reparametrized closed
disc has a smooth product-holomorphic limit. Its integral class is eventually fixed. -/
theorem triangle_maslovTwo_limit_of_tame
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J n))
    (hu : ∀ n, trineRelativeMaslov (u n).val.relClass = 2) :
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc triangleModel triangle triangleProductStructure),
      StrictMono σ ∧ trineRelativeMaslov v.val.relClass = 2 ∧
      DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val ∧
      ∀ᶠ n in atTop, (u (σ n)).val.relClass = v.val.relClass := by
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    simp [triangle]
  have harea (n : ℕ) : (u n).val.area trineProductForm = 2 * Real.pi := by
    rw [triangleDisc_area_maslov, hu n, Int.cast_ofNat, mul_comm]
  obtain ⟨σ, v, hσ, hvA, hlim, hclass⟩ := minimal_tameDisc_limit isLagrangianEmbedding_trineLevel
    isSymplectic_trineProductForm.isClosed hJ triangleProductStructure_tames hconv
    (by positivity : 0 < 2 * Real.pi) hrange triangleProduct_two_pi_le_disc_area
    triangleProduct_two_pi_lt_sphere_area u harea
  have hvμ : trineRelativeMaslov v.val.relClass = 2 := by
    obtain ⟨n, hn⟩ := hclass.exists
    rw [← hn, hu]
  exact ⟨σ, v, hσ, hvμ, hlim, hclass⟩

/-- The existing nearby-support theorem now has its actual compactness
premise on this trine, for the literal compatible structures in its statement. -/
theorem triangleMaslovTwoCompactness : TriangleMaslovTwoCompactness := by
  unfold TriangleMaslovTwoCompactness
  intro J hJ hlim
  exact triangle_maslovTwo_limit_of_tame J (fun n ↦ (hJ n).tames) hlim

theorem triangle_maslovTwo_support_near_product
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Compatible (J n)) (hlim : StructuresConverge J triangleProductStructure) :
    ∀ᶠ n in atTop, ∀ u : HolomorphicDisc triangleModel triangle (J n),
      trineRelativeMaslov u.val.relClass = 2 → ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i :=
  triangle_maslovTwo_support_eventually triangleMaslovTwoCompactness J hJ hlim

end JainFirst.Floer
