module

public import JainFirst.Pairwise.NativeBaseStageSectionRealized
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact finite-vertex index assembly for the original base product section.
This is an additive analytic constituent of the base relative-index action,
not its source-minus-chain Maslov identification. No weight is changed. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The kernel of the finite coordinatewise operator is the product of its
actual kernels. This is a linear equivalence, not an equality of dimensions
assumed for the product operator. -/
def piMapKernelEquiv {ι : Type} [Fintype ι]
    {X Y : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (L : ∀ i, X i →L[ℝ] Y i) :
    (ContinuousLinearMap.piMap L).ker ≃ₗ[ℝ] (∀ i, (L i).ker) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i ↦ (x i).val, funext fun i ↦ (x i).property⟩
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := by rfl
  map_smul' c x := by rfl

/-- The index of a coordinatewise onto operator is the sum of the actual
local indices, with only the local kernels required finite-dimensional. -/
theorem index_piMap_of_surjective {ι : Type} [Fintype ι]
    {X Y : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (L : ∀ i, X i →L[ℝ] Y i) (hL : ∀ i, Surjective (L i))
    (hFinite : ∀ i, FiniteDimensional ℝ (L i).ker) :
    (ContinuousLinearMap.piMap L).index = ∑ i, (L i).index := by
  classical
  have : ∀ i, FiniteDimensional ℝ (L i).ker := hFinite
  have hOnto : Surjective (ContinuousLinearMap.piMap L) := by
    intro y
    choose x hx using fun i ↦ hL i (y i)
    exact ⟨x, funext hx⟩
  rw [ContinuousLinearMap.index_of_surjective _ hOnto,
    (piMapKernelEquiv L).finrank_eq, Module.finrank_pi_fintype]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ (ContinuousLinearMap.index_of_surjective (L i) (hL i)).symm

open Floer GraphCoefficients NativeInterface.V2 Pairwise.OrdinaryStageBase Pairwise.TrineAmbient

local instance exponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => (U₂ × (U₂ × U₂))

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The normalized source and residual identifications do not alter the
index. Hence the exact original weighted product derivative has the sum of
the given local section indices at the same analysis weight. -/
theorem baseStripNormalizedDerivative_index
    (L : ∀ v, StripW1p δ (P v) p →L[ℝ] StripLp (E := Z) p)
    (hL : ∀ v, Surjective (L v))
    (hFinite : ∀ v, FiniteDimensional ℝ (L v).ker) :
    (baseStripNormalizedDerivative G φ r hr δ P p L).index = ∑ v, (L v).index := by
  unfold baseStripNormalizedDerivative
  rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
  exact index_piMap_of_surjective L hL hFinite



/-- The full source-minus-finite-profile index deficit in the original
weighted graph carriers is the sum of its vertex deficits. Every profile
may carry its own trace planes and original product radius; δ is common.
This provides the analytic product step without assuming Maslov additivity. -/
theorem baseStripNormalizedDerivative_index_defect
    {ι : Type} [Fintype ι]
    (L : ∀ v, StripW1p δ (P v) p →L[ℝ] StripLp (E := Z) p)
    (hL : ∀ v, Surjective (L v))
    (hFinite : ∀ v, FiniteDimensional ℝ (L v).ker)
    (profileRadius : ι → V → ℝ)
    (profilePositive : ∀ i v, 0 < profileRadius i v)
    (profilePlanes : ι → V → Bool → ℝ → Submodule ℝ Z)
    (profile : ∀ i v, StripW1p δ (profilePlanes i v) p →L[ℝ] StripLp (E := Z) p)
    (hProfileOnto : ∀ i v, Surjective (profile i v))
    (hProfileFinite : ∀ i v, FiniteDimensional ℝ (profile i v).ker) :
    (baseStripNormalizedDerivative G φ r hr δ P p L).index -
      ∑ i, (baseStripNormalizedDerivative G φ (profileRadius i) (profilePositive i)
        δ (profilePlanes i) p (profile i)).index =
      ∑ v, ((L v).index - ∑ i, (profile i v).index) := by
  rw [baseStripNormalizedDerivative_index G φ r hr δ P p L hL hFinite]
  simp_rw [baseStripNormalizedDerivative_index G φ _ _ δ _ p _
    (hProfileOnto _) (hProfileFinite _)]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]

open Pairwise.NativeBaseStage

/-- The derivative of the literal realized base product chart has the sum
of the exact chosen local derivatives. The centre is the inverse of the
same normalized source equivalence used to construct that chart. -/
theorem baseProductSectionChart_index
    (datum : V → StripData trineProductForm)
    (input output : ∀ v, HamiltonianChord (datum v) TrineAmbient.globalTrine
      TrineAmbient.globalEquators)
    (c : ∀ v, StripSectionChart (datum v) (input v) (output v) 4 δ)
    (center : ∀ v, StripW1p δ (c v).planes 4)
    (hFD : ∀ v, HasFDerivAt (c v).sectionMap
      (fderiv ℝ (c v).sectionMap (center v)) (center v))
    (hL : ∀ v, Surjective (fderiv ℝ (c v).sectionMap (center v)))
    (hFinite : ∀ v, FiniteDimensional ℝ
      (fderiv ℝ (c v).sectionMap (center v)).ker)
    (i o : HamiltonianChord (vertexProductStripData G φ datum)
      G.vertexConstraint (edgeStage (∅ : Finset E))) :
    (fderiv ℝ (baseProductSectionChart G φ δ datum input output c r hr i o).sectionMap
      ((baseStripNormalizedSource G φ r hr δ (fun v ↦ (c v).planes) 4).symm center)).index =
      ∑ v, (fderiv ℝ (c v).sectionMap (center v)).index := by
  let planes := fun v ↦ (c v).planes
  let source := baseStripNormalizedSource G φ r hr δ planes 4
  let x := source.symm center
  have hx : source x = center := source.apply_symm_apply center
  have hD : HasFDerivAt
      (baseProductSectionChart G φ δ datum input output c r hr i o).sectionMap
      (baseStripNormalizedDerivative G φ r hr δ planes 4
        (fun v ↦ fderiv ℝ (c v).sectionMap (center v))) x := by
    apply baseStripNormalizedSection_hasFDerivAt
    intro v
    change HasFDerivAt (c v).sectionMap
      (fderiv ℝ (c v).sectionMap (center v)) (source x v)
    rw [hx]
    exact hFD v
  rw [hD.fderiv]
  exact baseStripNormalizedDerivative_index G φ r hr δ planes 4 _ hL hFinite

end JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.piMapKernelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.piMapKernelEquiv

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.index_piMap_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.index_piMap_of_surjective

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.baseStripNormalizedDerivative_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.baseStripNormalizedDerivative_index


/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.baseProductSectionChart_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.baseProductSectionChart_index


/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.baseStripNormalizedDerivative_index_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment.baseStripNormalizedDerivative_index_defect
