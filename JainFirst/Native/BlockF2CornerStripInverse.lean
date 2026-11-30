module

public import JainFirst.Native.BlockF2CompatibleStripInverse
public import JainFirst.Native.BlockF2Branes
public import JainFirst.Native.BlockF2Operator
public import JainFirst.Native.BlockF2Spectral
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockFEnds
import all JainFirst.Native.BlockFTangents
import all JainFirst.Native.SliceCornerChords
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The actual constant-corner model is invertible at small weights

The symplectic form and complex structure are transported by the derivative of
the actual corner chart. Both planes are the tangent images of the block branes.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ENNReal Manifold

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {t : ℝ} (c : Corner t)

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane c) (lowerCornerPlane c))

/-- The actual symplectic form in the chart at a block corner. -/
def cornerSymplecticForm : SymplecticForm CornerCoordinates :=
  (blockNondegenerate.symplecticFormAt c.val).transport (cornerFrame c).toLinearEquiv

private theorem cornerStructure_eq_transport :
    cornerStructure c =
      ((potentialProductStructure (Fin 3)).almostComplexStructureAt c.val).transport
        (cornerFrame c).toLinearEquiv := by
  apply AlmostComplexStructure.toLinearMap_injective
  rfl

/-- The transported chart form is compatible with the limiting structure, and both
actual endpoint planes are Lagrangian for that form. -/
theorem cornerSymplecticForm_compatible_lagrangian (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    (cornerSymplecticForm c).Compatible (cornerStructure c) ∧
      (cornerSymplecticForm c).IsLagrangian (lowerCornerPlane c) ∧
      (cornerSymplecticForm c).IsLagrangian (upperCornerPlane c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cornerStructure_eq_transport]
    exact ((productStructure_compatible (Fin 3)).compatibleAt c.val).transport
      (cornerFrame c).toLinearEquiv
  · change (cornerSymplecticForm c).IsLagrangian
      ((lowerTangent t c.val).map (cornerFrame c).toLinearEquiv.toLinearMap)
    apply SymplecticForm.IsLagrangian.map_transport
    obtain ⟨a, ha⟩ : c.val ∈ range (lowerParam t) :=
      (range_lowerParam t).symm ▸ c.property.1
    have htop : lowerParam t a ∈ trine := ha.symm ▸ c.property.2
    rw [← ha, ← lowerParam_range_eq_tangent ht0 ht a htop]
    exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1
      (lowerParam_lagrangian t).isLagrangianMap a
  · change (cornerSymplecticForm c).IsLagrangian
      ((upperTangent c.val).map (cornerFrame c).toLinearEquiv.toLinearMap)
    apply SymplecticForm.IsLagrangian.map_transport
    obtain ⟨a, ha⟩ : c.val ∈ range upperParam := range_upperParam.symm ▸ c.property.2
    have hbottom : upperParam a ∈ vertexTorus t := ha.symm ▸ c.property.1
    rw [← ha, ← upperParam_range_eq_tangent ht0 ht a hbottom]
    exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1
      upperParam_lagrangian.isLagrangianMap a

/-- The actual corner operator is the raw completed constant principal part. -/
theorem cornerStripDbar_eq_stripConstantPrincipal (δ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    cornerStripDbar c δ p =
      stripConstantPrincipal (cornerStructure c).toLinearMap.toContinuousLinearMap δ planes p := by
  ext1 x
  apply Lp.ext
  exact (cornerStripDbar_ae c δ p x).trans
    (stripConstantPrincipal_ae (cornerStructure c).toLinearMap.toContinuousLinearMap
      δ planes p x).symm

/-- Every actual transverse block corner has a bounded two-sided inverse for
its native weighted `W¹,⁴ → L⁴` operator at sufficiently small two-ended weights. -/
theorem exists_smallWeight_cornerStripDbarFour_isInvertible
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε → (cornerStripDbar c δ 4).IsInvertible := by
  obtain ⟨hcomp, hlow, hup⟩ := cornerSymplecticForm_compatible_lagrangian c ht0 ht
  obtain ⟨ε, hε, hInv⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible
    hcomp hlow hup (corner_planes_isCompl ht0 ht c).disjoint
  exact ⟨ε, hε, fun δ hδ ↦ (cornerStripDbar_eq_stripConstantPrincipal c δ 4).symm ▸ hInv δ hδ⟩

/-- A common open interval of weights works simultaneously at all four block corners. -/
theorem exists_uniform_smallWeight_cornerStripDbarFour_isInvertible
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ ε > (0 : ℝ), ∀ (c : Corner t) (δ : ℝ), |δ| < ε →
      (cornerStripDbar c δ 4).IsInvertible := by
  classical
  let : Finite (Corner t) := Nat.finite_of_card_ne_zero
    (by rw [card_vertex_inter ht0 ht]; norm_num)
  let : Fintype (Corner t) := Fintype.ofFinite _
  choose ε hε hinv using fun p : Corner t ↦ exists_smallWeight_cornerStripDbarFour_isInvertible p ht0 ht
  have hn : (Finset.univ : Finset (Corner t)).Nonempty :=
    ⟨⟨vertexPoint t ht false false, vertexPoint_mem t ht false false⟩, Finset.mem_univ _⟩
  let ε₀ := Finset.univ.inf' hn ε
  have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hn).2 fun p _ ↦ hε p
  refine ⟨ε₀, hε₀, fun p δ hδ ↦ hinv p δ ?_⟩
  exact hδ.trans_le (Finset.inf'_le ε (Finset.mem_univ p))

/-- One admissible positive weight gives both the actual chord spectral data and an
invertible, index-zero native constant operator at every block corner. -/
theorem exists_block_endSpectralRealization_with_cornerInverse
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ gap δ : ℝ, NativeInterface.AdmissibleWeight δ gap ∧
      (∀ x : Chord t, EndSpectralRealization stripData (lowerBrane t) upperBrane
        (fun _ p ↦ p) x gap) ∧
      ∀ p : Corner t, (cornerStripDbar p δ 4).IsInvertible ∧
        (cornerStripDbar p δ 4).IsFredholm ∧ (cornerStripDbar p δ 4).index = 0 := by
  obtain ⟨gap, δ₀, hδ₀, hspec⟩ := exists_block_endSpectralRealization ht0 ht
  obtain ⟨ε, hε, hinv⟩ := exists_uniform_smallWeight_cornerStripDbarFour_isInvertible ht0 ht
  let δ := min δ₀ (ε / 2)
  have hδ : 0 < δ := lt_min hδ₀.1 (half_pos hε)
  refine ⟨gap, δ, ⟨hδ, (min_le_left ..).trans_lt hδ₀.2⟩, hspec, fun p ↦ ?_⟩
  have hinv' : (cornerStripDbar p δ 4).IsInvertible := by
    refine hinv p δ ?_
    rw [abs_of_pos hδ]
    exact (min_le_right ..).trans_lt (half_lt_self hε)
  obtain ⟨hF, hB⟩ := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.1 hinv'
  exact ⟨hinv', hF, ContinuousLinearMap.index_eq_zero_of_bijective _ hB⟩

end JainFirst.Native.Slice.Block
