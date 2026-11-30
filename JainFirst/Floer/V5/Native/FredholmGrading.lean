module

public import JainFirst.CornerCapDeterminantParity
public import JainFirst.ChordCapDiscGrading
import all JainFirst.PolygonFredholmCapping
import all JainFirst.DiscSobolev
import all JainFirst.DiscSplit

/-!
# Transverse-corner cap degrees with the determinant return retained

The output cap is dual to an input cap. A compact comparison with the existing split
disc operator computes the entire cap index, including the output rank correction.
That rank cancels the rank in disc Riemann--Roch. What remains in the quotient parity
is the input-minus-output degree, the actual determinant frame parity, the number of
domain parameters, and the gauge dimension.

Consequently the desired operation degree is equivalent to an explicit frame and
dimension balance. Normalized determinant closure is not assumed. In particular, it
cannot be silently inferred from positive corner rotations or from transverse ends.
The bounded cap comparisons and the actual geometric degree normalization remain
application hypotheses; this module makes no arbitrary grading assignment geometric.
-/

public noncomputable section

open Module TauCeti
open scoped BigOperators ENNReal NNReal unitInterval

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  {hp : 2 < p} {m : ℕ} {B F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded dual cap comparisons compute the quotient parity with its honest frame term.
Neither Fredholmness nor an integer index for the cap is an input. -/
theorem quotientIndex_mod_two_of_dual_split_frame
    (C : PolygonFredholm.CappingData hp m B F) (D : B →L[ℝ] F)
    (hC : C.CompactComparison) (hD : C.RealizesLinearization D)
    {r n : ℕ} (input : Fin n → Fin r → ℤ) (output : Fin r → ℤ)
    (hrank : C.rank = r)
    (e : C.capSource ≃L[ℝ] DiscSobolev.boundarySubmodule hp id
      (DiscSobolev.splitRotatingPlanes (ChordCap.polygonCapTwist input output)))
    (f : C.capTarget ≃L[ℝ] DiscSobolev.DiscLp ((Fin (n + 1) × Fin r) → ℂ) p)
    (hcap : IsCompactOperator (f.toContinuousLinearMap.comp C.capOperator -
      (DiscSobolev.splitBoundaryDbarL hp (ChordCap.polygonCapTwist input output)).comp
        e.toContinuousLinearMap))
    {L₀ : Submodule ℝ (Fin C.rank → ℂ)}
    (A : I → (Fin C.rank → ℂ) ≃L[ℂ] (Fin C.rank → ℂ))
    (hA : Continuous fun t ↦ (A t : (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ)))
    (hplanes : ∀ t, C.boundaryLoop t =
      L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) (gauge : ℤ) :
    D.IsFredholm ∧ ((D.index - gauge : ℤ) : ZMod 2) =
      (∑ j, ChordCap.splitCapDegree (input j)) - ChordCap.splitCapDegree output +
        CornerCap.frameParity A + (m : ZMod 2) - (gauge : ZMod 2) := by
  obtain ⟨hfred, hi⟩ := C.index_mod_two_of_frame D hC hD A hA hplanes
  have hcapIndex := (ChordCap.index_mod_two_of_split_comparison hp
    C.capOperator (ChordCap.polygonCapTwist input output) e f hcap).2
  rw [ChordCap.splitCapDegree_polygonCapTwist, Fintype.card_fin] at hcapIndex
  refine ⟨hfred, ?_⟩
  have hr : (C.rank : ZMod 2) = (r : ZMod 2) := congrArg Nat.cast hrank
  rw [Int.cast_sub, hi, hcapIndex, hr]
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  have htwo : (2 : ZMod 2) = 0 := by decide
  linear_combination (r : ZMod 2) * htwo

/-- The operation-degree formula is equivalent to the frame and dimension balance.
This equivalence detects the correction which a closed-determinant assumption would hide. -/
theorem operationParity_iff_frame_balance
    {q a b ε : ZMod 2} {m n : ℕ} {gauge : ℤ}
    (hindex : q = a - b + ε + (m : ZMod 2) - (gauge : ZMod 2)) :
    (q = a - b + 2 - (n : ZMod 2)) ↔
      ε + (m : ZMod 2) - (gauge : ZMod 2) = 2 - (n : ZMod 2) := by
  rw [hindex]
  constructor <;> intro h <;> linear_combination h

/-- For one disc with all boundary markings and its three automorphisms, the dimension
balance reduces exactly to vanishing of the determinant return parity. -/
theorem disc_frame_balance_iff {n : ℕ} (ε : ZMod 2) :
    (ε + ((n + 1 : ℕ) : ZMod 2) - (3 : ZMod 2) = 2 - (n : ZMod 2)) ↔ ε = 0 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  push_cast
  constructor <;> intro h
  · linear_combination h - (n : ZMod 2) * htwo + 2 * htwo
  · rw [h]
    linear_combination (n : ZMod 2) * htwo - 2 * htwo

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A supplied totally real loop always has a determinant frame computing its parity.
Frame existence adds no hypothesis once the actual capped loop has been constructed. -/
theorem exists_determinant_frame (Λ : TotallyRealLoop W) :
    ∃ (L₀ : Submodule ℝ W) (A : I → W ≃L[ℂ] W),
      Continuous (fun t ↦ (A t : W →L[ℂ] W)) ∧
      (∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
      (Λ.maslovIndex : ZMod 2) = CornerCap.frameParity A := by
  obtain ⟨L₀, _, A, hA, hplanes⟩ := Λ.exists_frame
  exact ⟨L₀, A, hA, hplanes,
    CornerCap.maslovIndex_mod_two_eq_frameParity Λ A hA hplanes⟩

end JainFirst.Floer.V5.Native
