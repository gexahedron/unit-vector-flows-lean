module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
public import JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-! Indexed real native product domain of the fixed selected lower Clifford
class. The two constant factors and the moving factor are recovered from
the genuine compactly supported smooth boundary-compatible raw jets. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 145000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "T" => (F × F × F)
local notation "E" => (Fin 3 → F)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "R₂" => (fun z ↦ Submodule.prod (Q z) (Q z))
local notation "R₃" => (fun z ↦ Submodule.prod (P z) (R₂ z))
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" R ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) R

/-- Literal ordering of the original lower target model. -/
def roundTorusMovingHemisphereDiscIndexedLinear : E ≃L[ℝ] T :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v 0, v 1, v 2)
      invFun := fun w ↦ ![w.1, w.2.1, w.2.2]
      left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

local notation "e" => roundTorusMovingHemisphereDiscIndexedLinear

theorem roundTorusMovingHemisphereDiscIndexedLinear_apply (v : E) :
    e v = (v 0, v 1, v 2) := by
  unfold roundTorusMovingHemisphereDiscIndexedLinear
  rfl

theorem roundTorusMovingHemisphereDiscIndexedLinear_norm (v : E) :
    ‖e v‖ = ‖v‖ := by
  rw [roundTorusMovingHemisphereDiscIndexedLinear_apply]
  apply le_antisymm
  · exact max_le (norm_le_pi_norm v 0) (max_le (norm_le_pi_norm v 1) (norm_le_pi_norm v 2))
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The true active line in coordinate zero and the two literal constant
lines in coordinates one and two. -/
def roundTorusMovingHemisphereDiscIndexedPlanes (z : ℂ) : Submodule ℝ E :=
  (R₃ z).comap (e).toLinearMap

theorem mem_roundTorusMovingHemisphereDiscIndexedPlanes (z : ℂ) (v : E) :
    v ∈ roundTorusMovingHemisphereDiscIndexedPlanes z ↔
      v 0 ∈ P z ∧ v 1 ∈ Q z ∧ v 2 ∈ Q z := by
  unfold roundTorusMovingHemisphereDiscIndexedPlanes
  change e v ∈ R₃ z ↔ _
  rw [roundTorusMovingHemisphereDiscIndexedLinear_apply]
  rfl

abbrev RoundTorusMovingHemisphereDiscIndexedGraph :=
  W(roundTorusMovingHemisphereDiscIndexedPlanes)

/-- The first arrow genuinely acts on each of the three raw jet slots. -/
def roundTorusMovingHemisphereDiscIndexedTupleEquiv :
    RoundTorusMovingHemisphereDiscIndexedGraph (q := q) ≃L[ℝ] W(R₃) :=
  realCompactDiscJetEquiv e (fun _ _ _ ↦ Iff.rfl)

theorem roundTorusMovingHemisphereDiscIndexedTupleEquiv_val
    (x : RoundTorusMovingHemisphereDiscIndexedGraph (q := q)) :
    (roundTorusMovingHemisphereDiscIndexedTupleEquiv x).val =
      compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val :=
  realCompactDiscJetEquiv_val _ _ x

/-- Actual complete graph decomposition, using the checked closure/span
identity for genuine product generators in each of the two lower factors. -/
def roundTorusMovingHemisphereDiscIndexedDomainEquiv :
    RoundTorusMovingHemisphereDiscIndexedGraph (q := q) ≃L[ℝ] (W(P) × W(Q) × W(Q)) :=
  (roundTorusMovingHemisphereDiscIndexedTupleEquiv.trans
    (roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) P R₂)).trans
    ((ContinuousLinearEquiv.refl ℝ W(P)).prodCongr (roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) Q Q))

/-- The matching exact original-to-tuple Lp equivalence, before splitting. -/
def roundTorusMovingHemisphereDiscIndexedTupleTargetEquiv : Lp E q μ ≃L[ℝ] Lp T q μ :=
  ContinuousLinearEquiv.equivOfInverse ((e).toContinuousLinearMap.compLpL q μ)
    ((e).symm.toContinuousLinearMap.compLpL q μ) (roundDiscEquatorTarget_inverse e)
    (roundDiscEquatorTarget_inverse (e).symm)

/-- The matching actual Lp target decomposition, in the same ordering. -/
def roundTorusMovingHemisphereDiscIndexedTargetEquiv :
    Lp E q μ ≃L[ℝ] (Lp F q μ × Lp F q μ × Lp F q μ) :=
  (roundTorusMovingHemisphereDiscIndexedTupleTargetEquiv.trans
    (roundDiscProductLpEquiv μ)).trans
    ((ContinuousLinearEquiv.refl ℝ (Lp F q μ)).prodCongr (roundDiscProductLpEquiv μ))

end JainFirst.NativeInterface.V2
