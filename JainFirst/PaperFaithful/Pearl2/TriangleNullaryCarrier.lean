module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.Floer.DiscPotential
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier

/-!
# The actual nullary trine carrier

A nullary Maslov-two configuration has one positively indexed disc with
one ordered mark and the actual backward gradient ray. The unstable minimum
forces its evaluation, and complete-flow uniqueness fixes the entire ray.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier

open FirstUnaryCarrier (unstableSet_minimum)
open MorseCarriers Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineShearMorseField_adapted.flow

abbrev OneMarkedDisc (B : IntegralTrineRelativeSecondHomology) :=
  MarkedDisc (L := triangle) triangleProductStructure 1 B

/-- The actual one-marked disc at its Morse output ray. -/
structure Raw (B : IntegralTrineRelativeSecondHomology) where
  disc : OneMarkedDisc B
  output : BackwardEdge trineShearMorseField (disc.map.val.eval (disc.mark 0)) p₀

namespace Raw

variable {B : IntegralTrineRelativeSecondHomology}

/-- The only possible marked evaluation is the genuine minimum. -/
theorem eval_first (u : Raw B) : u.disc.map.val.eval (u.disc.mark 0) = Incidence.axialBasePoint := by
  have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
    isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [unstableSet_minimum, mem_singleton_iff, trineShearMorsePoint_zero] at h
  exact h

/-- The complete backward flow produces the actual half-trajectory with endpoint at the mark. -/
@[expose] def attach (u : OneMarkedDisc B) (h : u.map.val.eval (u.mark 0) = Incidence.axialBasePoint) : Raw B :=
  ⟨u, HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (by
      rw [unstableSet_minimum, mem_singleton_iff, h, trineShearMorsePoint_zero]))⟩

@[expose] def reparametrization (B : IntegralTrineRelativeSecondHomology) : Setoid (Raw B) :=
  (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 1 B).comap Raw.disc

/-- Physical disc equivalence also fixes the full output map of the actual ray. -/
theorem reparametrization_iff (a b : Raw B) :
    reparametrization B a b ↔ a.disc.Reparametrized b.disc ∧ a.output.curve = b.output.curve := by
  change a.disc.Reparametrized b.disc ↔ _
  refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
  exact FirstUnaryCarrier.Raw.ray_curve_eq_of_node_eq (a.eval_first.trans b.eval_first.symm)
    isPreconnected_Iic a.output b.output

theorem maslovTwo_basis (u : Raw B) (hμ : trineRelativeMaslov B = 2) :
    ∃! i : Fin 3, B = trineDiagonalBasis i := by
  obtain ⟨i, h⟩ := triangle_product_maslovTwo_support u.disc.map (u.disc.class_eq.symm ▸ hμ)
  have he := u.disc.class_eq.symm.trans h
  exact ⟨i, he, fun j hj ↦ trineDiagonalBasis.injective (hj.symm.trans he)⟩

end Raw

abbrev ClassFibre (B : IntegralTrineRelativeSecondHomology) := Quotient (Raw.reparametrization B)

abbrev EvalFibre (B : IntegralTrineRelativeSecondHomology) :=
  DiscEvaluationFiber (L := triangle) triangleProductStructure B Incidence.axialBasePoint

/-- Forget only the unique gradient half-ray. Class and the actual source orbit are retained. -/
def classToDisc (B : IntegralTrineRelativeSecondHomology) :
    ClassFibre B → EvalFibre B :=
  Quotient.lift (fun u ↦ ⟨Quotient.mk _ u.disc, u.eval_first⟩)
    (fun _ _ h ↦ Subtype.ext (Quotient.sound h))

/-- The whole actual one-disc nullary quotient is the whole one-marked evaluation fibre. -/
def classEquivDisc (B : IntegralTrineRelativeSecondHomology) : ClassFibre B ≃ EvalFibre B :=
  Equiv.ofBijective (classToDisc B) ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v h
    apply Quotient.sound
    change u.disc.Reparametrized v.disc
    apply @Quotient.exact _ (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 1 B)
    exact congrArg Subtype.val h, by
    rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := Quotient.exists_rep u
    exact ⟨Quotient.mk _ (Raw.attach v hu), Subtype.ext rfl⟩⟩

/-- The actual normalized nullary disc used at the mark-collision node. -/
@[expose] def normalizedRaw (i : Fin 3) : Raw (trineDiagonalBasis i) :=
  Raw.attach (triangleNormalizedDisc i Incidence.axialBasePoint) (by
    rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation])

theorem normalizedRaw_mark (i : Fin 3) :
    (normalizedRaw i).disc.mark 0 = triangleFirstMark :=
  triangleNormalizedDisc_firstMark i Incidence.axialBasePoint

theorem normalizedRaw_map (i : Fin 3) :
    (normalizedRaw i).disc.map = (triangleNormalizedDisc i Incidence.axialBasePoint).map := rfl

theorem normalizedRaw_class (i : Fin 3) :
    (normalizedRaw i).disc.map.val.relClass = trineDiagonalBasis i :=
  (normalizedRaw i).disc.class_eq

/-- Actual normalized point in each of the three positive diagonal classes. -/
abbrev Fibre := Σ i : Fin 3, ClassFibre (trineDiagonalBasis i)

abbrev AllMaslovTwoFibre := Σ B : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2},
  ClassFibre B.val

def allMaslovTwoEquivEval : AllMaslovTwoFibre ≃ TriangleEvaluationFibre Incidence.axialBasePoint :=
  Equiv.sigmaCongrRight fun B ↦ classEquivDisc B.val

/-- The geometric nullary carrier has one actual element in each diagonal class. -/
def fibreEquivIndex : Fibre ≃ Fin 3 := by
  let (i : Fin 3) := triangleClassFibreUnique i Incidence.axialBasePoint
  exact (Equiv.sigmaCongrRight (fun i ↦ classEquivDisc (trineDiagonalBasis i))).trans
    (Equiv.sigmaUnique (Fin 3) _)

theorem card_fibre : Nat.card Fibre = 3 := (Nat.card_congr fibreEquivIndex).trans (by simp)

theorem card_allMaslovTwo : Nat.card AllMaslovTwoFibre = 3 :=
  (Nat.card_congr (allMaslovTwoEquivEval.trans (triangleEvaluationFibreEquiv _))).trans (by simp)

end JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier
