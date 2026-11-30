module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily

/-!
# A geometric restriction on the top-to-minimum one-disc slot

Its boundary cannot be carried by a Maslov-two round disc. In
particular a boundary factorization through such a disc would fail
the actual two exterior Morse-ray attachment equations.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.RoundUnary

open FirstUnaryCarrier FirstUnaryStrings MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

/-- Every actual one-disc string with top input and minimum output has
a boundary image outside the image of any Maslov-two round disc. -/
theorem high_single_boundary_not_subset_of_maslovTwo
    (a : RoundUnary.String 3 0 0) (v : TrineDisc) (hμ : trineRelativeMaslov v.val.relClass = 2) :
    ¬ Set.range (a.disc 0).representative.map.val.eval ⊆ Set.range v.val.eval := by
  intro hsub
  let u := (a.disc 0).representative
  have hm : (a.disc 0).eval 0 ∈ (Φ).unstableSet p₀ :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic a.output (Iic_mem_atBot 0))
  rw [unstableSet_minimum, mem_singleton_iff] at hm
  have ht : (a.disc 0).eval 1 ∈ (Φ).stableSet p₃ :=
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Ici a.input (Ici_mem_atTop 0))
  have h0 := (a.disc 0).representative_eval 0
  have h1 := (a.disc 0).representative_eval 1
  obtain ⟨b₀, hb₀⟩ := hsub (show markedEval u 0 ∈ Set.range u.map.val.eval from ⟨u.mark 0, rfl⟩)
  obtain ⟨b₁, hb₁⟩ := hsub (show markedEval u 1 ∈ Set.range u.map.val.eval from ⟨u.mark 1, rfl⟩)
  have hDistinct : b₀ ≠ b₁ := by
    intro he
    have h := (hm.symm.trans h0.symm).trans (hb₀.symm.trans
      ((congrArg v.val.eval he).trans (hb₁.trans (h1.trans (TopUnary.input_start_eq_top ht)))))
    have hi := congrArg trineShearMorseFunction h
    rw [trineShearMorsePoint_value, trineShearMorsePoint_value] at hi
    norm_num at hi
  let w : TwoMarkedDisc v.val.relClass :=
    ⟨v, rfl, ⟨![b₀, b₁], by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hDistinct h).elim | exact (hDistinct h.symm).elim⟩⟩
  have hw₀ : markedEval w 0 = (a.disc 0).eval 0 := hb₀.trans h0
  have hw₁ : markedEval w 1 = (a.disc 0).eval 1 := hb₁.trans h1
  have hout : BackwardEdge trineShearMorseField (markedEval w 0) p₀ := hw₀.symm ▸ a.output
  have hin : ForwardEdge trineShearMorseField (markedEval w 1) p₃ := hw₁.symm ▸ a.input
  have h := FirstUnaryBreaks.marked_eval_limit_le_one w hμ hout 3 hin
  omega

end JainFirst.PaperFaithful.Pearl2.RoundUnary
