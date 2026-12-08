module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.BaseLevelGate
public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
import all JainFirst.Pairwise.NativeRestoredStageEnergyAdd

/-! Exact bubbled-chain mass budget on the original empty-stage product
chart family. Use the already selected local relative comparison and
the actual graph area, not a smaller model weight or a fresh chart. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.OrdinaryStageBase
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct
open JainFirst.Pairwise.NativeSelectedStageChain
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ cap : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (P.data ∅)
local notation "C" => mixedStageChord G D ∅
local notation "QType" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- The original graph energy loss is pi times the original product
Fredholm deficit, with the same full original ends as the actual chain. -/
theorem base_real_energy_index_defect
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (Q : ∀ (i o : C) (u : Strip D i o), QType i o u)
    {input output : C} (src : Strip D input output)
    {N : ℕ} (ins outs : Fin (N+1) → C) (v : ∀ j,Strip D (ins j) (outs j))
    (hO : output = outs 0) (hM : ∀ j : Fin N,ins j.castSucc = outs j.succ)
    (hI : ins (Fin.last N) = input) :
    src.energy - (∑ j,(v j).energy) = Real.pi *
      ((((fderiv ℝ (Q input output src).chart.sectionMap (Q input output src).center).index) -
        ∑ j,(fderiv ℝ (Q (ins j) (outs j) (v j)).chart.sectionMap
          (Q (ins j) (outs j) (v j)).center).index : ℤ) : ℝ) := by
  have hi := (retainedProductChoices_relativeIndices_of_originalLocalPacket G φ F aL P
    hPacket hRelative Q).2 input output src N ins outs v hO hM hI
  rw [hi]
  exact energy_sub_eq_pi_mul_closedMaslov G φ src ins outs v hO hM hI
    (baseStage_nondegeneratePair G φ P)

theorem base_original_index_two_real_bubble_mass
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : JainFirst.Pairwise.NativeBaseStageRetained.BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : C) (u : Strip D i o), QType i o u)
    {input output : C} (src : Strip D input output)
    (hSrc : (fderiv ℝ (Q input output src).chart.sectionMap (Q input output src).center).index = 2)
    {N : ℕ} (ins outs : Fin (N+1) → C) (v : ∀ j,Strip D (ins j) (outs j))
    (hO : output = outs 0) (hM : ∀ j : Fin N,ins j.castSucc = outs j.succ)
    (hI : ins (Fin.last N) = input)
    (mass : ℝ) (hMass : src.energy = (∑ j,(v j).energy) + mass) (hCost : 2 * Real.pi ≤ mass) :
    mass = 2 * Real.pi ∧ ∀ j,¬(v j).Nonstationary ∧ (v j).energy = 0 := by
  let index (j : Fin (N+1)) := (fderiv ℝ (Q (ins j) (outs j) (v j)).chart.sectionMap
    (Q (ins j) (outs j) (v j)).center).index
  have hk (j : Fin (N+1)) : 0 ≤ index j := by
    let A := Q (ins j) (outs j) (v j)
    have hi := (retainedProductChoice_fredholm_index G φ F aL P A
      (retainedProductChoice_nativeIndices_of_originalLocalPacket G φ F aL P hPacket hRelative A)).2
    rw [show index j = (fderiv ℝ A.chart.sectionMap A.center).index from rfl,hi]
    apply Finset.sum_nonneg
    intro r _
    rw [ContinuousLinearMap.index_of_surjective _ (A.local_onto r)]
    exact Int.natCast_nonneg _
  have he := base_real_energy_index_defect G φ P hPacket hRelative Q src ins outs v hO hM hI
  rw [hMass,add_sub_cancel_left,hSrc] at he
  change mass = Real.pi * ((2 - ∑ j,index j : ℤ) : ℝ) at he
  have hSum₀ : 0 ≤ ∑ j,index j := Finset.sum_nonneg fun j _ ↦ hk j
  have hSum : (∑ j,index j) = 0 := by
    rw [Int.cast_sub,Int.cast_ofNat] at he
    have hBound : Real.pi * (2:ℝ) ≤ Real.pi * (2 - ((∑ j,index j : ℤ) : ℝ)) :=
      (by simpa only [mul_comm] using hCost : Real.pi * (2:ℝ) ≤ mass).trans_eq he
    have hh := le_of_mul_le_mul_left hBound Real.pi_pos
    have hReal : ((∑ i,index i : ℤ) : ℝ) ≤ 0 := by linarith
    have hInt : (∑ i,index i) ≤ 0 := by exact_mod_cast hReal
    exact le_antisymm hInt hSum₀
  have hZ j : index j = 0 := by
    have hle : index j ≤ ∑ i,index i := Finset.single_le_sum (fun i _ ↦ hk i) (Finset.mem_univ j)
    rw [hSum] at hle
    exact le_antisymm hle (hk j)
  refine ⟨?_,fun j ↦ ?_⟩
  · rw [hSum] at he
    simpa only [sub_zero,Int.cast_ofNat,mul_comm] using he
  · have hn : ¬(v j).Nonstationary := fun h ↦
      ((retained_base_index_positive_and_isolated_of_one G φ P hPacket hCap hδcap
        (v j) h (Q (ins j) (outs j) (v j))).1).ne' (hZ j)
    exact ⟨hn,NativeRestoredStage.stageStrip_energy_eq_zero_of_not_nonstationary G (v j) hn⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.base_real_energy_index_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.base_real_energy_index_defect

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.base_original_index_two_real_bubble_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.base_original_index_two_real_bubble_mass
