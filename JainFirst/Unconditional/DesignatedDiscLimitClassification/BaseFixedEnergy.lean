module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseIndexMass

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
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ cap : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (P.data ∅)
local notation "C" => mixedStageChord G D ∅
local notation "QType" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- Equal actual original retained product indices of two strips in
one original chord pair imply equal physical energy. A singleton
actual comparison chain suffices, with no change of chart or weight. -/
theorem base_fixed_actual_index_energy_eq
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (Q : ∀ (i o : C) (u : Strip D i o), QType i o u)
    {input output : C} (u v : Strip D input output)
    (hIndex : (fderiv ℝ (Q input output u).chart.sectionMap (Q input output u).center).index =
      (fderiv ℝ (Q input output v).chart.sectionMap (Q input output v).center).index) :
    u.energy = v.energy := by
  have h := base_real_energy_index_defect G φ P hPacket hRelative Q u
    (N := 0) (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ v)
    rfl (fun j ↦ j.elim0) rfl
  rw [Fin.sum_univ_one,Fin.sum_univ_one,hIndex,sub_self,Int.cast_zero,mul_zero] at h
  exact sub_eq_zero.1 h

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.base_fixed_actual_index_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.base_fixed_actual_index_energy_eq
