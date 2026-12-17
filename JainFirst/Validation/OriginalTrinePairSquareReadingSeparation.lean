module

public import JainFirst.Validation.OriginalTrinePairSquareTwoLevels
import JainFirst.Unconditional.NativeLimitUniqueness.Reading
import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore
import JainFirst.Unconditional.NativeInteriorLimitIdentity.QuotientLift
import JainFirst.Unconditional.NativeInteriorLimitIdentity.BodyValues
import JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedEnergy
import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripQuotientClass

/-! The native-labelled broken tag is unique and cannot be an interior
limit.  Work on the original physical sequence, even when two readings
supply different lifts.  No identification of relative class groups. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTrineIndexTwoBreaking
  NativeLimitUniqueness NativeInteriorLimitIdentity
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)
  (i : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators)

local notation "D" => K.family.data K.parameter
local notation "Y" => Floer.StripModuli (nativeLabelChord i) (nativeLabelChord i)

/-- Compare both broken readings on one source lift.  Recover equality
of the complete middle chord before comparing the two quotient fibres. -/
theorem retained_pairSquare_unique
    (s : ℕ → Y) (b d : PairSquare.Broken (nativeLabelChord i))
    (hb : retainedPairSquareBroken K i s b)
    (hd : retainedPairSquareBroken K i s d) : b = d := by
  classical
  obtain ⟨z₁,a₁,b₁,rfl,l₁,r₁,hl₁,hr₁,w,hw,hB⟩ := hb
  obtain ⟨z₂,a₂,b₂,rfl,l₂,r₂,hl₂,hr₂,v,hv,hC⟩ := hd
  have ht (n : ℕ) : ∃ t : ℝ, (v n).val.map = ((w n).val.longitudinalShift t).map := by
    have hRel : (stripTranslation i i).r (v n) (w n) :=
      Quotient.exact ((hv n).trans (hw n).symm)
    obtain ⟨t,h⟩ := hRel
    refine ⟨t,?_⟩
    rw [Strip.longitudinalShift_map]
    apply compactStripMap_ext
    intro x τ
    rw [compactStripShift_finite]
    exact h x τ
  choose t ht' using ht
  have hC' := stripBrokenConverges_source_translation (fun n ↦ (w n).val)
    (fun n ↦ (v n).val) t ht' l₂.val r₂.val hC
  obtain ⟨he,hL,hR⟩ := broken_reading_quotient_unique (trine_compactMassReadback (A := D))
    (fun n ↦ (w n).val) l₁ r₁ l₂ r₂ hB hC'
  subst z₂
  have ha : a₂ = a₁ := Subtype.ext (hl₂.symm.trans ((eq_of_heq hL).trans hl₁))
  have hb' : b₂ = b₁ := Subtype.ext (hr₂.symm.trans ((eq_of_heq hR).trans hr₁))
  subst a₂ b₂
  rfl

/-- Lift an interior limit by shifts of the very representatives witnessing
the broken reading.  Local constancy of the full global class at the lifted
limit gives the total energy on this same sequence. -/
theorem retained_pairSquare_separate
    (A : NativeInterface.RelativeClass nativeLabels)
    (s : ℕ → PairSquare.Fibre (retainedPairSquareIndexTwo K i) (fun q ↦ q.polygonClass) A)
    (b : PairSquare.Broken (nativeLabelChord i))
    (x : PairSquare.Fibre (retainedPairSquareIndexTwo K i) (fun q ↦ q.polygonClass) A)
    (hb : retainedPairSquareBroken K i (fun n ↦ (s n).val) b) :
    ¬ Tendsto s atTop (𝓝 x) := by
  intro h
  obtain ⟨_,_,_,_,l,r,_,_,w,hw,hB⟩ := hb
  obtain ⟨v,hv,_⟩ := x.property.1
  let e : Floer.StripModuli i i ≃ₜ Y := nativeLabelModuliHomeomorph
  have hx : e.symm x.val = stripPoint D i i v :=
    (congrArg e.symm hv.symm).trans (e.symm_apply_apply _)
  have ht : Tendsto (fun n ↦ stripPoint D i i (w n)) atTop (𝓝 (stripPoint D i i v)) := by
    rw [← hx]
    rw [tendsto_subtype_rng] at h
    exact ((e.symm.continuous.tendsto x.val).comp h).congr fun n ↦ (hw n).symm
  obtain ⟨a,ha⟩ := exists_original_shifts_of_native_quotient_tendsto w v ht
  refine not_single_and_broken_readings (trine_compactMassReadback (A := D))
    (fun n ↦ (w n).val) v.val l.val r.val a l.property r.property ?_ ?_ hB
  · intro S _ _
    have hS := oneLevel_real_body_of_compactified_tendsto
      (fun n ↦ (w n).val.longitudinalShift (a n)) v.val ha S
    refine hS.congr (Eventually.of_forall fun n p _ ↦ ?_)
    exact stripMap_source_translation (fun n ↦ (w n).val)
      (fun n ↦ (w n).val.longitudinalShift (a n)) a (fun _ ↦ rfl) n p
  · have ho := isOpen_retained_trine_native_class_subspace
      K.family K.parameter i i v.val.polygonClass
    have hm := (stripPoint_mem_retained_trine_native_class_subspace
      K.family K.parameter i i v.val.polygonClass v).2 rfl
    have hit := ht.eventually_mem (ho.mem_nhds hm)
    refine (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ v.val.energy) atTop (𝓝 v.val.energy)).congr' ?_
    filter_upwards [hit] with n hn
    exact (retained_trine_energy_eq_of_class_eq hε hπ K.family K.parameter (w n).val v.val
      ((stripPoint_mem_retained_trine_native_class_subspace
        K.family K.parameter i i v.val.polygonClass (w n)).1 hn)).symm

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_unique

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_separate
