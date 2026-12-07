module

public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedRegistration
public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
import all JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.NativeInterface.V2.Application

/-!
# Original class addition and the same retained ordinary-stage indices

One caller-supplied product-chart family `Q` is retained at the empty stage.
At every nonempty stage the index is that of the literal `selectedSection`.
The original signed polygon-class addition therefore implies index addition
at every stage, including the base.  No chart, weight, frame or local packet
is selected here.  The base relative law is registered on `Q` itself by the
upstream original-packet theorem.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentIndex

open Floer Floer.V4 NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection
open NativeBaseStage NativeBaseStageRelativeEnergyMaslov
  NativeBaseStageRelativeRetainedPacket NativeSelectedStageChain
  NativeSelectedStageChainFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- The actual index on the caller's unchanged retained charts: the full
derivative at `Q.center` for the base and the selected full derivative for
every nonempty stage.  The definition selects no geometric witness. -/
def retainedIndex
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {stage : Finset E} {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) : ℤ := by
  by_cases hs : stage = ∅
  · subst stage
    exact (fderiv ℝ (Q input output u).chart.sectionMap (Q input output u).center).index
  · exact (selectedSection G φ P hw hs u).linearization.index

/-- The empty-stage readout is the derivative of the identical supplied
product chart at its identical retained centre. -/
theorem retainedIndex_base
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {input output : BaseChord} (u : Strip (P.data ∅) input output) :
    retainedIndex G φ F aL P hw Q u =
      (fderiv ℝ (Q input output u).chart.sectionMap (Q input output u).center).index := by
  unfold retainedIndex
  split
  · rfl
  · rename_i h
    exact (h rfl).elim

/-- The nonempty-stage readout uses exactly the original selected section
at the original positive stage weight. -/
theorem retainedIndex_proper
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) :
    retainedIndex G φ F aL P hw Q u =
      (selectedSection G φ P hw hs u).linearization.index := by
  unfold retainedIndex
  split
  · rename_i h
    exact (hs h).elim
  · rfl

/-- At the base, the original signed class identity annihilates the
source-minus-two-component Maslov defect.  The registered relative law
then gives addition of the FULL original product-derivative indices. -/
theorem base_index_add_of_polygonClass_add
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {input middle output : BaseChord}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (source : Strip (P.data ∅) input output)
    (hClass : source.polygonClass = u.polygonClass + v.polygonClass) :
    (fderiv ℝ (Q input output source).chart.sectionMap (Q input output source).center).index =
      (fderiv ℝ (Q middle output u).chart.sectionMap (Q middle output u).center).index +
        (fderiv ℝ (Q input middle v).chart.sectionMap (Q input middle v).center).index := by
  let inputs : Fin (1 + 1) → BaseChord := Fin.cases middle (fun _ ↦ input)
  let outputs : Fin (1 + 1) → BaseChord := Fin.cases output (fun _ ↦ middle)
  let pieces : ∀ i : Fin (1 + 1), Strip (P.data ∅) (inputs i) (outputs i) :=
    Fin.cases u (fun _ ↦ v)
  have hMatch : ∀ i : Fin 1, inputs i.castSucc = outputs i.succ := by
    intro i
    fin_cases i
    rfl
  have hZero : stageClosedDifference G source inputs outputs pieces rfl hMatch rfl = 0 := by
    apply Subtype.ext
    change mixedStagePairClassMap G ∅ (source.polygonClass - ∑ i, (pieces i).polygonClass) = 0
    rw [Fin.sum_univ_two]
    change mixedStagePairClassMap G ∅
      (source.polygonClass - (u.polygonClass + v.polygonClass)) = 0
    rw [hClass, sub_self, map_zero]
  have hIndex := hQ.relative input output source 1 inputs outputs pieces rfl hMatch rfl
  rw [hZero, map_zero, Fin.sum_univ_two] at hIndex
  change (fderiv ℝ (Q input output source).chart.sectionMap (Q input output source).center).index -
    ((fderiv ℝ (Q middle output u).chart.sectionMap (Q middle output u).center).index +
      (fderiv ℝ (Q input middle v).chart.sectionMap (Q input middle v).center).index) = 0 at hIndex
  exact sub_eq_zero.mp hIndex

/-- Original class addition implies index addition on the SAME retained
charts at every stage.  This includes the empty stage and does not replace
its index by a freshly chosen native model or an isolated-point index. -/
theorem retainedIndex_add_of_polygonClass_add
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)
    (source : Strip (P.data stage) input output)
    (hClass : source.polygonClass = u.polygonClass + v.polygonClass) :
    retainedIndex G φ F aL P hw Q source =
      retainedIndex G φ F aL P hw Q u + retainedIndex G φ F aL P hw Q v := by
  by_cases hs : stage = ∅
  · subst stage
    simp only [retainedIndex_base]
    exact base_index_add_of_polygonClass_add G φ F aL P Q hQ u v source hClass
  · simp only [retainedIndex_proper G φ F aL P hw Q hs]
    let inputs : Fin (1 + 1) → mixedStageChord G (P.data stage) stage :=
      Fin.cases middle (fun _ ↦ input)
    let outputs : Fin (1 + 1) → mixedStageChord G (P.data stage) stage :=
      Fin.cases output (fun _ ↦ middle)
    let pieces : ∀ i : Fin (1 + 1), Strip (P.data stage) (inputs i) (outputs i) :=
      Fin.cases u (fun _ ↦ v)
    have hMatch : ∀ i : Fin 1, inputs i.castSucc = outputs i.succ := by
      intro i
      fin_cases i
      rfl
    have hZero : stageClosedDifference G source inputs outputs pieces rfl hMatch rfl = 0 := by
      apply Subtype.ext
      change mixedStagePairClassMap G stage (source.polygonClass - ∑ i, (pieces i).polygonClass) = 0
      rw [Fin.sum_univ_two]
      change mixedStagePairClassMap G stage
        (source.polygonClass - (u.polygonClass + v.polygonClass)) = 0
      rw [hClass, sub_self, map_zero]
    have hIndex := selectedSection_index_sub_sum_eq_maslov
      G φ P hw hs source inputs outputs pieces rfl hMatch rfl
    rw [hZero, map_zero, Fin.sum_univ_two] at hIndex
    change (selectedSection G φ P hw hs source).linearization.index -
      ((selectedSection G φ P hw hs u).linearization.index +
        (selectedSection G φ P hw hs v).linearization.index) = 0 at hIndex
    exact sub_eq_zero.mp hIndex

/-- The original packet registers the base law on this arbitrary supplied
`Q`; the graph index conclusion requires no separately supplied index law. -/
theorem retainedIndex_add_of_originalLocalPacket
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)
    (source : Strip (P.data stage) input output)
    (hClass : source.polygonClass = u.polygonClass + v.polygonClass) :
    retainedIndex G φ F aL P hw Q source =
      retainedIndex G φ F aL P hw Q u + retainedIndex G φ F aL P hw Q v :=
  retainedIndex_add_of_polygonClass_add G φ F aL P hw Q
    (registerRetainedBaseRelativeEvidence G φ F aL P hPacket hRelative Q) u v source hClass

end JainFirst.Pairwise.NativeOrdinaryCoherentIndex
