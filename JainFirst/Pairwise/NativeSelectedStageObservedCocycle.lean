module

public import JainFirst.Pairwise.NativeSelectedStageObservedOverlap
public import JainFirst.Imports.PaperLib.TransitionCocycle

/-! Exact smooth cocycles on the actual observed native quotient charts.
No abstract gluing result chooses or replaces a physical representative. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open Floer Floer.V4 NativeInterface.V2 Analysis Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance observedCocycleExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {a b c : Dart E → Vec3} {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
  {i o : mixedStageChord G A s} {u v w : Strip A i o} {δ : ℝ}
  {C₁ : CompletedPhysicalSection G φ a u δ} {C₂ : CompletedPhysicalSection G φ b v δ}
  {C₃ : CompletedPhysicalSection G φ c w δ}
  {q₁ q₂ q₃ : Floer.StripModuli i o}

/-- On three supplied charts for the same actual moduli space at the
same weight, the composition is smooth and agrees with the direct
transition exactly on the triple overlap. -/
theorem observedNativeQuotient_smooth_cocycle
    (S : ObservedNativeQuotient (X := X) C₁ q₁)
    (T : ObservedNativeQuotient (X := Y) C₂ q₂)
    (U : ObservedNativeQuotient (X := Z) C₃ q₃) :
    let ST := S.chart.symm.trans T.chart
    let TU := T.chart.symm.trans U.chart
    let SU := S.chart.symm.trans U.chart
    (ST.trans TU).source = SU.source ∩ S.chart.symm ⁻¹' T.chart.source ∧
    ContDiffOn ℝ ∞ (fun x ↦ TU (ST x)) (ST.trans TU).source ∧
    EqOn (fun x ↦ TU (ST x)) SU (ST.trans TU).source := by
  dsimp only
  constructor
  · exact JainFirst.PaperLib.transition_source S.chart T.chart U.chart
  constructor
  · exact (contDiffOn_observedNativeQuotient_transition G φ T U).comp
      ((contDiffOn_observedNativeQuotient_transition G φ S T).mono fun _ h ↦ h.1)
      (fun _ h ↦ h.2)
  · intro x hx
    change U.chart (T.chart.symm (T.chart (S.chart.symm x))) =
      U.chart (S.chart.symm x)
    have hMid : S.chart.symm x ∈ T.chart.source := hx.1.2
    exact congrArg U.chart (T.chart.left_inv hMid)

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.observedNativeQuotient_smooth_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.observedNativeQuotient_smooth_cocycle
