module

public import JainFirst.Unconditional.FixedContinuationChain.CompactChain
public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation
public import JainFirst.Unconditional.ContinuationChordMatching.Compact
public import JainFirst.Floer.FixedTransitionLimit
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
import all JainFirst.Floer.FixedHamiltonianContinuation
import all JainFirst.Unconditional.ContinuationChordEnds.Families
import all JainFirst.Floer.StripClassCore
import all JainFirst.SquareThomWinding
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Unconditional.FixedContinuationEnergy.SignedClass
import all JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection

public import JainFirst.Unconditional.CompactChainMaps.Closed
public import JainFirst.Unconditional.MovingChainMaps.Budget
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
import all JainFirst.Validation.OriginalCompactFixedMatchedEnergy
/-! Signed area and even winding force index one and energy exhaustion on the original compact member. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open Bundle
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.StripCompactness
open JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationCollaredClass
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable

open scoped TauCeti.ComplexManifold

set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4096

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)
local notation "Form" => sphereProductForm (Dart E)
local notation "hForm" => sphereProductForm_isSymplectic (Dart E)
local notation "Model" => sphereProductModel (Dart E)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

local instance ccCompactEnergyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)) {Pm Pp : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pm Pp) (p : HilbertParameters) (δ : ℝ)

local notation "Labels" => stripLabels low.support high.support
local notation "EndData" => (fun d : Bool ↦ if d then Pp else Pm)

theorem compact_one_energy [Nonempty (Dart E)] [SimplyConnectedSpace Target]
    (hl : low.Valid (hForm).isNondegenerate) (hh : high.Valid (hForm).isNondegenerate)
    (hL : Calibrated low) (hH : Calibrated high)
    (el : EvenWinding low) (er : EvenWinding high)
    {L₀ L₁ : Set Target} (h₀ : low.support = L₀) (h₁ : high.support = L₁)
    (hjN : EndpointEndJets Pm L₀ L₁ δ)
    (hjP : EndpointEndJets Pp L₀ L₁ δ)
    {input : HamiltonianChord Pp L₀ L₁}
    {output : HamiltonianChord Pm L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data p) (fun _ ↦ L₀)
      (fun _ ↦ L₁) input.val output.val)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {Fam : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement Fam} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → Target}
    (C : MatchedLevelChain EndData (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set Target)) u S δc δe B χ Zc vc)
    (hm : C.Matched)
    (hsrc : ∀ n, AtIndex (Z := Z) (family := F.family) (a := p) low high δ (u n) 1)
    (k : Fin (N+1) → ℤ)
    (hn : ∀ i, 0 ≤ k i)
    (hcentral : AtIndex (Z := Z) (family := F.family) (a := p)
      low high δ C.central.strip (k S.zeroIndex))
    (hauto : ∀ i (hi : i ≠ S.zeroIndex), AutonomousAt low high δ (C.level ⟨i,hi⟩).strip (k i)) :
    (∑ i, k i) = 1 ∧ Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 (∑ i, levelEnergy C i)) := by
  subst L₀
  subst L₁
  obtain ⟨A,hA,hCal⟩ := pair_calibration low high (input.val chordStart) hl hh hL hH
  let edgeKey := fun d : Bool ↦ endKey (EndData d)
  let price := fun x : Bool × C(ChordInterval,Target) ↦ cost A (EndData x.1) x.2
  let tag := fun (d : Bool) (x : C(ChordInterval,Target)) ↦ (d,x)
  let src := fun n : ℕ ↦ signedSquareClass Labels false true (u (S.subsequence n)).map
    (u (S.subsequence n)).atLower (u (S.subsequence n)).atUpper
  let blocks := fun i : Fin (N+1) ↦ if hi : i = S.zeroIndex then
      signedSquareClass Labels false true C.central.strip.map C.central.strip.atLower
        C.central.strip.atUpper
    else
      signedSquareClass Labels false true (C.level ⟨i,hi⟩).strip.map
        (C.level ⟨i,hi⟩).strip.atLower (C.level ⟨i,hi⟩).strip.atUpper
  let pen := fun f : C(Square,Target) ↦ -curvatureTerm (F.family.data p) f
  have fixed {i : HamiltonianChord Pp low.support high.support}
      {o : HamiltonianChord Pm low.support high.support}
      (w : ContinuationStrip (F.family.data p) (fun _ ↦ low.support) (fun _ ↦ high.support)
        i.val o.val) :
      w.energy = A (signedSquareClass Labels false true w.map w.atLower w.atUpper) +
        cost A Pp i.val - cost A Pm o.val + pen w.map :=
    balance hA (Pm := Pm) (Pp := Pp) (i := i) (o := o) (F.family.cylindricalEnds p) w
      (fullEndJets_of_endpointSuppliers (sm := 0) (sp := 1) (input := i) (output := o)
        hjN hjP (F.family.exact_negative p) (F.family.exact_positive p)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) w)
  have hdiff (m : ℕ) : A (src m - ∑ i, blocks i) = Real.pi * ((1 - ∑ i, k i : ℤ) : ℝ) ∧
      Even (1 - ∑ i, k i) := by
    have hu : FixedLevel (Z := Z) low high F.family p δ (L₀ := low.support)
        (L₁ := high.support) rfl rfl (edgeKey false output.val) (edgeKey true input.val)
        (src m) 1 :=
      ⟨input,output,u (S.subsequence m),hsrc _,rfl,rfl,rfl⟩
    have hw : FixedLevel (Z := Z) low high F.family p δ (L₀ := low.support)
        (L₁ := high.support) rfl rfl (left C edgeKey S.zeroIndex) (right C edgeKey S.zeroIndex)
        (blocks S.zeroIndex) (k S.zeroIndex) := by
      rw [left_center, right_center]
      simp only [blocks, dite_eq_left rfl]
      exact ⟨C.central.inChord,C.central.outChord,C.central.strip,hcentral,rfl,rfl,rfl⟩
    have hv (i : Fin (N+1)) (hi : i ≠ S.zeroIndex) :
        AutonomousLevel low high δ (L₀ := low.support) (L₁ := high.support) rfl rfl
          (if i < S.zeroIndex then Pm else Pp) (left C edgeKey i) (right C edgeKey i)
          (blocks i) (k i) := by
      rw [left_end C edgeKey i hi, right_end C edgeKey i hi]
      simp only [blocks, dite_eq_right hi]
      have hp : (if i < S.zeroIndex then Pm else Pp) = EndData (C.level ⟨i,hi⟩).sign := by
        rw [C.level_sign]
        change _ = (if decide (S.zeroIndex < i) then Pp else Pm)
        rcases lt_or_gt_of_ne hi with ht | ht
        · simp [ht, not_lt.mpr ht.le]
        · simp [ht, not_lt.mpr ht.le]
      rw [hp]
      exact ⟨(C.level ⟨i,hi⟩).inChord,(C.level ⟨i,hi⟩).outChord,
        (C.level ⟨i,hi⟩).strip,hauto i hi,rfl,rfl,rfl⟩
    obtain ⟨z,hz,_,hidx⟩ := compact_fixed_chain (Z := Z) low high hl hh F.family p δ
      (L₀ := low.support) (L₁ := high.support) rfl rfl S.zeroIndex
      (left_out C edgeKey hm) (right_in C edgeKey hm) (adjacent C edgeKey hm) hu hw hv
    constructor
    · rw [← hz,hCal z,hidx]
    · rw [hidx]
      exact compact_even low high (input.val chordStart) hl hh el er z
  have hlim : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 ((∑ i, levelEnergy C i) + Real.pi * ((1 - ∑ i, k i : ℤ) : ℝ))) := by
    refine one_limit_by_cancellation S.zeroIndex A price (left_out C tag hm) (right_in C tag hm)
      (adjacent C tag hm) src blocks k (fun n ↦ (u (S.subsequence n)).energy) (levelEnergy C)
      (f := fun n ↦ pen (u (S.subsequence n)).map) (g := pen C.central.strip.map) ?_ ?_ ?_ (fun n ↦ (hdiff n).1)
    · let π₀ : C^∞⟮Model, Target; 𝓘(ℝ, Point), Point⟯ := ⟨fun _ ↦ (0,0), contMDiff_const⟩
      have h0 : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
      have ht := transition_along C π₀ h0 h0 h0 (l := 0) (r := 0)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ (F.family.cylindricalEnds p)
        (K := univ) isCompact_univ (fun _ _ _ ↦ mem_univ _)
      simpa [Floer.FixedTransition.transition, pen, curvatureTerm] using ht
    · exact fun m ↦ fixed (i := input) (o := output) (u (S.subsequence m))
    · intro i
      by_cases hi : i = S.zeroIndex
      · subst i
        rw [left_center, right_center, levelEnergy, dite_eq_left rfl, ite_eq_left (show S.zeroIndex = S.zeroIndex from rfl)]
        simp only [blocks, dite_eq_left rfl]
        exact fixed (i := C.central.inChord) (o := C.central.outChord) C.central.strip
      · rw [left_end C tag i hi, right_end C tag i hi, levelEnergy, dite_eq_right hi,
          ite_eq_right hi, add_zero]
        simp only [blocks, dite_eq_right hi]
        have jet : EndpointEndJets (EndData (C.level ⟨i,hi⟩).sign) low.support high.support δ := by
          cases (C.level ⟨i,hi⟩).sign
          · exact hjN
          · exact hjP
        exact autonomous_balance hA jet (C.level ⟨i,hi⟩).strip
  have hsum := one_index_exhausted k hn (hdiff 0).2
    (level_sum_le_limit C (hForm).isNondegenerate hlim)
  refine ⟨hsum,?_⟩
  simpa only [hsum,sub_self,Int.cast_zero,mul_zero,add_zero] using hlim

end JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit
