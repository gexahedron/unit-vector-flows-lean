module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseCompactSelected
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximal

/-! Paper-facing compact roots: the central level uses the original
comparison and each retained escaping root uses its literal signed
autonomous end, while every root is measured on the original strips. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Match the literal selected initial physical bubbles with one maximal
packing anchored over the exact retained root and ordered level. The original ordered selection, root hypothesis,
physical curves, frozen branes and original marks remain available
on the common refinement. No descendant is assumed to exist. -/
theorem compact_maximal_anchored_payload_packing_of_selected_windows
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {f : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement f)
    {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → X}
    (hB : ∀ n, (u n).energy ≤ B)
    (hWin : CompactSelectedBubbleWindowsOn (fun positive ↦ if positive then Ppos else Pneg)
      u S δc δe B χ Zc vc) :
    ∃ (Z : {i : Fin (N+1) // i ≠ S.zeroIndex} → Finset R2)
      (sign : {i : Fin (N+1) // i ≠ S.zeroIndex} → Bool)
      (v : {i : Fin (N+1) // i ≠ S.zeroIndex} → ℂ → X)
      (Q : {i : Fin (N+1) // i ≠ S.zeroIndex} → Set R2)
      (R : {i : Fin (N+1) // i ≠ S.zeroIndex} → ℝ),
      (∀ i, NativeEscapingProfile (if sign i then Ppos else Pneg) L₀ L₁ univ
        u S.subsequence (S.centre i) (sign i) δe B χ (Z i) (v i) (Q i) (R i)) ∧
      ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ),
      let S' := S.further τ hτ
      let Z' (i : Fin (N+1)) := if hi : i = S.zeroIndex then physicalPunctures Zc else Z ⟨i,hi⟩
      let d' (j : CompactOrderedRootSite Z') : ContinuationData Ω :=
        if hj : j.1 = S.zeroIndex then F.family.data b
        else ContinuationData.ofStripData (if sign ⟨j.1,hj⟩ then Ppos else Pneg)
      ∃ (C : ∀ i : CompactOrderedRootSite Z',
        CompactChargedPhysicalRootChart u S'.subsequence (S'.centre i.1) i.2.val),
      ∃ (gap : FrozenPayloadRootGap d' (fun j ↦ j.2.val) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
        (P : PhysicalAffinePacking u gap.η (Fintype.card (CompactOrderedRootSite Z')))
        (e : Fin (Fintype.card (CompactOrderedRootSite Z')) ≃ CompactOrderedRootSite Z')
        (Q : FrozenPayloadPackingOn d' (fun j ↦ j.2.val) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P),
        Q.root = e ∧ P.subsequence = S'.subsequence ∧
        (∀ i n, P.center i n = compactRootPhysicalCenter (C (e i)).edge
          (S'.centre (e i).1 n) ((C (e i)).center n)) ∧
        (∀ i n, P.scale i n = compactRootSignedScale (C (e i)).edge ((C (e i)).radius n)) ∧
        (∀ i, P.domain i = compactRootDomain (C (e i)).edge ∧ P.attachment i = ∅ ∧
          P.map i = (C (e i)).physicalMap) ∧
        ∃ (N' : ℕ) (P' : PhysicalAffinePacking u gap.η N')
          (Q' : FrozenPayloadPackingTrimmed d' (fun j ↦ j.2.val) (fun _ ↦ L₀)
            (fun _ ↦ L₁) (fun _ ↦ univ) P')
          (R' : FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull Q) Q'),
          Fintype.card (CompactOrderedRootSite Z') ≤ N' ∧
          FrozenPayloadPackingNativeAnchors (fun j ↦ j.1) S'.centre R' ∧
          FrozenPayloadAnchoredPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull Q)
            gap (fun j ↦ j.1) S'.centre N' := by
  obtain ⟨Z,sgn,v,U,A,hEnd,τ,hτ,C,gap,P,e,Q,hQ,hP,hPC,hPR,hPS⟩ :=
    compact_physical_payload_packing_of_selected_windows F b u hL hU S hB hWin
  let S' := S.further τ hτ
  refine ⟨Z,sgn,v,U,A,hEnd,τ,hτ,C,gap,P,e,Q,hQ,hP,hPC,hPR,hPS,?_⟩
  have hRoot (i) : Q.root i = e i := congrFun hQ i
  exact exists_maximal_anchored_payload_packing_of_literal_roots Q gap (fun j ↦ j.1) S'.centre
    (fun k ↦ (C (e k)).edge) (fun k ↦ (C (e k)).center) (fun k ↦ (C (e k)).radius)
    (fun k ↦ (C (e k)).radius_pos) (fun k ↦ (C (e k)).radius_tendsto)
    (fun k ↦ by rw [hRoot]; exact (C (e k)).center_tendsto)
    (fun k ↦ by rw [hRoot]; exact (C (e k)).correct_edge)
    (fun k n ↦ by rw [hRoot]; exact hPC k n) hPR (fun k ↦ (hPS k).1)
    ((u 0).energy_nonneg.trans (hB 0)) (Eventually.of_forall hB)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_maximal_anchored_payload_packing_of_selected_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_maximal_anchored_payload_packing_of_selected_windows
