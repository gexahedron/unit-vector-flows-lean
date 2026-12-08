module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingSelected
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseCompact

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

/-- The exact typed compact selected window packet seeds the native
packing. Every originally retained root is represented once, with the
physical centre, signed scale, domain and map of that very root. -/
theorem compact_physical_payload_packing_of_selected_windows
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
          P.map i = (C (e i)).physicalMap) := by
  classical
  obtain ⟨_,_,hCentre,positive,Z,v,Q,R,_,hEnd,_⟩ := hWin
  let Z' (i : Fin (N+1)) := if hi : i = S.zeroIndex then physicalPunctures Zc else Z ⟨i,hi⟩
  let d' (i : Fin (N+1)) : ContinuationData Ω := if hi : i = S.zeroIndex then F.family.data b
    else ContinuationData.ofStripData (if positive ⟨i,hi⟩ then Ppos else Pneg)
  let δ' (i : Fin (N+1)) : ℝ := if i = S.zeroIndex then δc else δe
  let v' (i : Fin (N+1)) : R2 → X := if hi : i = S.zeroIndex then vc else realRead (v ⟨i,hi⟩)
  have h0 : S.centre S.zeroIndex = fun _ ↦ 0 := funext S.literal_zero
  have hW (i : Fin (N+1)) : NativeSelectedBubbleWindows u S.subsequence (S.centre i)
      (δ' i) univ (Z' i) (v' i) := by
    by_cases hi : i = S.zeroIndex
    · subst i
      simp only [δ',Z',v',h0,↓reduceDIte,ite_true]
      exact hCentre
    · simpa only [δ',Z',v',hi,dite_false,ite_false] using (hEnd ⟨i,hi⟩).2.2
  have hd (i : Fin (N+1)) (p : R2) (_ : p ∈ Z' i) :
      CompactBubbleLocalDatum u S.subsequence (S.centre i) (d' i) p := by
    by_cases hi : i = S.zeroIndex
    · subst i
      simp only [d',h0,↓reduceDIte]
      exact compact_bubble_zero_shift_local u S.subsequence p
    · have h := compact_bubble_signed_local F b u S.subsequence (S.centre i)
        (positive ⟨i,hi⟩) ((hEnd ⟨i,hi⟩).1.escape) p
      rw [show d' i = _ from dite_eq_right hi]
      exact h
  obtain ⟨τ,hτ,_,C,gap,P,e,Q',hSite,hP,hCentreP,hScaleP,hCurveP⟩ :=
    compact_physical_payload_packing_on_ordered_levels F b u hL hU S δ' Z' v' hW d' hd hB
  exact ⟨Z,positive,v,Q,R,fun i ↦ (hEnd i).1,
    τ,hτ,C,gap,P,e,Q',hSite,hP,hCentreP,hScaleP,hCurveP⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_physical_payload_packing_of_selected_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_physical_payload_packing_of_selected_windows
