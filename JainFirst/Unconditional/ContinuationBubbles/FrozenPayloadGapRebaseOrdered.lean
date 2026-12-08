module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseCompactChart
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseCylindricalChart
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingAssemble

/-! The actual root charts of either family produce the original packing
with the root-universal area threshold. Neither the original selected
index nor any charged affine chart is selected again. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)

section Cylinder

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Actual cylindrical root packing keeps the terminal graph from the
same native chart constructor. The enumerable sites and their threshold
are fixed before deriving the packing. -/
theorem physical_affine_packing_of_ordered_payload_roots
    (u : ℕ → ContinuationStrip D lower upper input output)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F)
    (Z : Fin (N + 1) → Finset R2) (A : OrderedPhysicalRootSite Z → ℝ)
    (D' : OrderedPhysicalRootSite Z → ContinuationData form)
    (lo hi K : OrderedPhysicalRootSite Z → Set M)
    (gap : FrozenPayloadRootGap D' (fun i ↦ i.2.val) lo hi K)
    (R : ∀ i : OrderedPhysicalRootSite Z,
      NativePhysicalRootChart u S.subsequence (S.centre i.1) i.2.val (A i))
    (T : ∀ i, Nonempty (FrozenPayloadOnChart (D' i) i.2.val (lo i) (hi i) (K i) (R i).map (R i).domain)) :
    ∃ (P : PhysicalAffinePacking u gap.η (Fintype.card (OrderedPhysicalRootSite Z)))
      (site : Fin (Fintype.card (OrderedPhysicalRootSite Z)) ≃ OrderedPhysicalRootSite Z)
      (Q : FrozenPayloadPackingOn D' (fun i ↦ i.2.val) lo hi K P),
      Q.root = site ∧ P.subsequence = S.subsequence ∧
      (∀ i, P.attachment i = ∅) ∧
      (∀ i, P.center i = fun n ↦ compactRootPhysicalCenter (R (site i)).edge
        (S.centre (site i).1 n) ((R (site i)).center n)) ∧
      (∀ i, P.scale i = fun n ↦ compactRootSignedScale (R (site i)).edge ((R (site i)).dilation n)) ∧
      (∀ i, P.map i = (R (site i)).map ∧ P.domain i = (R (site i)).domain ∧
        (∫ z in P.domain i, boundaryAreaDensity form (P.map i) (P.domain i) z) ≤ A (site i)) := by
  obtain ⟨_,_,P,site,hP,hAttach,hCenter,hScale,hMap⟩ :=
    physical_affine_packing_of_ordered_roots u S Z A R
  let Q : FrozenPayloadPackingOn D' (fun i ↦ i.2.val) lo hi K P :=
    ⟨site,fun i ↦ by
      rw [(hMap i).1,(hMap i).2.1]
      exact Classical.choice (T (site i)), fun i ↦ by
      rw [hP,hCenter i,hScale i,(hMap i).1,(hMap i).2.1]
      exact (R (site i)).exact_test⟩
  exact ⟨P.rebase (Q.universal_area_gap gap),site,Q.rebase gap,rfl,hP,hAttach,hCenter,hScale,hMap⟩

end Cylinder

section Compact

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- The root-universal compact packing uses the very same maps and
physical shift as the compact ordered assembler, with its terminal
readbacks reattached by equality of those chart projections. -/
theorem compact_physical_root_packing_of_payload_charts
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {η : Type} [Fintype η]
    (level : η → Fin (N+1)) (point : η → R2)
    (hUnique : Injective (fun i ↦ (level i,point i)))
    (D' : η → ContinuationData Ω)
    (gap : FrozenPayloadRootGap D' point (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    (R : ∀ i, CompactChargedPhysicalRootChart u S.subsequence (S.centre (level i)) (point i))
    (T : ∀ i, Nonempty (FrozenPayloadOnChart (D' i) (point i) L₀ L₁ univ
      (R i).physicalMap (compactRootDomain (R i).edge))) :
    ∃ (P : PhysicalAffinePacking u gap.η (Fintype.card η)) (site : Fin (Fintype.card η) ≃ η)
      (Q : FrozenPayloadPackingOn D' point (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P),
      Q.root = site ∧ P.subsequence = S.subsequence ∧
      (∀ i n, P.center i n = compactRootPhysicalCenter (R (site i)).edge
        (S.centre (level (site i)) n) ((R (site i)).center n)) ∧
      (∀ i n, P.scale i n = compactRootSignedScale (R (site i)).edge ((R (site i)).radius n)) ∧
      (∀ i, P.domain i = compactRootDomain (R (site i)).edge ∧ P.attachment i = ∅ ∧
        P.map i = (R (site i)).physicalMap) := by
  obtain ⟨_,_,P,site,hP,hCenter,hScale,hMap⟩ :=
    exists_compact_physical_root_packing_of_charts u S level point hUnique R
  let Q : FrozenPayloadPackingOn D' point (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P :=
    ⟨site,fun i ↦ by
      rw [(hMap i).2.2,(hMap i).1]
      exact Classical.choice (T (site i)),fun i ↦ by
      rw [hP,funext (hCenter i),funext (hScale i),(hMap i).2.2,(hMap i).1]
      exact fun _ hA hAS ↦ (R (site i)).physical_mass hA hAS⟩
  exact ⟨P.rebase (Q.universal_area_gap gap),site,Q.rebase gap,rfl,hP,hCenter,hScale,hMap⟩

end Compact

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_affine_packing_of_ordered_payload_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_affine_packing_of_ordered_payload_roots

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_physical_root_packing_of_payload_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_physical_root_packing_of_payload_charts
