module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingOrdered
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseOrdered
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapNative

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalCompactChart

/-! The actual common ordered compact root extraction supplies a seed
packing with the fixed root-universal threshold carried as data. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Packing of all the actual retained roots, with the identification of
each chart to its exact chosen level/site. The physical original sequence
is the ordered further refinement, not a separate chosen sequence. -/
theorem compact_physical_actual_map_packing_on_ordered_levels
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {f : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement f)
    (δ : Fin (N+1) → ℝ) (Z : Fin (N+1) → Finset R2) (v : Fin (N+1) → R2 → X)
    (hWin : ∀ i, NativeSelectedBubbleWindows u S.subsequence (S.centre i) (δ i) univ (Z i) (v i))
    (d : Fin (N+1) → ContinuationData Ω)
    (hData : ∀ i p, p ∈ Z i → CompactBubbleLocalDatum u S.subsequence (S.centre i) (d i) p)
    {B : ℝ} (hB : ∀ n, (u n).energy ≤ B) :
    ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ),
      let S' := S.further τ hτ
      (∀ i, NativeSelectedBubbleWindows u S'.subsequence (S'.centre i) (δ i) univ (Z i) (v i)) ∧
      ∃ (C : ∀ i : CompactOrderedRootSite Z,
        CompactChargedPhysicalRootChart u S'.subsequence (S'.centre i.1) i.2.val),
      ∃ (gap : FrozenPayloadRootGap (fun j : CompactOrderedRootSite Z ↦ d j.1)
          (fun j ↦ j.2.val) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
        (P : PhysicalAffinePacking u gap.η (Fintype.card (CompactOrderedRootSite Z)))
        (e : Fin (Fintype.card (CompactOrderedRootSite Z)) ≃ CompactOrderedRootSite Z)
        (Q : FrozenPayloadPackingOn (fun j : CompactOrderedRootSite Z ↦ d j.1)
          (fun j ↦ j.2.val) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P),
        Q.root = e ∧ P.subsequence = S'.subsequence ∧
        (∀ i n, P.center i n = compactRootPhysicalCenter (C (e i)).edge
          (S'.centre (e i).1 n) ((C (e i)).center n)) ∧
        (∀ i n, P.scale i n = compactRootSignedScale (C (e i)).edge ((C (e i)).radius n)) ∧
        (∀ i, P.domain i = compactRootDomain (C (e i)).edge ∧ P.attachment i = ∅ ∧
          P.map i = (C (e i)).physicalMap) ∧
        ∃ (N' : ℕ) (P' : PhysicalAffinePacking u gap.η N')
          (Q' : FrozenPayloadPackingTrimmed (fun j : CompactOrderedRootSite Z ↦ d j.1)
            (fun j ↦ j.2.val) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P')
          (R' : FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull Q) Q'),
          Fintype.card (CompactOrderedRootSite Z) ≤ N' ∧
          Nonempty (FrozenPayloadPackingActualMaps (fun j ↦ j.1) S'.centre R') ∧
          FrozenPayloadActualMapPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull Q)
            gap (fun j ↦ j.1) S'.centre N' := by
  classical
  obtain ⟨gap,hgap,hUniversal⟩ := exists_common_compact_frozen_payload_gap
    (fun j : CompactOrderedRootSite Z ↦ d j.1) (fun j ↦ j.2.val) hL hU
  let G : FrozenPayloadRootGap (fun j : CompactOrderedRootSite Z ↦ d j.1)
      (fun j ↦ j.2.val) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) := ⟨gap,hgap,hUniversal⟩
  obtain ⟨τ,hτ,_,hRef,hBub⟩ := compact_physical_packing_roots_on_common_refinement F b u hL hU
    S.subsequence S.strict_subsequence S.centre δ Z v hWin d hData
    (fun _ _ ↦ univ) (fun _ _ ↦ B) (by
      intro i p _
      exact ⟨MeasurableSet.univ,univ_mem,Eventually.of_forall fun n ↦
        ((selected_shifted_bubble_density_control u S.subsequence (S.centre i) n).2.2 univ).trans
          (hB (S.subsequence n))⟩)
  let S' := S.further τ hτ
  have hC (i : CompactOrderedRootSite Z) :
      ∃ C : CompactChargedPhysicalRootChart u S'.subsequence (S'.centre i.1) i.2.val,
        Nonempty (FrozenPayloadOnChart (d i.1) i.2.val L₀ L₁ univ C.physicalMap
          (compactRootDomain C.edge)) ∧
        NativePhysicalAffineMapReadback u S'.subsequence
          (fun n ↦ compactRootPhysicalCenter C.edge (S'.centre i.1 n) (C.center n))
          (fun n ↦ compactRootSignedScale C.edge (C.radius n)) C.physicalMap (compactRootDomain C.edge) ∅ := by
    exact compact_packing_root_actual_map_payload_chart u S'.subsequence (S'.centre i.1) (d i.1) i.2.val
      (hτ.tendsto_atTop.eventually (hData i.1 i.2.val i.2.property))
      (hBub i.1 i.2.val i.2.property)
  choose C hC hRead using hC
  have hi : Injective (fun i : CompactOrderedRootSite Z ↦ (i.1,i.2.val)) := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have h₀ : i = j := congrArg Prod.fst h
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.snd h))
  obtain ⟨P,e,Q,hQ,hP,hPcenter,hPscale,hPcurve⟩ :=
    compact_physical_root_packing_of_payload_charts u S' Sigma.fst
      (fun i : CompactOrderedRootSite Z ↦ i.2.val) hi (fun i ↦ d i.1) G C hC
  refine ⟨τ,hτ,hRef,C,G,P,e,Q,hQ,hP,hPcenter,hPscale,hPcurve,?_⟩
  have hRoot (i) : Q.root i = e i := congrFun hQ i
  have hMaps (i) : NativePhysicalAffineMapReadback u P.subsequence
      (P.center i) (P.scale i) (P.map i) (P.domain i) (P.attachment i) := by
    rw [hP,funext (hPcenter i),funext (hPscale i),(hPcurve i).1,(hPcurve i).2.1,(hPcurve i).2.2]
    exact hRead (e i)
  exact exists_maximal_actual_map_packing_of_literal_roots Q G (fun j ↦ j.1) S'.centre
    (fun k ↦ (C (e k)).edge) (fun k ↦ (C (e k)).center) (fun k ↦ (C (e k)).radius)
    (fun k ↦ (C (e k)).radius_pos) (fun k ↦ (C (e k)).radius_tendsto)
    (fun k ↦ by rw [hRoot]; exact (C (e k)).center_tendsto)
    (fun k ↦ by rw [hRoot]; exact (C (e k)).correct_edge)
    (fun k n ↦ by rw [hRoot]; exact hPcenter k n) hPscale (fun k ↦ (hPcurve k).1)
    hMaps ((u 0).energy_nonneg.trans (hB 0)) (Eventually.of_forall hB)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_physical_actual_map_packing_on_ordered_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_physical_actual_map_packing_on_ordered_levels
