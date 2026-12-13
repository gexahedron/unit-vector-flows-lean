module

public import JainFirst.Validation.OriginalCompactPaperBasedTrips
public import JainFirst.Unconditional.CompactCompositionInverse.Three
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-!
# Compact composition at the three bases in the retract argument

Only the six fixed one-way tests and the autonomous endpoint certificates
are read from the earlier order. They do not use the relative datum. The
three preglues, the full matched products and the equations below belong
to the new based rows, with the given single relative tuple. There is no
change to the original positive weight or choice of another fixed member.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Analysis JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CylindricalEndData.Selection
open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4608

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (stage : {s : Finset E // edge ∉ s})
    (RU : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 1)) (P₀.data stage.val))
    (IU : CompactContinuationFamily (E := E)
      (P₀.data stage.val) (Q.data p (endIndex edge stage.val 1)))
    (RO : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 0)) (imageDatum G φ edge hR P₀ stage.val))
    (IO : CompactContinuationFamily (E := E)
      (imageDatum G φ edge hR P₀ stage.val) (Q.data p (endIndex edge stage.val 0)))
    (IW : CompactContinuationFamily (E := E)
      (P₀.data (insert edge stage.val)) (Q.data p (endIndex edge stage.val 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 2)) (P₀.data (insert edge stage.val)))
    (bu bu' bo bo' bt bt' : HilbertParameters)
    (c : HilbertParameters × HilbertParameters × HilbertParameters)
variable {δ : ℝ}

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "s₁" => insert edge stage.val
local notation "X" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (stage.val,false)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (s₁,false)
local notation "OldFixed" => based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  0 0 0 0 0 0 0
local notation "NewFixed" => paper_based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  0 0 0 0 0 0 0
local notation "Rows" => paper_based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c

/-- The common set of fixed-member tests is identical, not just residual in both
presentations. Swap directions at the two incoming ends. Both the full upper
brane and the requested support are rewritten, not one in place of the other. -/
theorem paper_members_eq : Members OldFixed δ = Members NewFixed δ := by
  apply Set.ext
  intro z
  have hu : RegularAt (OldFixed 2) δ z z ↔ RegularAt (NewFixed 0) δ z z := by
    change (Regular X Y₂ G.vertexConstraint (edgeStage s₁) IW δ z ∧
        Regular X Y₂ G.vertexConstraint (edgeStage s₁) RW δ z) ↔
      (Regular X (nativeStageBrane s₁) G.vertexConstraint (Y₂).support RW δ z ∧
        Regular X (nativeStageBrane s₁) G.vertexConstraint (Y₂).support IW δ z)
    rw [compactIncoming_support_eq edge hR s₁,
      nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s₁]
    exact and_comm
  have ht : RegularAt (OldFixed 0) δ z z ↔ RegularAt (NewFixed 2) δ z z := by
    change (Regular X (nativeStageBrane stage.val) G.vertexConstraint (Y₁).support RU δ z ∧
        Regular X (nativeStageBrane stage.val) G.vertexConstraint (Y₁).support IU δ z) ↔
      (Regular X Y₁ G.vertexConstraint (edgeStage stage.val) IU δ z ∧
        Regular X Y₁ G.vertexConstraint (edgeStage stage.val) RU δ z)
    rw [compactIncoming_support_eq edge hR stage.val,
      nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small stage.val]
    exact and_comm
  change (∀ j, RegularAt (OldFixed j) δ z z) ↔ ∀ j, RegularAt (NewFixed j) δ z z
  constructor
  · intro h j
    fin_cases j
    · exact hu.mp (h 2)
    · exact h 1
    · exact ht.mp (h 0)
  · intro h j
    fin_cases j
    · exact ht.mpr (h 2)
    · exact h 1
    · exact hu.mpr (h 0)

/-- Endpoint spectra, both exact-collar rates, compactness and finite complete
chord sets, now with the physical base and the transverse middle in that order.
The earlier endpoint supplier is used only at placeholders for the parameters. -/
theorem paper_supplied (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ) :
    ∀ j, Supplied (Rows j) δ := by
  obtain ⟨_, _, _, hSpec, hRate, _, _, _, _, _, hCont⟩ := hWeight
  have he := paper_endpoints G φ edge hQ p P₀ stage RU IU RO IO IW RW
    0 0 0 0 0 0 0 hSpec hRate (hCont.1.2.2.1 P₀)
  intro j
  fin_cases j
  · have h := he 2
    change IsCompact G.vertexConstraint ∧ IsCompact (edgeStage s₁) ∧
      Endpoint (P₀.data s₁) X Y₂ G.vertexConstraint (edgeStage s₁) δ ∧
      Endpoint (Q.data p (s₁,false)) X Y₂ G.vertexConstraint (edgeStage s₁) δ at h
    change IsCompact G.vertexConstraint ∧ IsCompact (Y₂).support ∧
      Endpoint (Q.data p (s₁,false)) X (nativeStageBrane s₁) G.vertexConstraint (Y₂).support δ ∧
      Endpoint (P₀.data s₁) X (nativeStageBrane s₁) G.vertexConstraint (Y₂).support δ
    rw [compactIncoming_support_eq edge hR s₁]
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s₁] at h
    exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
  · exact he 1
  · have h := he 0
    change IsCompact G.vertexConstraint ∧ IsCompact (Y₁).support ∧
      Endpoint (Q.data p (stage.val,false)) X (nativeStageBrane stage.val)
        G.vertexConstraint (Y₁).support δ ∧
      Endpoint (P₀.data stage.val) X (nativeStageBrane stage.val)
        G.vertexConstraint (Y₁).support δ at h
    change IsCompact G.vertexConstraint ∧ IsCompact (edgeStage stage.val) ∧
      Endpoint (P₀.data stage.val) X Y₁ G.vertexConstraint (edgeStage stage.val) δ ∧
      Endpoint (Q.data p (stage.val,false)) X Y₁ G.vertexConstraint (edgeStage stage.val) δ
    rw [compactIncoming_support_eq edge hR stage.val] at h
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small stage.val]
    exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- Construct the actual families once, on all matched pairs of the new rows,
before restricting to the finite rigid products. -/
theorem paper_frames (hδ : 0 < δ) : Nonempty (Selected Rows δ) :=
  selected_exists Rows (paper_based_outer G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c) hδ.le

/-- For the very same supplied families, one eventual inverse bound on the
original weighted state derivatives. No hypothesis on a former based product
or on its relative regularity is used. -/
theorem paper_inverse (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)
    (hu : bu ∈ Members OldFixed δ) (hu' : bu' ∈ Members OldFixed δ)
    (ho : bo ∈ Members OldFixed δ) (ho' : bo' ∈ Members OldFixed δ)
    (ht : bt ∈ Members OldFixed δ) (ht' : bt' ∈ Members OldFixed δ)
    [∀ j, Finite (Carrier (Rows j) δ)] (A : Selected Rows δ) :
    Uniform Rows δ A := by
  have he := paper_supplied G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c W hWeight
  have hM := paper_members_eq G φ edge hQ p P₀ stage RU IU RO IO IW RW (δ := δ)
  rw [hM] at hu hu' ho ho' ht ht'
  refine common_inverse Rows hWeight.1.1.1 ?_ (fun j ↦ (he j).2.2.2.1) A
  intro j
  fin_cases j
  · exact ⟨(ht' 0).1, (ht 0).2⟩
  · exact ⟨(ho 1).1, (ho' 1).2⟩
  · exact ⟨(hu' 2).1, (hu 2).2⟩

set_option pp.width 200

/-- info: 'JainFirst.Unconditional.CompactCompositionInverse.paper_members_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Unconditional.CompactCompositionInverse.paper_members_eq

/-- info: 'JainFirst.Unconditional.CompactCompositionInverse.paper_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Unconditional.CompactCompositionInverse.paper_supplied

/-- info: 'JainFirst.Unconditional.CompactCompositionInverse.paper_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Unconditional.CompactCompositionInverse.paper_frames

/-- info: 'JainFirst.Unconditional.CompactCompositionInverse.paper_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Unconditional.CompactCompositionInverse.paper_inverse

end JainFirst.Unconditional.CompactCompositionInverse
