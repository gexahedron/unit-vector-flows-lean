module

public import JainFirst.Validation.OriginalCompactPaperComposition
public import JainFirst.Unconditional.CompactCompositionCoverage.Branch
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Paper
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Coverage at the actual incoming sphere, outgoing sphere and ordinary torus. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionCoverage
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactHomotopyEquationPassage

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

/-- Use the very same frame choice, before choosing a sequence or a bound.
The six regularity tests concern fixed members, independent of the triple. -/
theorem paper_compact_composition_coverage (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)
    (hu : bu ∈ Members OldFixed δ) (hu' : bu' ∈ Members OldFixed δ)
    (ho : bo ∈ Members OldFixed δ) (ho' : bo' ∈ Members OldFixed δ)
    (ht : bt ∈ Members OldFixed δ) (ht' : bt' ∈ Members OldFixed δ)
    : Nonempty (Selected Rows δ) ∧
      ∀ A : Selected Rows δ, ∀ j, ∀ b : Carrier (Rows j) δ,
        ∃ q : Tail (A j (actual (Rows j) δ b)), q.Covers := by
  refine ⟨paper_frames G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c hWeight.1.1.1,?_⟩
  have he := paper_supplied G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c W hWeight
  have hM := paper_members_eq G φ edge hQ p P₀ stage RU IU RO IO IW RW (δ := δ)
  rw [hM] at hu hu' ho ho' ht ht'
  have hr : ∀ j, RegularAt (Rows j) δ (Rows j).bf (Rows j).br := by
    intro j
    fin_cases j
    · exact ⟨(ht' 0).1, (ht 0).2⟩
    · exact ⟨(ho 1).1, (ho' 1).2⟩
    · exact ⟨(hu' 2).1, (hu 2).2⟩
  obtain ⟨d,hd,hU,hO,hT⟩ := paper_compact_equation_passage G φ edge (hR := hR)
    (Q := Q) p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c
  have hp : ∀ j, AllPassages (Rows j).forward (Rows j).reverse
      (Rows j).bf (Rows j).br (Rows j).c (Rows j).lower (Rows j).upper d := by
    intro j
    fin_cases j
    · exact hU
    · exact hO
    · exact hT
  intro A j b
  exact composition_coverage hWeight.1.1.1 (paper_based_outer G φ edge hQ p P₀ stage
    RU IU RO IO IW RW bu bu' bo bo' bt bt' c j) hd (hp j) (he j) (hr j) b (A j _)

end JainFirst.Unconditional.CompactCompositionCoverage
