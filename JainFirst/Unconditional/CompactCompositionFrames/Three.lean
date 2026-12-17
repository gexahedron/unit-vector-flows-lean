module

public import JainFirst.Unconditional.CompactCompositionFrames.Outgoing
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Graph
public import JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-! The three physical round trips at one proper stage. The outgoing middle datum is the exact Hamiltonian image, determined by the ordinary member. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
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

set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 260000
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
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 1)
local notation "s₁" => insert edge stage.val

/-- Present the same pair of branes by their original named support. -/
def present_upper {A : StripData (sphereProductForm (Dart E))}
    {L₀ L₁ L₁' : Set (Dart E → UnitSphere)} (m : NondegenerateEnd A L₀ L₁)
    (h : L₁ = L₁') : NondegenerateEnd A L₀ L₁' where
  low := m.low
  high := m.high
  low_boundaryless := m.low_boundaryless
  high_boundaryless := m.high_boundaryless
  low_manifold := m.low_manifold
  high_manifold := m.high_manifold
  low_support := m.low_support
  high_support := m.high_support.trans h
  nondegenerate := m.nondegenerate

/-- Order the round trips by their bases U, O and T. Their middle data are the
ordinary sphere, its actual outgoing counterpart and the selected incoming torus. -/
def based_trips : Fin 3 → RoundTrip E :=
  ![⟨Q.data p (endIndex edge stage.val 1),P₀.data stage.val,
      G.vertexConstraint,(Y₁).support,
      stageNondegenerateEnd G φ P₀ stage.val
        (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR stage.val).symm,
      RU,IU,bu,bu',c.1⟩,
    ⟨Q.data p (endIndex edge stage.val 0),imageDatum G φ edge hR P₀ stage.val,
      G.vertexConstraint,(Y₀).support,outgoing_end G φ edge hR P₀ stage.val,
      RO,IO,bo,bo',c.2.1⟩,
    ⟨P₀.data s₁,Q.data p (endIndex edge stage.val 2),G.vertexConstraint,edgeStage s₁,
      present_upper (cylNondegenerateEnd G φ hR edge _ (endIndex edge stage.val 2)
        (hQ p _).2.2.2.2.2.1) (NativeSelectedContinuationFredholm.compactIncoming_support_eq
          edge hR s₁),IW,RW,bt,bt',c.2.2⟩]

local notation "Trips" => based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c

/-- For these exact six members every matched pair has one retained family.
This applies before restricting to the rigid finite subfamily. -/
theorem selected_compact_composition_frames {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Selected Trips δ) := by
  refine selected_exists Trips (fun j ↦ Classical.choice ?_) hδ.le
  fin_cases j
  · exact ⟨cylNondegenerateEnd G φ hR edge _ (endIndex edge stage.val 1)
      (hQ p _).2.2.2.2.2.1⟩
  · exact ⟨cylNondegenerateEnd G φ hR edge _ (endIndex edge stage.val 0)
      (hQ p _).2.2.2.2.2.1⟩
  · exact ⟨stageNondegenerateEnd G φ P₀ s₁ rfl⟩

end JainFirst.Unconditional.CompactCompositionFrames
