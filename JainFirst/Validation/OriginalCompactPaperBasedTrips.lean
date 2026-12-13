module

public import JainFirst.Unconditional.CompactCompositionFrames.Three
public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-!
# The three compact comparisons based at the ends of the paper's retracts

The input of a continuation map is at positive infinity. In increasing
source coordinate the two members therefore appear in the opposite order
to the maps in the composite. At the incoming antidiagonal sphere the base
is the selected end at the inserted stage. At the torus the base is the
ordinary datum before insertion, including the empty stage. The outgoing
sphere still uses the physical upper image of the inserted stage.

Package the outer endpoint together with its own trip. The middle endpoint
is the trip's transverse witness. All six members, their parameters and
the single relative tuple are arguments. No regularity is inferred for a
different base or different choice of the relative tuple.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Analysis JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 350000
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
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 2)
local notation "s₁" => insert edge stage.val

/-- In the order U, O, T, keep the actual based comparison and its
nondegenerate outer datum on precisely the same two boundary sets. -/
def paper_based_descriptors :
    Fin 3 → (Σ r : RoundTrip E, NondegenerateEnd r.base r.lower r.upper) :=
  ![⟨⟨Q.data p (endIndex edge stage.val 2), P₀.data s₁,
        G.vertexConstraint, (Y₂).support,
        stageNondegenerateEnd G φ P₀ s₁
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s₁).symm,
        RW, IW, bt', bt, c.1⟩,
      cylNondegenerateEnd G φ hR edge _ (endIndex edge stage.val 2)
        (hQ p _).2.2.2.2.2.1⟩,
    ⟨⟨Q.data p (endIndex edge stage.val 0), imageDatum G φ edge hR P₀ stage.val,
        G.vertexConstraint, (Y₀).support, outgoing_end G φ edge hR P₀ stage.val,
        RO, IO, bo, bo', c.2.1⟩,
      cylNondegenerateEnd G φ hR edge _ (endIndex edge stage.val 0)
        (hQ p _).2.2.2.2.2.1⟩,
    ⟨⟨P₀.data stage.val, Q.data p (endIndex edge stage.val 1),
        G.vertexConstraint, edgeStage stage.val,
        present_upper (cylNondegenerateEnd G φ hR edge _ (endIndex edge stage.val 1)
          (hQ p _).2.2.2.2.2.1)
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR stage.val),
        IU, RU, bu', bu, c.2.2⟩,
      stageNondegenerateEnd G φ P₀ stage.val rfl⟩]

local notation "PaperRows" => paper_based_descriptors G φ edge hQ p P₀ stage
  RU IU RO IO IW RW bu bu' bo bo' bt bt' c

/-- The actual three round trips, retaining the two full chord types. -/
def paper_based_trips (j : Fin 3) : RoundTrip E := (PaperRows j).1

local notation "PaperTrips" => paper_based_trips G φ edge hQ p P₀ stage
  RU IU RO IO IW RW bu bu' bo bo' bt bt' c

/-- Native outer endpoint, not the transverse middle endpoint. -/
def paper_based_outer (j : Fin 3) :
    NondegenerateEnd (PaperTrips j).base (PaperTrips j).lower (PaperTrips j).upper :=
  (PaperRows j).2

/-- Compactness on the actual outer carriers used for puncture removal. -/
theorem paper_based_outer_compact (j : Fin 3) :
    let A := paper_based_outer G φ edge hQ p P₀ stage RU IU RO IO IW RW
      bu bu' bo bo' bt bt' c j
    CompactSpace A.low.carrier ∧ CompactSpace A.high.carrier := by
  fin_cases j
  · exact ⟨inferInstanceAs (CompactSpace (V → TrineLevel)),
      inferInstanceAs (CompactSpace (NativeStageCarrier (endIndex edge stage.val 2).1))⟩
  · exact ⟨inferInstanceAs (CompactSpace (V → TrineLevel)),
      inferInstanceAs (CompactSpace (NativeStageCarrier (endIndex edge stage.val 0).1))⟩
  · exact ⟨inferInstanceAs (CompactSpace (V → TrineLevel)),
      inferInstanceAs (CompactSpace (NativeStageCarrier stage.val))⟩

end JainFirst.Unconditional.CompactCompositionFrames

/-- info: 'JainFirst.Unconditional.CompactCompositionFrames.paper_based_outer_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactCompositionFrames.paper_based_outer_compact
