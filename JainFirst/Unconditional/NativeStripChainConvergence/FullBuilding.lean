module

public import JainFirst.Unconditional.NativeStripChainConvergence.Main
import all JainFirst.Unconditional.NativeStripChainConvergence.Main
import all JainFirst.Floer.BrokenStrips

/-! Full native convergence of any nonempty bubble-free broken strip,
with its originally supplied external chords and original levels. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripChainConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {a b : O} {i o : D.Generators a b}

/-- The exact native strip-chain building of a positive-length original
broken strip. Each vertex is filled from that strip's actual level. -/
def fullBuildingOfBrokenStrip (hMarked : UnaryMarkedStripData D) (d : PolygonDomain 1)
    (ha : IsClosed (L a)) (hb : IsClosed (L b))
    (q : BrokenStrip (D := D.pairData a b) i o) (hq : 0 < q.length) :
    FullBuilding D J := by
  rcases q with ⟨len,y,_,_,levels,hNS⟩
  cases len with
  | zero => exact (Nat.not_lt_zero _ hq).elim
  | succ N =>
    exact Quotient.mk _ (stripChainBuilding D J (unaryComponentStable_of_markedStripData hMarked)
      y (filledLevels D hMarked d ha hb y levels hNS))

/-- The given sequence, not a subsequence or new geometry, fully
converges to the building of the given bubble-free broken strip. -/
theorem fullConverges_of_unary_strip_breaking (hMarked : UnaryMarkedStripData D)
    (d : PolygonDomain 1) (ha : IsClosed (L a)) (hb : IsClosed (L b))
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b i) o)
    (q : BrokenStrip (D := D.pairData a b) i o) (hq : 0 < q.length)
    (hs : StripConvergesWithoutBubbles
      (fun m ↦ (unaryConfigurationStrip D a b i o (hMarked a b) (u m)).val) q) :
    FullConverges D J ![a, b] (unaryInputs D a b i) o u
      (fullBuildingOfBrokenStrip D J hMarked d ha hb q hq) := by
  rcases q with ⟨len,y,ho,hi,levels,hNS⟩
  cases len with
  | zero => exact (Nat.not_lt_zero _ hq).elim
  | succ N =>
    subst o
    subst i
    exact fullConverges_filledStripChain_of_breaking D J hMarked d ha hb y levels hNS u hs

end JainFirst.Unconditional.NativeStripChainConvergence

/-- info: 'JainFirst.Unconditional.NativeStripChainConvergence.fullConverges_of_unary_strip_breaking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripChainConvergence.fullConverges_of_unary_strip_breaking
