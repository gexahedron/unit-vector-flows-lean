module

public import JainFirst.Floer.SplitProductRigidStrips
public import JainFirst.Floer.SplitProductData
public import JainFirst.Floer.V4.PairExistence.StationaryStripIsolation
import all JainFirst.NativeInterface.V2.Data

/-! For actual nondegenerate self pairs, construct the split datum and the
isolated-strip correspondence. The stationary neighborhoods are proved by
the finite-energy local theorem, not included as additional premises. -/

public noncomputable section

open Set TauCeti
open JainFirst.NativeInterface.V2
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB)
  (hA : formA.IsSymplectic) (hB : formB.IsSymplectic)
  (LA : BraneData I M) (LB : BraneData J N)
  [LA.model.Boundaryless] [LB.model.Boundaryless]
  [IsManifold LA.model ∞ LA.carrier] [IsManifold LB.model ∞ LB.carrier]
  (hndA : NondegeneratePair (I₀ := LA.model) (I₁ := LA.model)
    A hA.isNondegenerate LA.embedding LA.embedding (V4.chordFlow A 0))
  (hndB : NondegeneratePair (I₀ := LB.model) (I₁ := LB.model)
    B hB.isNondegenerate LB.embedding LB.embedding (V4.chordFlow B 0))
  (a a' : HamiltonianChord A LA.support LA.support)
  (b b' : HamiltonianChord B LB.support LB.support)

/-- The actual product datum has exactly one isolated moving factor in
each isolated orbit. Its inactive factor is the actual stationary chord.
Only the genuine symplectic, embedded-brane and nondegenerate-chord data
are inputs; neither a rigid correspondence nor stationary isolation is assumed. -/
def splitSelfRigidEquiv :
    IsolatedStrip
      (chordPair A B (stripDataProduct A B) hA.isNondegenerate hB.isNondegenerate
        (stripDataProduct_hamiltonian A B) a b)
      (chordPair A B (stripDataProduct A B) hA.isNondegenerate hB.isNondegenerate
        (stripDataProduct_hamiltonian A B) a' b') ≃
    RigidPair (fun x y : HamiltonianChord A LA.support LA.support ↦ IsolatedStrip x y)
      (fun x y : HamiltonianChord B LB.support LB.support ↦ IsolatedStrip x y)
      (a,b) (a',b') :=
  rigidStripEquiv A B (stripDataProduct A B) hA.isNondegenerate hB.isNondegenerate
    (stripDataProduct_hamiltonian A B) (stripDataProduct_structure A B)
    (fun x ↦ V4.isOpen_singleton_chordStationaryStrip A hA hndA x)
    (fun y ↦ V4.isOpen_singleton_chordStationaryStrip B hB hndB y) a a' b b'

end JainFirst.Floer.SplitProduct
