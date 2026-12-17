module

public import JainFirst.Pairwise.TrineHeightCriticalClassConservation
public import JainFirst.Pairwise.NativeHeightTrineCounts
public import JainFirst.Pairwise.NativeHeightTorusCounts
public import JainFirst.Pairwise.PairSquareSupport
import all JainFirst.Pairwise.TrineHeightCriticalDiscClasses

/-! The original unshifted source of one held critical first-disc witness
has the exact minimal integral class in the native pair labels. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness NativeTrineWeights NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem nativePairMinimalDiscClass (upper : Bool)
    (i : TrineNativeMinimalDiscIndex upper) :
    PairSquare.Minimal
      (trineGlobalClassToNative
        (trineNativeBoundaryClosedClass upper (trineNativeMinimalDiscClass upper i)).val) := by
  rw [trineGlobalClassToNative_disc]
  unfold PairSquare.Minimal
  cases upper with
  | false =>
    refine Or.inr ⟨i, ?_⟩
    rw [show trineNativeMinimalDiscClass false i = trineDiagonalBasis i from rfl,
      JainFirst.Pairwise.NativeHeightTrine.physicalClassToNative_eq]
  | true =>
    refine Or.inl ⟨i, ?_⟩
    rw [show trineNativeMinimalDiscClass true i = trineNativeEquatorHemisphereClass i from rfl,
      JainFirst.Pairwise.NativeHeightTorus.physicalClassToNative_hemisphere]

/-- Read the actual disc class from the original, unshifted subsequence of
the same held profile. The supplied first-disc witness and its classified
disc are unchanged; relabelling the source and the disc uses the same
ambient identity on full integral polygon classes. -/
theorem TrineHeightCriticalBoundaryProfile.nativePair_minimal_and_eventually_sourceClass
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (a : JainFirst.Analysis.HilbertParameters)
    {input output : HamiltonianChord (F.data a) globalTrine globalEquators}
    {u : ℕ → Strip (F.data a) input output} (P : TrineHeightCriticalBoundaryProfile u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      ((F.data a).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (i : TrineNativeMinimalDiscIndex upper)
    (hd : w.component = Sum.inr d)
    (hClass : d.val.relClass = trineNativeMinimalDiscClass upper i) :
    let A := trineGlobalClassToNative (trineNativeBoundaryClosedClass upper d.val.relClass).val
    PairSquare.Minimal A ∧
      ∀ᶠ n in atTop,
        (nativeLabelStrip (u (P.subsequence (w.sub n)))).polygonClass = A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hClass]
    exact nativePairMinimalDiscClass upper i
  · filter_upwards [P.physicalFirstDisc_source_class ε (F.height a) hε hπ w d hd] with n hn
    exact (trineGlobalClassToNative_strip _).symm.trans
      (congrArg (fun B ↦ trineGlobalClassToNative B) hn)

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.nativePair_minimal_and_eventually_sourceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.nativePair_minimal_and_eventually_sourceClass
