module

public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryGraph
public import JainFirst.Pairwise.NativeOrdinaryCurvedBoundary
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights

/-!
# Actual first-disc limits on the original curved-identity boundary list

The stationary principal's attaching value is its original full chord's
physical endpoint. Thus the retained physical disc belongs to precisely
the lower or upper evaluation fibre in the curved-identity consumer, and
the proved equality of the original complete end chords places that fibre
element on its diagonal disc summand. Integral conservation identifies the
original source class with this same boundary label. Its original scalar
coefficient is therefore exactly the existing boundary coefficient.

This constructs the disc-side map from actual concentrating selections to
the precise boundary list. It proves neither the reverse construction by
smoothing nor uniqueness, collar coverage, or the boundary topology.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryDiscBoundary

open Floer Floer.V4 GraphCoefficients StripCompactness NativeInterface.V2
  NativeSelectedStageFirstDisc
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
  {input output : mixedStageChord G (P.data stage) stage}
  {u : ℕ → Strip (P.data stage) input output}
  (C : CriticalBoundaryProfile G u) {upper : Bool}
  (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
    upper C.point (2 * Real.pi))
  (d : HolomorphicDisc (sphereProductModel (Dart E))
    (if upper then edgeStage stage else G.vertexConstraint)
    ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
  (hd : w.component = Sum.inr d)

local instance ordinaryDiscFaceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include C w hd in
/-- The marked value of the actual first disc is the physical endpoint
of the same complete original Hamiltonian chord. Stationarity refers to
the strip coordinate and does not assume that the chord is time-constant. -/
theorem firstDisc_input_node :
    input.val (if upper then chordFinish else chordStart) = d.val 1 :=
  C.physicalFirstDisc_marked_node (φ := φ) w d hd

/-- The same actual disc, with its original mark and class, is an element
of the exact diagonal disc carrier used by the curved-identity theorem. -/
def firstDiscBoundaryFace : NativeOrdinaryCurved.Boundary G φ P input output := by
  cases upper with
  | false =>
      let q : NativeOrdinaryCurved.LowerDisc G φ P input :=
        fibreAtNode (mixedStageDiscMaslov G φ none) d
          (firstDisc_maslov_two G φ P C w d hd)
          (NativeOrdinaryCurved.lowerPoint G φ P input)
          (firstDisc_input_node G φ P C w d hd)
      exact Sum.inr ⟨Sum.inl q, C.source_ends⟩
  | true =>
      let q : NativeOrdinaryCurved.UpperDisc G φ P input :=
        fibreAtNode (mixedStageDiscMaslov G φ (some stage)) d
          (firstDisc_maslov_two G φ P C w d hd)
          (NativeOrdinaryCurved.upperPoint G φ P input)
          (firstDisc_input_node G φ P C w d hd)
      exact Sum.inr ⟨Sum.inr q, C.source_ends⟩

/-- The curved-boundary label is the original actual disc insertion,
with no passage through a numerical area or Maslov quotient. -/
theorem firstDiscBoundaryFace_class :
    NativeOrdinaryCurved.boundaryClass G φ P (firstDiscBoundaryFace G φ P C w d hd) =
      stageBoundaryDiscClass G stage upper d.val.relClass := by
  cases upper <;>
    simp only [firstDiscBoundaryFace, NativeOrdinaryCurved.boundaryClass,
      stageBoundaryDiscClass, fibreAtNode_class]

/-- The original unshifted source classes eventually equal the exact
label of this constructed native boundary element. -/
theorem firstDisc_source_boundaryClass :
    ∀ᶠ n in atTop, (u (C.subsequence (w.sub n))).polygonClass =
      NativeOrdinaryCurved.boundaryClass G φ P (firstDiscBoundaryFace G φ P C w d hd) := by
  filter_upwards [C.physicalFirstDisc_source_class G φ P w d hd] with n hn
  rw [firstDiscBoundaryFace_class]
  exact hn

/-- The actual native coefficient agrees with the exact scalar boundary
weight used in the original curved count identity. Class conservation and
boundary-brane compatibility are proved inputs, not new premises. -/
theorem firstDisc_source_boundaryWeight {K : Type} [Field K] (f : E → Kˣ) :
    ∀ᶠ n in atTop,
      (stageStripWeight G φ f (u (C.subsequence (w.sub n))) : K) =
        NativeOrdinaryCurved.boundaryWeight G φ P f
          (firstDiscBoundaryFace G φ P C w d hd) := by
  filter_upwards [firstDisc_source_boundaryClass G φ P C w d hd] with n hn
  rw [NativeOrdinaryCurved.boundaryWeight_eq_evaluateClass]
  exact congrArg (fun B ↦ (stripWeight f (stageExponent G φ stage B) : K)) hn

end JainFirst.Pairwise.NativeOrdinaryDiscBoundary
