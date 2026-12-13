module

public import JainFirst.Validation.OriginalCompactSignedSpliceRadius
public import JainFirst.Unconditional.CompactCompositionCoverage.Tail
public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation
import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
import JainFirst.Unconditional.ContinuationSmoothRecovery.Ends
import all JainFirst.Unconditional.CompactCompositionCoverage.Tail
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.ContinuationNativeLabelledClass

/-!
# The signed product on the original compact composition tail

Sew the literal preglue once the neck is long enough. The radial path
in the actual retained tube fixes both complete outer chords and stays
on the original two supports, so the captured state has exactly this
class. This calculation does not require a choice of native lift.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.GraphTrace
  CompactCompositionError CompactCompositionFrames ContinuationBoundaryWeights
  ContinuationBreakingFrames ContinuationNativeClassLocalConstancy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}

local notation "Target" => (Dart E → UnitSphere)

attribute [local instance] ccTailFact ccTailJetProper

/-- The integral class of the original physical readout on the fixed rails. -/
def Tail.readClass {p : R.Matched} {W : CompactCompositionFrames.Family p δ}
    (q : Tail W) (T : ℝ) (h : q.start ≤ T) :
    ↥(PolygonClass (TopCat.of Target) (stripLabels R.lower R.upper)) :=
  signedSquareClass (stripLabels R.lower R.upper) false true (q.read T h)
    (fun s ↦ ((q.capture T h).2.1.boundary s).1)
    (fun s ↦ ((q.capture T h).2.1.boundary s).2)

/-- The class is read before any change to a coefficient gauge. -/
theorem Tail.eventually_read_class_sum
    {p : R.Matched} {W : CompactCompositionFrames.Family p δ}
    (q : Tail W) (hl : IsClosed R.lower) (hu : IsClosed R.upper) :
    ∀ᶠ T : ℝ in atTop, ∀ h : q.start ≤ T,
      q.readClass T h = p.left.polygonClass + p.right.polygonClass := by
  obtain ⟨ρ, hρ, hclass⟩ := exists_compact_signed_splice_radius p hl hu
  filter_upwards [hclass] with T hc
  intro h
  let S := W.equation T (q.start_le.trans h)
  have hg := (W.atLength T (q.start_le.trans h)).good
  have hb := p.boundary hg
  have hv := (q.capture T h).2.1.boundary
  have hrad := signedSquareClass_eq_of_regional_native_readout S.tube
    (lo := fun _ ↦ R.lower) (hi := fun _ ↦ R.upper)
    (low := R.lower) (high := R.upper)
    (fun _ ↦ Set.Subset.rfl) (fun _ ↦ Set.Subset.rfl)
    (input := p.input.val) (output := p.output.val) S.full_ends
    (fun _ hx ↦ S.full_boundary_of_centre (fun s ↦ (hb s).1) (fun s ↦ (hb s).2) hx)
    (u := p.preglue T) (v := q.read T h) (x := q.state T h)
    (q.capture T h).1.1 S.centre_map rfl
    (fun s ↦ (hb s).1) (fun s ↦ (hb s).2)
    (fun s ↦ (hv s).1) (fun s ↦ (hv s).2)
  exact hrad.symm.trans (hc (p.preglue T) (fun s ↦ (hb s).1) (fun s ↦ (hb s).2)
    (fun t ↦ (p.outer_chords hg t).1) (fun t ↦ (p.outer_chords hg t).2)
    (by rw [dist_self]; exact hρ))

section Physical

variable {V K : Type} [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {radius : ℝ} (hR : 0 < radius) (hs : radius < 1 / 8)
  (edge : E) (tag : Finset E × Bool) (f : E → Kˣ)
  {L U : Set (Dart E → UnitSphere)}

/-- Read the existing physical character at the two actual supports.
For the outgoing tag the upper set is the transported upper, not the
untransported graph stage. -/
def compositionPhysicalWeight (hL : L = G.vertexConstraint)
    (hU : U = nativeTraceEndUpperSupport hR hs edge tag) :
    ↥(PolygonClass (TopCat.of (Dart E → UnitSphere)) (stripLabels L U)) → Kˣ := by
  subst L
  exact compactPhysicalClassWeight G φ hR hs edge tag f hU

private theorem compositionPhysicalWeight_add (hL : L = G.vertexConstraint)
    (hU : U = nativeTraceEndUpperSupport hR hs edge tag)
    (x y : ↥(PolygonClass (TopCat.of (Dart E → UnitSphere)) (stripLabels L U))) :
    compositionPhysicalWeight G φ hR hs edge tag f hL hU (x + y) =
      compositionPhysicalWeight G φ hR hs edge tag f hL hU x *
      compositionPhysicalWeight G φ hR hs edge tag f hL hU y := by
  subst L
  change compactPhysicalClassWeight G φ hR hs edge tag f hU (x + y) =
    compactPhysicalClassWeight G φ hR hs edge tag f hU x *
    compactPhysicalClassWeight G φ hR hs edge tag f hU y
  unfold compactPhysicalClassWeight
  rw [map_add, map_add, map_add, neg_add]
  simp only [stripWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Both directed weights use the very same middle chord. Its gauge
cancels in units, before any summation or passage to characteristic two. -/
theorem Tail.eventually_read_product_weight
    {p : R.Matched} {W : CompactCompositionFrames.Family p δ}
    (q : Tail W) (hl : IsClosed R.lower) (hu : IsClosed R.upper)
    (hL : R.lower = G.vertexConstraint)
    (hU : R.upper = nativeTraceEndUpperSupport hR hs edge tag)
    (d : R.Outer → Kˣ) (m : R.Middle → Kˣ) :
    let χ := compositionPhysicalWeight G φ hR hs edge tag f hL hU
    ∀ᶠ T : ℝ in atTop, ∀ h : q.start ≤ T,
      d p.output * χ (q.readClass T h) * (d p.input)⁻¹ =
        (d p.output * χ p.left.polygonClass * (m p.chord)⁻¹) *
        (m p.chord * χ p.right.polygonClass * (d p.input)⁻¹) := by
  intro χ
  filter_upwards [q.eventually_read_class_sum hl hu] with T he
  intro h
  have hm : χ (p.left.polygonClass + p.right.polygonClass) =
      χ p.left.polygonClass * χ p.right.polygonClass :=
    compositionPhysicalWeight_add G φ hR hs edge tag f hL hU _ _
  rw [he h, hm]
  simp only [mul_assoc, inv_mul_cancel_left]

end Physical

end JainFirst.Unconditional.CompactCompositionCoverage

/-- info: 'JainFirst.Unconditional.CompactCompositionCoverage.Tail.eventually_read_class_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactCompositionCoverage.Tail.eventually_read_class_sum

/-- info: 'JainFirst.Unconditional.CompactCompositionCoverage.Tail.eventually_read_product_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactCompositionCoverage.Tail.eventually_read_product_weight
