module

public import JainFirst.Unconditional.ContinuationChordEnds.Paper
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment
import Mathlib.Tactic.Linarith

/-!
# Chord-end completion at one held finite compact neck

Both signed ends are the original based datum A. The exact collars of the
relative family have edges -τ and τ+1. Use the common radius τ+1, including
τ=0, without replacing the relative family by either directed continuation.
No puncture filling, limit extraction or uniform estimate is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Analysis (HilbertParameters)
open JainFirst.Pairwise.NativeRelativeContinuation (selectedCompactRelativeData selectedCompactRelativeData_ends)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000

section Held

variable {E : Type} [Fintype E]

/-- At the given member, any smooth finite-energy level on the original
two branes has the full A end at each sign. -/
theorem finite_held_limitLevelsComplete
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters) {τ : ℝ} (hτ : 0 ≤ τ)
    {L₀ L₁ : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    [L₀.model.Boundaryless] [IsManifold L₀.model ∞ L₀.carrier]
    [L₁.model.Boundaryless] [IsManifold L₁.model ∞ L₁.carrier]
    (hreg : EndpointRegime (sphereProductForm_isSymplectic (Dart E)) A L₀ L₁)
    (hc₀ : IsClosed L₀.support) (hc₁ : IsClosed L₁.support)
    {low high : Set (Dart E → UnitSphere)}
    (hl : L₀.support = low) (hh : L₁.support = high) :
    LimitLevelsComplete (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) (fun _ ↦ high) A A low high low high := by
  subst low high
  obtain ⟨hneg,hpos⟩ := selectedCompactRelativeData_ends Qf Qr bf br c hτ
  have hn : (selectedCompactRelativeData Qf Qr bf br τ c).ExactOnStripData A
      (Iic (-(τ + 1))) :=
    exactOnStripData_mono hneg (fun s hs ↦ show s ≤ -τ by
      linarith [show s ≤ -(τ + 1) from hs])
  intro v hv hEq hlo hhi hcpt hfin
  exact exists_continuationStrip_of_limitLevel (sphereProductForm_isSymplectic (Dart E))
    (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    (selectedCompactRelativeData Qf Qr bf br τ c)
    (fun _ ↦ L₀.support) (fun _ ↦ L₁.support)
    hreg hreg hc₀ hc₁ hc₀ hc₁ (τ + 1) hn hpos
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rfl rfl rfl rfl hv hEq hlo hhi hcpt hfin

end Held

section Selected

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

/-- T: the two outer ends are the same ordinary stage, not the middle image. -/
theorem finite_ordinary_limitLevelsComplete
    {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (P.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (P.data s))
    (bf br c : HilbertParameters) {τ : ℝ} (hτ : 0 ≤ τ) :
    LimitLevelsComplete (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s)
      (P.data s) (P.data s) G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s) := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := stageBrane_boundaryless (E := E) s
  have := stageBrane_isManifold (E := E) s
  exact finite_held_limitLevelsComplete Qf Qr bf br c hτ (ordinaryStage_endpointRegime G φ P s)
    (vertexBrane_support_isClosed G φ) (stageBrane_support_isClosed s)
    (vertexBrane_support_eq (G := G) (φ := φ)) (nativeStageBrane_support s)

/-- U and O: retain the selected physical member and the literal indexed trace
brane. This needs no endpoint certificate for the middle datum B. -/
theorem finite_selected_limitLevelsComplete
    {edge : E} {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters) {τ : ℝ} (hτ : 0 ≤ τ) :
    LimitLevelsComplete (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      (Q.data p i) (Q.data p i)
      G.vertexConstraint (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support
      G.vertexConstraint (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := traceBrane_boundaryless (hR := hR) (edge := edge) i
  have := traceBrane_isManifold (hR := hR) (edge := edge) i
  exact finite_held_limitLevelsComplete Qf Qr bf br c hτ
    (cylindricalCompactEnd_endpointRegime G φ hR (Fact.out (p := R < 1 / 8)) edge
      (Q.data p i) i (hQ p i).2.2.2.2.2.1)
    (vertexBrane_support_isClosed G φ)
    (traceEndBrane_support_isClosed hR (Fact.out (p := R < 1 / 8)) edge i)
    (vertexBrane_support_eq (G := G) (φ := φ)) rfl

end Selected

end JainFirst.Unconditional.ContinuationChordEnds

/-- info: 'JainFirst.Unconditional.ContinuationChordEnds.finite_held_limitLevelsComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationChordEnds.finite_held_limitLevelsComplete

/-- info: 'JainFirst.Unconditional.ContinuationChordEnds.finite_ordinary_limitLevelsComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationChordEnds.finite_ordinary_limitLevelsComplete

/-- info: 'JainFirst.Unconditional.ContinuationChordEnds.finite_selected_limitLevelsComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationChordEnds.finite_selected_limitLevelsComplete
