module

public import JainFirst.Unconditional.ContinuationJets.CentralFixed
public import JainFirst.Unconditional.ContinuationJets.CentralMoving
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedCylinder

/-!
# Original paper geometry for central physical jets

The compact adapter uses the original nondegenerate brane presentations and
the two closed supports. The moving adapter supplies the actual outgoing
graph brane, upper brane, properness, and prescribed gauge for either moving
direction. Neither adapter changes a physical map, selects new frames, or
adds a gradient/convergence conclusion as a hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue
  ContinuationCentralSmallEnergy ContinuationCentralEquationPassage
  JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Compact

variable {E : Type} [Fintype E]

local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

/-- The original compact branes provide the graph geometry. Closedness is
kept explicit here because it is not a field of `NondegenerateEnd`; the
paper's actual supports supply it. The sequence maps are unchanged. -/
theorem compact_native_jets_of_nondegenerateEnd
    {D : ContinuationData form} {A : StripData form} {L₀ L₁ : Set M}
    (frame : NondegenerateEnd A L₀ L₁) (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {v : R2 → M} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) Floer.closedStrip) atTop Q := by
  let _ : frame.low.model.Boundaryless := frame.low_boundaryless
  let _ : frame.high.model.Boundaryless := frame.high_boundaryless
  let _ : IsManifold frame.low.model ∞ frame.low.carrier := frame.low_manifold
  let _ : IsManifold frame.high.model ∞ frame.high.carrier := frame.high_manifold
  have hLow : IsClosed (range frame.low.embedding) := by
    change IsClosed frame.low.support
    rw [frame.low_support]
    exact hc₀
  have hHigh : IsClosed (range frame.high.embedding) := by
    change IsClosed frame.high.support
    rw [frame.high_support]
    exact hc₁
  let u' (n : ℕ) : ContinuationStrip D
      (fun _ ↦ range frame.low.embedding) (fun _ ↦ range frame.high.embedding) input output :=
    { map := (u n).map
      atOutput := (u n).atOutput
      atInput := (u n).atInput
      atLower := fun s ↦ by
        change (u n).map (s, chordStart) ∈ frame.low.support
        rw [frame.low_support]
        exact (u n).atLower s
      atUpper := fun s ↦ by
        change (u n).map (s, chordFinish) ∈ frame.high.support
        rw [frame.high_support]
        exact (u n).atUpper s
      smooth := (u n).smooth
      equation := (u n).equation
      finiteEnergy := (u n).finiteEnergy }
  exact compact_native_jets_of_locallyUniformly
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    frame.nondegenerate.1 frame.nondegenerate.2.1 hLow hHigh u' hv hval

end Compact

section Moving

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD

/-- The complete original moving comparison geometry discharges every
graph-geometric premise. Both moving directions, all stored family members,
and arbitrary full native endpoint paths are covered. -/
theorem selected_moving_jets_of_locallyUniformly
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (a : Dart E → Vec3) (A : StripData form)
    (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s a A forward)
    (b : HilbertParameters)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip (K.family.data b)
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
        G edge hRef upper hUpper W a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input output)
    {v : R2 → M} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) Floer.closedStrip) atTop Q := by
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let P := originalHeightData hRef upper hUpper a (∅, false)
  let Q := compactSupport edge (originalMovedLower G hRef upper hUpper a)
  let L₀ := lowerBrane G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1))
  let U := upperBrane edge hR s
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : U.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold U.model ∞ U.carrier := upperBrane_isManifold edge hR s
  have hLagL : hf.IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge P _
  have hLagU : hf.IsLagrangianEmbedding U.model U.embedding := upperBrane_isLagrangian edge hR s
  have hCL : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1))).isClosedMap.isClosed_range
  have hCU : IsClosed (range U.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRangeL : range L₀.embedding = cobordismFixedBoundaryLower W.outgoingProfile Q := by
    rw [show range L₀.embedding = L₀.support from rfl, lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅, false)]
    rfl
  exact native_moving_jets_of_locallyUniformly W forward hf (K.family.data b)
    hLagL hLagU hCL hCU hRangeL u hv hval

end Moving

end JainFirst.Unconditional.ContinuationJets
