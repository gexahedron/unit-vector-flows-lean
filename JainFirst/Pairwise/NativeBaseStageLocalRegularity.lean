module

public import JainFirst.Pairwise.TrineSpatialSectionHeight
public import JainFirst.Pairwise.TrineSpatialCenteredRegularity
public import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
import all JainFirst.Pairwise.TrineSpatialSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips

/-!
# Exact-centre local sections at the retained base-stage weight

The local selector's existing acceptance and off-centre witnesses give
realized full-state sections centred at every literal local strip. Both
stationary and arbitrary-index nonstationary strips are covered at the
same accepted weight. No product regularity or smaller weight is assumed.
This is the factor input for native base-stage product realization; it
does not assert that the graph product has been geometrically realized.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every actual local strip of the retained packet has an exact-map
realized full-state section with onto derivative at the retained weight.
The two analytic inputs are literal fields already returned together by
the local selector, rather than a new product-regularity assumption. -/
theorem exists_local_exactCentre_regularSection
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) input output),
      u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : Strip (F.data aL) input output) :
    ∃ c : StripSectionChart (F.data aL) input output 4 δ,
      c.SectionRealized (F.data aL) input output (trineArcBrane false) (trineArcBrane true) ∧
      ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
        HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
        Surjective (fderiv ℝ c.sectionMap b) := by
  classical
  rcases hAcc with ⟨_, hδ, _, _, _, _, _, _, _, _, hStationary⟩
  by_cases hu : u.Nonstationary
  · obtain ⟨r⟩ := hOff input output u hu
    obtain ⟨T, _, background, hJet, hSection, _, _⟩ :=
      exists_trineHeight_originalFullSection ε hε hπ (F.data aL)
        (F.height aL) (F.roundEnds aL) input output u δ hδ
    obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, _, hReal, hFD, _⟩ := hSection
    refine ⟨S.spatialSectionChart background U hU _ _ hG hF (F.data aL) input output,
      hReal, 0, S.zero_mem_core, hMap, ?_, hFD.differentiableAt.hasFDerivAt, ?_⟩
    · exact S.spatialSection_zero background U hU _ _ hG hF
    · exact r.centered_derivative_onto T S hδ.le hTube hMap
        background hJet U hU hG hF hBg
  · obtain ⟨c, hReal, b, hb, hMap, hZero, hFD, _, hOnto, _⟩ :=
      hStationary input output u hu
    exact ⟨c, hReal, b, hb, hMap, hZero, hFD, hOnto⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_local_exactCentre_regularSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_local_exactCentre_regularSection
