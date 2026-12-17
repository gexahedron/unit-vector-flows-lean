module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-! The original common-weight certificates discharge every compact
endpoint supplier, including the empty stage and the selected end members. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σₛ" => sphereProductForm D
local notation "hσₛ" => sphereProductForm_isSymplectic D

/-- Every ordinary endpoint uses its original admissible weight, including
the protected empty stage. -/
theorem ordinaryEndpointEndJets {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ) :
    EndpointEndJets (P.data s) G.vertexConstraint (edgeStage s) δ := by
  intro K lower upper input output out s₀ hExact hLow hUp u g hg
  exact ordinaryStage_endJetsAt G φ P s hOrd out hExact hLow hUp u g hg

/-- The literal final-time ordinary endpoint has the same selected rate
certificate. No physical chord or boundary set is substituted. -/
theorem ordinaryFinalEndpointEndJets {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ) :
    EndpointEndJets (chordFinalFrameData (P.data s) hσₛ)
      (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s) δ := by
  intro K lower upper input output out s₀ hExact hLow hUp u g hg
  exact ordinaryStage_finalFrame_endJetsAt G φ P s hOrd out hExact hLow hUp u g hg

/-- Physical cylindrical endpoint at the original seed height datum. -/
theorem cylindricalPhysicalEndpointEndJets (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a : D → Vec3)
    (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ) :
    EndpointEndJets (originalHeightData hRef upper hUpper a i) G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support δ := by
  intro K lower upperTrack input output out s₀ hExact hLow hUp u g hg
  exact cylindricalCompact_physical_endJetsAt G φ edge hRef upper hUpper hR a i hCyl
    out hExact hLow hUp u g hg

/-- Final-time cylindrical endpoint with its original full end chord. -/
theorem cylindricalFinalEndpointEndJets (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a : D → Vec3)
    (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ) :
    EndpointEndJets (originalFinalData hRef upper hUpper a i)
      (chordFinalLower (originalHeightData hRef upper hUpper a i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support δ := by
  intro K lower upperTrack input output out s₀ hExact hLow hUp u g hg
  exact cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR a i hCyl
    out hExact hLow hUp u g hg

/-- Every actual retained compact end member uses its own unchanged rate
witness, rather than the rate of the seed member. -/
theorem selectedCompactEndpointEndJets (edge : E)
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    {δ : ℝ}
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool) :
    EndpointEndJets (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support δ := by
  intro K lower upperTrack input output out s₀ hExact hLow hUp u g hg
  exact selectedCompact_endJetsAt G φ edge hRate p i out hExact hLow hUp u g hg

end JainFirst.Unconditional.ContinuationNearbyCoordinates
