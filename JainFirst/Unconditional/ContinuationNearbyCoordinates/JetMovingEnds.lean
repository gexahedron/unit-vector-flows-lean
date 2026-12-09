module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets

/-! The exact rate witness of each retained cylindrical end supplies its
native end theorem on the full edge-first ambient manifold. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] {a : Dart E → Vec3}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance movingEndpointTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingEndpointTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- A retained actual cylindrical end-rate certificate applies on either
exact collar of any native continuation datum, with the original branes. -/
theorem movingEndpointEndJets_of_actualRates
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (Up : Finset E × Bool → SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
    (s : Finset E) (Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile) {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (hRates : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR) (a := a)
      hRef Up hUp s Datum hp δ) :
    EndpointEndJets Datum
      (lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false)) hp).support
      (upperBrane edge hR s).support δ := by
  let P₀ := originalHeightData hRef Up hUp a (∅, false)
  let LB := lowerBrane G φ edge P₀ hp
  let UB := upperBrane edge hR s
  let _ : LB.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : IsManifold LB.model ∞ LB.carrier := lowerBrane_isManifold G φ edge P₀ hp
  let _ : UB.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold UB.model ∞ UB.carrier := upperBrane_isManifold edge hR s
  let hSymp := SmoothTwoForm.IsSymplectic.prod
    cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic (RemainingDart edge))
  intro K lower upper input output out s₀ hExact hLow hUpCollar u g hg
  obtain ⟨x, y, hx, hy, W, hδW⟩ := hRates g out
  exact ⟨W.rate, W.rate_pos, hδW,
    exists_zeroHContinuation_endJets_of_witness hSymp hZero rfl rfl
      (lowerBrane_isLagrangian G φ edge P₀ hp) (upperBrane_isLagrangian edge hR s)
      out hExact hLow hUpCollar u g hg hx hy W⟩

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

/-- The literal original selected member supplies its endpoint theorem at
the retained weight, for either prescribed test profile. -/
theorem selectedMovingEndpointEndJets
    {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily hRef Up hUp a U}
    (hQ : EndMembers G φ edge hRef Up hUp hR a U Q)
    (W : NativeCylindricalTestWindow hR) (s : Finset E)
    {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile) {δ : ℝ}
    (hRates : EdgeMemberSpectralRateWeight hQ W s hp δ)
    (p b : HilbertParameters) :
    EndpointEndJets (retainedData hQ W p s b)
      (lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false)) hp).support
      (upperBrane edge hR s).support δ := by
  exact movingEndpointEndJets_of_actualRates hRef Up hUp s (retainedData hQ W p s b) hp
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g out ↦ (hRates p b g).2 out)

end JainFirst.Unconditional.ContinuationNearbyCoordinates
