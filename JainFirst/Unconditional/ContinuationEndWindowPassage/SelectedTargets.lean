module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.PaperInterface
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
import all JainFirst.Unconditional.CrossBlock.Compactness.Cylinder

/-! End-window passage in the two actual native ambient manifolds of the
retained comparison problems. No change to the target or end datum occurs. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace CrossBlock.Confined NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

variable (D : Type) [Fintype D]

local notation "Iₛ" D:max => sphereProductModel D
local notation "Xₛ" D:max => (D → UnitSphere)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

section Datum

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Actual compact sphere-product endpoint. The Hamiltonian need not vanish:
in particular the same theorem applies at the selected nonzero members
and their exact final-time transported branes. -/
theorem sphereProduct_endpoint_window_passage (j₀ : N₀ → Xₛ D) (j₁ : N₁ → Xₛ D)
    {L₀ L₁ : Set (Xₛ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (A : StripData (sphereProductForm D))
    (hL₀ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) {K : Set (Xₛ D)} (hK : IsCompact K) :
    ∃ δ > 0, EscapingEndpointPassageAt A L₀ L₁ K δ := by
  subst L₀ L₁
  exact compact_endpoint_window_passage (sphereProductInclusion_isometry D)
    (sphereProductInclusion_isImmersion D) hL₀ hL₁ hC₀ hC₁ (sphereProductForm_isSymplectic D) hK

/-- Actual noncompact moving-boundary cylinder at either selected end.
The two closed Lagrangian labels and the confined region are unchanged. -/
theorem cylindrical_endpoint_window_passage
    (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
    (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D)) {L₀ L₁ : Set (Xₘ D)}
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (A : StripData (nativeForm D)) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) {K : Set (Xₘ D)} (hK : IsCompact K) :
    ∃ δ > 0, EscapingEndpointPassageAt A L₀ L₁ K δ := by
  subst L₀ L₁
  exact zeroH_endpoint_window_passage (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
    (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion hL₀ hL₁ hC₀ hC₁ hZero hK

variable {R : ℝ} (hR : 0 < R) [hRsmall : Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (D → UnitSphere)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local instance endWindowCylinderTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance endWindowCylinderTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

include hprofile in
/-- Actual cylindrical side labels, with their closedness and Lagrangian
embeddings derived from the retained factor embeddings. -/
theorem cylindrical_literal_endpoint_window_passage (A : StripData (nativeForm D))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁
      (Q : N₁ → (D → UnitSphere)))
    {K : Set (Xₘ D)} (hK : IsCompact K) :
    ∃ δ > 0, EscapingEndpointPassageAt A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K δ :=
  cylindrical_endpoint_window_passage D (cobordismFixedBoundaryLowerEmbedding hprofile P)
    (cobordismFixedBoundaryUpperEmbedding hR Q) (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
    (cobordismFixedBoundaryUpperEmbedding_range hR Q) A hZero
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁)
    (CrossBlock.isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed₀)
    (isClosed_cobordismFixedBoundaryUpper_literal D hR Q hClosed₁) hK

end Datum

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.sphereProduct_endpoint_window_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.sphereProduct_endpoint_window_passage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.cylindrical_endpoint_window_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.cylindrical_endpoint_window_passage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.cylindrical_literal_endpoint_window_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.cylindrical_literal_endpoint_window_passage
