module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGlobalCompactification
public import JainFirst.Pairwise.NativeCylindricalWeightBoundaryParity
public import JainFirst.Pairwise.NativeCylindricalWeightExtension
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGlobalCompactification
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrierTopology

/-! The original weight is continuous on the actual native compactification:
on the interior use the native quotient label, and on a face use the
product on its prescribed pair of original rigid representatives. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalWeightedBoundary

open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness JainFirst.Unconditional.Gluing
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false
set_option Elab.async false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryGlobalFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


local notation "Point" => (ℝ × ℝ)

local notation "Q" input:max output:max d:max => (selectedCylindricalIndexQuotient
  D j₀ j₁ hRange₀ hRange₁ selection input output d)


local notation "Interior" input:max output:max => (SelectedCylindricalIndexTwoInterior
  D j₀ j₁ hRange₀ hRange₁ selection input output)
local notation "Faces" input:max output:max => (SelectedCylindricalIndexTwoFaces
  D j₀ j₁ hRange₀ hRange₁ selection input output)

/-- For the actual selected index-two compactification, an original
locally constant quotient weight and its prescribed-pair limiting law
give zero total boundary weight in characteristic two. -/
theorem sum_native_pair_weights_eq_zero
    {K : Type*} [CommRing K] [CharP K 2] [TopologicalSpace K] [DiscreteTopology K]
    (weight : ∀ i o : HamiltonianChord A L₀ L₁, Floer.StripModuli i o → K)
    {input output : HamiltonianChord A L₀ L₁} [Fintype (Faces input output)]
    (hCompactification : SelectedCylindricalIndexTwoCompactificationAt
      D j₀ j₁ hRange₀ hRange₁ selection input output)
    (hInterior : Continuous (weight input output))
    (hProduct : ∀ {mid : HamiltonianChord A L₀ L₁}
      (w : ℕ → Strip A input output) (hw : ∀ n, (w n).Nonstationary)
      (_hIndex : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
      (u : Strip A mid output) (v : Strip A input mid) (hu : u.Nonstationary) (hv : v.Nonstationary),
      StripBrokenConverges A w u v →
        ∀ᶠ n in atTop, weight input output (stripPoint A input output ⟨w n,hw n⟩) =
          weight mid output (stripPoint A mid output ⟨u,hu⟩) *
            weight input mid (stripPoint A input mid ⟨v,hv⟩)) :
    ∑ p : Faces input output,
      weight p.1 output p.2.1.val * weight input p.1 p.2.2.val = 0 := by
  classical
  let Y := Interior input output
  let F := Faces input output
  obtain ⟨top,charts,hComp,hT₂,hFirst,hOpen,_,hBoundary,hSeq⟩ := hCompactification
  let : TopologicalSpace (Y ⊕ F) := top
  let : ChartedSpace (EuclideanHalfSpace 1) (Y ⊕ F) := charts
  let : CompactSpace (Y ⊕ F) := hComp
  let : T2Space (Y ⊕ F) := hT₂
  let : FirstCountableTopology (Y ⊕ F) := hFirst
  let wI (q : Y) := weight input output q.val
  let wF (p : F) := weight p.1 output p.2.1.val * weight input p.1 p.2.2.val
  let w := Sum.elim wI wF
  have hw : Continuous w := by
    refine continuous_of_interior_and_boundary_sequences hOpen w
      (hInterior.comp continuous_subtype_val) ?_
    intro b q hlim
    obtain ⟨u,v,hu,hv,hU,hV,hLimit⟩ := (hSeq q (Sum.inr b)).1 hlim
    choose z hz hIdx hRep using fun n ↦ (q n).property
    let reps (n : ℕ) : {w : Strip A input output // w.Nonstationary} := ⟨z n,hz n⟩
    have hBroken : StripBrokenConverges A z u v := hLimit.read_on reps hRep
    filter_upwards [hProduct z hz hIdx u v hu hv hBroken] with n hn
    change weight input output (q n).val = weight b.1 output b.2.1.val * weight input b.1 b.2.2.val
    rwa [hRep n, hU, hV] at hn
  exact weight_sum_eq_zero Sum.inr Sum.inr_injective hBoundary w hw

end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.sum_native_pair_weights_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.sum_native_pair_weights_eq_zero
