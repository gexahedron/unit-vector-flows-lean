module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

/-! Specialization of the exact completed nonlinear equation to one
original selected cylindrical matching pair, at its original positive
weight and at the original rate. All finite coefficients are obtained
from the actual selected component geometry, not an external section. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
set_option quotPrecheck false in
local notation "nativeForm" D:max => (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundarySelectedEquationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "inc" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "fam" => family D j₀ j₁ hRange₀ hRange₁ selection
set_option quotPrecheck false in
local notation "pOf" u:max => cobordismFixedBoundaryTracePlanes j₀ j₁ (Strip.map u) (fam u).frame.frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
set_option quotPrecheck false in
local notation "feat" u:max => (cobordismFixedBoundaryFeature inc (Strip.map u) (fam u).frame.matrix)
set_option quotPrecheck false in
local notation "Pcert" u:max => MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u (fam u).frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) (fam u).reference

/-- On the supplied original centred middle chart (in the original native
fibre model), the very same selected pair has the exact completed
nonlinear pregluing equation at the selected δ. Both original component
weighted certificates and both coefficient readout domains are exposed
for the subsequent three-patch comparison. -/
theorem exists_selected_original_cylindrical_preglue_equation
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    (B : Bool → Submodule ℝ Fibre) :
    ∃ (C₀ : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
      (C₁ : CobordismFixedBoundarySpatialSectionData A (fam v).tube δ (pOf v))
      (eL eR : Fibre ≃L[ℝ] Fibre) (O₀ : Set Ambient) (ν₀ : Ambient → Xₘ D)
      (O₁ : Set Ambient) (ν₁ : Ambient → Xₘ D) (rChart : ℝ),
      let f₀ := FeatureReadout.readout inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀
      let f₁ := FeatureReadout.readout inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁
      let U₀ := FeatureReadout.domain inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀ O₀
      let U₁ := FeatureReadout.domain inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁ O₁
      (Pcert u) C₀ ∧ Function.Surjective C₀.linearization ∧
        (Pcert v) C₁ ∧ Function.Surjective C₁.linearization ∧
        0 < rChart ∧ ball (0 : Fibre) rChart ⊆ ψ.target ∧
        IsOpen U₀ ∧ IsOpen U₁ ∧ ContDiffOn ℝ ∞ f₀ U₀ ∧ ContDiffOn ℝ ∞ f₁ U₁ ∧
        (∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → f₀ ((feat u) q,x) = ψ ((fam u).tube.tube (q,x))) ∧
        (∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → f₁ ((feat v) q,x) = ψ ((fam v).tube.tube (q,x))) ∧
        (∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → ((feat u) q,x) ∈ U₀ →
          (fam u).tube.tube (q,x) ∈ ψ.source) ∧
        (∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → ((feat v) q,x) ∈ U₁ →
          (fam v).tube.tube (q,x) ∈ ψ.source) ∧
        ∃ N : CompactNeckBall (feat u) (feat v) f₀ f₁ U₀ U₁ eL eR
          (fam u).tube.radius (fam v).tube.radius rChart,
          RetainedNeckCompletedEquation C₀ C₁ ψ eL eR B N := by
  obtain ⟨C₀,hC₀,hReg₀⟩ := hReg.2.2 u
  obtain ⟨C₁,hC₁,hReg₁⟩ := hReg.2.2 v
  obtain ⟨eL,eR,O₀,ν₀,O₁,ν₁,rChart,hrChart,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,
    hSource₀,hSource₁,⟨N⟩⟩ :=
    exists_selected_original_compactNeckBall D j₀ j₁ hRange₀ hRange₁ selection hZero u v ψ hx hZeroψ
  obtain ⟨K,trim,hK,_,hKF,hKM⟩ :=
    exists_selected_compact_growingNeck_timedJets D j₀ j₁ hRange₀ hRange₁ selection hZero u v N
  refine ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,hC₀,hReg₀,hC₁,hReg₁,hrChart,hChart,
    hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,N,?_⟩
  apply exists_retained_neck_completedEquation C₀ C₁ ψ eL eR B N u.smooth v.smooth hU₀ hU₁
    hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hReg.1.le K trim hK hKF hKM
  exact fun ε hε ↦ selected_originalRate_weighted_source_small D j₀ j₁ hRange₀ hRange₁ selection
    hZero hηr hReg u v ψ hx hZeroψ hε

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_preglue_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_preglue_equation
