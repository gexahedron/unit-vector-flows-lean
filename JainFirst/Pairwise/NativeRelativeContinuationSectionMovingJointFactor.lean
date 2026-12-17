module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor

/-!
# Local value factorization of the retained moving section

The chosen section need not expose the particular extension of its
coefficients. The physical core readout determines it on the whole
tube region at each nearby parameter, including its state derivative.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR} {forward : Bool}
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

  {j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere))} {j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {A : StripData form} {O K' : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K')
  (bplus bminus : HilbertParameters)
  {input output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {u : ContinuationStrip (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
    (fun _ ↦ range j₁) input output} {δ : ℝ}

namespace MovingReferenceReadout

variable (C : MovingReferenceReadout W forward j₀ j₁ K₀ p₀.1 u δ)

local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "State" => StripW1p δ C.planes 4
local notation "S" t:max => relativeMovingTube W forward C.tube (Prod.fst p₀) t
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "datum" q:max => translatedData Kplus Kminus bplus bminus (q).1 (q).2
local notation "Y" => StripLp (E := Fibre) 4
local notation "Values" => Point →ᵇ Fibre
local notation "Ω" => Set.prod (ball (0 : Values) C.tube.radius) (univ : Set Parameter)

private local instance movingLocalFactorStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingLocalFactorStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace


private local instance movingJointFactorFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
private local instance movingJointFactorDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
-- Keep the same canonical Module structures visible to the finite-dimensional
-- instance targets, as at the one-end coefficient supplier.
private local instance movingJointFactorDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (movingJointFactorDerivativeNormedSpace (D := D)).toModule
private local instance movingJointFactorJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Factor the supplied section on its own open set by its observed values.
The operator at the center is the given state derivative. -/
theorem exists_local_value_factorization
    (hω : form.IsNondegenerate)
    (Ψ : State × Parameter → Y) (L : State →L[ℝ] Y)
    (hCont : ContinuousOn Ψ (C.tube.region ×ˢ (univ : Set Parameter)))
    (hD : HasFDerivAt (fun b ↦ Ψ (b,p₀)) L 0)
    (hCore : ∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b,q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • (S q.1).frame b z
        (continuationNativeResidual (datum q) ((S q.1).map b) z)) :
    ∃ (B : Values × Parameter → State →L[ℝ] Y) (F : Values × Parameter → Y),
      ContinuousOn B Ω ∧ ContinuousOn F Ω ∧ B (0,p₀) = L ∧
      ∀ x ∈ C.tube.region ×ˢ movingNeckNeighborhood p₀.1,
        Ψ x = B (C.tube.fullBoundedValue x.1,x.2) x.1 + F (C.tube.fullBoundedValue x.1,x.2) := by
  obtain ⟨G,F,hG,hF,hGn,hFn⟩ :=
    moving_coefficients_of_retained_readout W forward hω Kplus Kminus bplus bminus
      C.tube p₀.1 C.readout C.readout_smooth C.clock C.clock_smooth C.feature
      C.feature_smooth C.clock_eq C.readout_eq C.background C.backgroundDomain
      C.background_mem C.background_jet C.coefficientDomain
  let Φ : State × Parameter → Y := C.tube.spatialRelativeSection
    C.background C.backgroundDomain C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)
  obtain ⟨hSmooth,hState,hRead,_,_⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus C.tube p₀ u C.map_zero
      C.background C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  have he (q : Parameter) (hq : q ∈ movingNeckNeighborhood p₀.1) :
      EqOn (fun b ↦ Ψ (b,q)) (fun b ↦ Φ (b,q)) C.tube.region := by
    have hc : EqOn (fun b ↦ Ψ (b,q)) (fun b ↦ Φ (b,q)) C.tube.core := by
      intro b hb
      exact Lp.ext ((hCore b hb q hq).trans (hRead b hb q hq).2.symm)
    exact hc.of_subset_closure
      (hCont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hb ↦ ⟨hb,mem_univ _⟩))
      (hSmooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hb ↦ ⟨hb,mem_univ _⟩))
      C.tube.core_subset_region C.tube.region_subset_closure_core
  have hNear : (fun b ↦ Ψ (b,p₀)) =ᶠ[𝓝 (0 : State)] (fun b ↦ Φ (b,p₀)) := by
    filter_upwards [C.tube.region_isOpen.mem_nhds C.tube.zero_mem_region] with b hb
    exact he p₀ (mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)) hb
  obtain ⟨Bop,Fop,hBop,hFop,hBL,hFactor⟩ :=
    C.tube.exists_relativeSection_value_factorization C.background
      C.backgroundDomain C.backgroundDomain_open p₀ G F hG hF C.background_mem (|p₀.1| + 3)
  refine ⟨Bop,Fop,hBop,hFop,?_,?_⟩
  · exact hBL.trans (hState.fderiv.symm.trans (hNear.fderiv_eq.symm.trans hD.fderiv))
  · intro x hx
    exact (he x.2 hx.2 hx.1).trans (hFactor x)

end MovingReferenceReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
