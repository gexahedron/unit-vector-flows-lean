module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointFactor
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointLocal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointNative

/-!
# The local zero chart of a retained moving section

The neighbourhood on the native side is open in parameters and in
the entire physical map. The completed state on the other side uses
the original planes even when the neck varies.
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

private local instance movingLocalChartStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingLocalChartStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

local notation "lower" t:max =>
  (fun c ↦ cobordismFixedBoundaryLower (profile W forward t c) K₀)
local notation "upper" => (fun _ : ChordInterval ↦ range j₁)

/-- A homeomorphism with both parameters and the physical map fixed. -/
def JointZeroChart (Ψ : State × Parameter → Y) : Prop :=
  ∃ (N : Set (State × Parameter)) (O : Set (Parameter × C(Square, Target))),
    IsOpen N ∧ (0,p₀) ∈ N ∧ N ⊆ C.tube.region ×ˢ movingNeckNeighborhood p₀.1 ∧
    IsOpen O ∧ (p₀,u.map) ∈ O ∧
    ∃ e : {x : State × Parameter // x ∈ N ∧ Ψ x = 0} ≃ₜ
      {y : Parameter × C(Square, Target) // y ∈ O ∧
        ∃ v : ContinuationStrip (datum y.1) (lower y.1.1) upper input output, v.map = y.2},
      ∀ x, (e x).val = (x.val.2,(S x.val.2.1).map x.val.1)

/-- The chart can be built on any retained section with these readouts.
In particular the choice at the identity face is preserved. -/
theorem jointZeroChart
    (hω : form.IsNondegenerate)
    (Ψ : State × Parameter → Y) (L : State →L[ℝ] Y)
    (hCont : ContinuousOn Ψ (C.tube.region ×ˢ (univ : Set Parameter)))
    (hD : HasFDerivAt (fun b ↦ Ψ (b,p₀)) L 0)
    (hCore : ∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b,q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • (S q.1).frame b z
        (continuationNativeResidual (datum q) ((S q.1).map b) z))
    (hZero : ∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b,q) = 0 ↔ ∀ z ∈ Floer.openStrip,
        continuationNativeResidual (datum q) ((S q.1).map b) z = 0)
    (hWeak : ∀ b ∈ C.tube.region, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b,q) = 0 → ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
      SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
        (S q.1).continuationPrincipalInFrame (datum q) z ξ
          (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
        (S q.1).continuationZerothResidualInFrame (datum q) z ξ = 0)
    (hFred : L.IsFredholm)
    (hδ : 0 < δ)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    (hEnd : ∀ q : Parameter, ∀ v : ContinuationStrip (datum q)
      (lower q.1) upper input output, ContinuationStripFullEndJets v δ)
    (hj₀ : ∀ t, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 t) K₀)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hTrack : ∀ T : ℝ, ∃ g : ℝ × N₀ → Target,
      ContMDiff (𝓘(ℝ).prod I₀) I ∞ g ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
        (ModelWithCorners.prod 𝓘(ℝ, ℂ) I) ∞
        (NativeSelectedContinuationZeroCharts.boundaryTrackGraph g) ∧
      (∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s,p))) ∧
      ∀ s, range (fun p ↦ g (s,p)) = (lower T) (stripParameter s)) :
    C.JointZeroChart Kplus Kminus bplus bminus p₀ Ψ := by
  let : CompleteSpace (StripW1p δ C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨B,F,hB,hF,hBL,hFactor⟩ :=
    C.exists_local_value_factorization Kplus Kminus bplus bminus p₀ hω Ψ L hCont hD hCore
  let native (y : Parameter × C(Square, Target)) : Prop :=
    ∃ v : ContinuationStrip (datum y.1) (lower y.1.1) upper input output, v.map = y.2
  have hNative : ∀ x ∈ C.tube.region, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (x,q) = 0 → native (q,(S q.1).map x) := by
    intro x hx q hq hz
    obtain ⟨g,hg,hEmb,hLag,hRan⟩ := hTrack q.1
    exact (C.native_of_completed_zero Kplus Kminus bplus bminus hω hj₁ hδ (hEnd p₀ u)
      hIn hOut hx hq g hg hEmb hLag hRan (hWeak x hx q hq hz)
      (fun hc ↦ (hZero x hc q hq).mp hz)).2
  have hRecover : ∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀,u.map) ∈ O ∧ ∀ y ∈ O, native y → y.1 ∈ movingNeckNeighborhood p₀.1 →
        ∃ x ∈ C.tube.region, ‖C.tube.fullBoundedValue x‖ < r ∧
          (y.1,(S y.1.1).map x) = y ∧ Ψ (x,y.1) = 0 := by
    intro r hr
    obtain ⟨O,hO,ho,_,hCov⟩ := C.exists_joint_coverage p₀.2 hj₀ hIn hOut (hEnd p₀ u) r hr
    refine ⟨O,hO,ho,?_⟩
    rintro y hy ⟨v,hv⟩ hq
    have hm : (y.1,v.map) ∈ O := by simpa only [hv, Prod.mk.eta] using hy
    obtain ⟨x,hx,hc,hrx,hMap⟩ := hCov y.1 v (hEnd y.1 v) hm
    refine ⟨x,hx,hrx,Prod.ext rfl (hMap.trans hv),(hZero x hc y.1 hq).mpr ?_⟩
    intro z hz
    rw [hMap]
    exact v.equation z hz
  have hMap0 : (S p₀.1).map 0 = u.map := by
    rw [relativeMovingTube_map_reference,C.map_zero]
  exact exists_joint_nativeZero_homeomorph_of_local_factorization
    L C.tube.fullBoundedValue hFred.isClosed_range hFred.finite_ker
    (C.tube.fullBoundedValue_injective hδ.le).injOn Ψ B F p₀ Ω
    (isOpen_ball.prod isOpen_univ) ⟨mem_ball_self C.tube.radius_pos,mem_univ _⟩
    hB hF hBL C.tube.region C.tube.region_isOpen C.tube.zero_mem_region
    (movingNeckNeighborhood p₀.1) (isOpen_Ioo.preimage continuous_fst)
    (mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)) hFactor
    (fun q x ↦ (S q.1).map x) u.map hMap0 (C.physicalMap_continuousOn _)
    native hNative hRecover (C.exists_joint_readout p₀.2)

end MovingReferenceReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
