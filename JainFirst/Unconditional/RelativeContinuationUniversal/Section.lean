module

public import JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative
public import JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart

/-!
# Surjectivity of the same original moving relative section

The original joint finite coefficients, their original completed tube and
the actual native zero are retained. The state derivative is read from the
same coefficient witness. The relative columns are read from the full
moving-map and moving-frame derivative. The cokernel argument therefore
applies to the same section at the same weight, without identifying it with
an independently selected comparison chart.

Fredholmness of that precise state operator and the actual free-region visit
are the two geometric inputs. No regular parameter is selected here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  NativeRelativeContinuation NativeRelativeContinuationMoving NativeRelativeContinuationSection
  Unconditional.RelativeContinuationUniversal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "ρ" => Complex.equivRealProdCLM

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "TargetOf(" e ")" => CobordismFixedBoundaryAmbient (e → UnitSphere)
local notation "ModelOf(" e ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel e))
local notation "FibreOf(" e ")" => ((ℂ × (R² × R²)) × (e → R²))
local notation "TargetLpOf(" e ")" => StripLp (E := FibreOf(e)) 4

private local instance movingStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ FibreOf(index)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingStateParameterNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ FibreOf(index)) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {form : SmoothTwoForm ModelOf(Index) TargetOf(Index)} {A : StripData form}
  {O K : Set TargetOf(Index)}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ FibreOf(Index)}
  (S : SpatialStripTube ModelOf(Index) (M := TargetOf(Index)) δ planes) (p₀ : Parameter)
  {lower upper : ChordInterval → Set TargetOf(Index)}
  {input output : C(ChordInterval, TargetOf(Index))}
  (u : ContinuationStrip
    (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) lower upper input output)
  (hMap : S.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Parameter × (Z × FibreOf(Index)) → FibreOf(Index) →L[ℝ] FibreOf(Index))
  (F : Parameter × (Z × FibreOf(Index)) → FibreOf(Index))
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : FibreOf(Index)) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : FibreOf(Index)) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (hGnative : ∀ p ∈ movingNeckNeighborhood p₀.1,
    ∀ z ∈ openStrip, ∀ x ∈ ball (0 : FibreOf(Index)) S.radius,
      G (p, background z, x) =
        (relativeMovingTube (D := Index) W forward S p₀.1 p.1).continuationPrincipalInFrame
          (translatedData Kplus Kminus bplus bminus p.1 p.2) z x)
  (hFnative : ∀ p ∈ movingNeckNeighborhood p₀.1,
    ∀ z ∈ openStrip, ∀ x ∈ ball (0 : FibreOf(Index)) S.radius,
      F (p, background z, x) =
        (relativeMovingTube (D := Index) W forward S p₀.1 p.1).continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p.1 p.2) z x)

local notation "State" => StripW1p δ planes 4

include u hMap hBg hGnative hFnative in
/-- The literal joint state/neck/relative derivative of the supplied
original moving section is onto. Fredholmness refers to that exact state
operator, and the visit refers to that exact native solution. -/
theorem moving_section_surjective_of_fredholm
    (hω : form.IsNondegenerate) (hT : 0 < p₀.1) (left : Bool)
    {Visit : Set ℂ} (hVisitOpen : IsOpen Visit) (hVisitNonempty : Visit.Nonempty)
    (hVisitCore : ∀ z ∈ Visit,
      (if left then z + (p₀.1 : ℂ) else z - (p₀.1 : ℂ)) ∈ sourceCore)
    (hVisit : ∀ z ∈ Visit, stripMap u.map (ρ z) ∈ O)
    (hFred : (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).IsFredholm) :
    let Ψ : State × Parameter → TargetLpOf(Index) :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    Surjective (fderiv ℝ Ψ ((0 : State), p₀)) := by
  dsimp only
  let Ψ : State × Parameter → TargetLpOf(Index) :=
    S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
  let L : State →L[ℝ] TargetLpOf(Index) :=
    S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  let S₀ := relativeMovingTube (D := Index) W forward S p₀.1 p₀.1
  have hMap₀ : S₀.map 0 = u.map := by
    dsimp only [S₀]
    rw [relativeMovingTube_map_reference]
    exact hMap
  obtain ⟨_, Bparam, hDeriv, hParameter⟩ :=
    moving_section_jointAtCenter W forward Kplus Kminus bplus bminus S p₀
      u hMap background U hU G F hG hF hBg hGnative hFnative
  let B : (Λ × Λ) →L[ℝ] TargetLpOf(Index) :=
    Bparam.comp (ContinuousLinearMap.inr ℝ ℝ (Λ × Λ))
  have hState : ∀ b : State, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 +
        S₀.continuationPrincipalInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
        fderiv ℝ (S₀.continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1 :=
    moving_stateDerivative_native W forward Kplus Kminus bplus bminus S p₀
      u hMap background U hU G F hG hF hBg hGnative hFnative
  have hRelative : ∀ dc : Λ × Λ, B dc =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      S₀.frame 0 z (continuationHamiltonianDirection
        (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) u.map
        (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z) := by
    intro dc
    have h := parameterBlock_relative_readout_of_spatialCoefficients
      Kplus Kminus bplus bminus S
      (fun T ↦ relativeContinuationTubeGauge (D := Index) W forward p₀.1 T) p₀
      background U hU hBg F hF (movingNeckNeighborhood p₀.1)
      (movingNeckNeighborhood_mem_nhds p₀) hFnative Bparam hParameter dc
    change Bparam (0, dc) =ᵐ[ν] _
    filter_upwards [h] with z hz
    change Bparam (0, dc) z = Real.exp (δ * |z.1|) •
      S₀.frame 0 z (continuationHamiltonianDirection
        (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) u.map
        (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z)
    calc
      _ = Real.exp (δ * |z.1|) •
          S₀.frame 0 z (continuationHamiltonianDirection
            (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (S₀.map 0)
            (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z) := hz
      _ = _ := congrArg
        (fun v : C(ChordInterval × ChordInterval, TargetOf(Index)) ↦
          Real.exp (δ * |z.1|) •
            S₀.frame 0 z (continuationHamiltonianDirection
              (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) v
              (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z)) hMap₀
  have hOnto : Surjective (L.coprod B) :=
    surjective_relativeContinuation_derivative
      (cobordismFixedBoundary_fullAmbientInclusion Index) hω Kplus Kminus
      (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) hT left
      u S₀ hMap₀ L B hState hRelative hFred
      hVisitOpen hVisitNonempty hVisitCore hVisit
  exact surjective_joint_fderiv_of_relative Ψ L Bparam (0 : State) p₀ hDeriv hOnto

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
