module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionFamily
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingFreeze
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all JainFirst.Native.SpatialRelativeSection
public import JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm

/-!
# The same original moving relative family on its physical parameter chart

The translated selected continuation data are paired with the actual
parameter-relative moving tube. Both map and frame remain inside the
parameter derivative. The local coefficient-freezing condition is proved
from the actual Hamiltonian tails and a source-neighborhood identity of
the original geometric gauge, including its horizontal derivatives.

Jointly smooth finite coefficients and their local physical readbacks
remain explicit chart inputs. The Fredholm and index conclusions retain
the same frozen-state Fredholm hypothesis and hold the original pair of
Hilbert parameters fixed. No complete action or cylindrical index
identification is asserted here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuationMoving
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option pp.rawOnError true

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "Perturbation" => Λ × Λ
local notation "Parameter" => ℝ × Perturbation
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- A finite neck neighborhood retains every original Hilbert parameter. -/
def movingNeckNeighborhood (T₀ : ℝ) : Set Parameter :=
  Prod.fst ⁻¹' Ioo (T₀ - 1) (T₀ + 1)

theorem movingNeckNeighborhood_mem_nhds (p₀ : Parameter) :
    movingNeckNeighborhood p₀.1 ∈ 𝓝 p₀ := by
  apply (isOpen_Ioo.preimage continuous_fst).mem_nhds
  change p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)
  constructor <;> linarith

private theorem fixedPerturbation_hasFDerivAt
    {E Y C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (Ψ : E × (ℝ × C) → Y) (L : E →L[ℝ] Y) (B : (ℝ × C) →L[ℝ] Y)
    (T : ℝ) (c : C) (hΨ : HasFDerivAt Ψ (L.coprod B) ((0 : E), (T, c))) :
    HasFDerivAt (fun q : E × ℝ ↦ Ψ (q.1, (q.2, c)))
      (L.coprod (B.comp (ContinuousLinearMap.inl ℝ ℝ C))) ((0 : E), T) := by
  let ι : E × ℝ →L[ℝ] E × (ℝ × C) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod
      ((ContinuousLinearMap.inl ℝ ℝ C).comp (ContinuousLinearMap.snd ℝ E ℝ))
  have hι₀ : HasFDerivAt
      (fun q : E × ℝ ↦ ι q + ((0 : E), ((0 : ℝ), c))) ι ((0 : E), T) :=
    (hasFDerivAt_add_const_iff (𝕜 := ℝ) (f := fun q : E × ℝ ↦ ι q)
      (f' := ι) (x := ((0 : E), T)) ((0 : E), ((0 : ℝ), c))).2
      (ι.hasFDerivAt (x := ((0 : E), T)))
  have hι : HasFDerivAt (fun q : E × ℝ ↦ (q.1, (q.2, c))) ι ((0 : E), T) := by
    simpa [ι] using hι₀
  have he : (L.coprod B).comp ι =
      L.coprod (B.comp (ContinuousLinearMap.inl ℝ ℝ C)) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ι]
  have h : HasFDerivAt (fun q : E × ℝ ↦ Ψ (q.1, (q.2, c)))
      ((L.coprod B).comp ι) ((0 : E), T) :=
    HasFDerivAt.comp (x := ((0 : E), T))
      (f := fun q : E × ℝ ↦ (q.1, (q.2, c))) (f' := ι)
      (g := Ψ) (g' := L.coprod B) hΨ hι
  exact he ▸ h

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "TargetOf(" e ")" => CobordismFixedBoundaryAmbient (e → UnitSphere)
local notation "ModelOf(" e ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel e))
local notation "FibreOf(" e ")" => ((ℂ × (R² × R²)) × (e → R²))
local notation "TargetLpOf(" e ")" => StripLp (E := FibreOf(e)) 4

-- Bind the existing restricted norm and product norm before elaboration
-- expands the concrete weighted-state subtype; no structure is replaced.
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
  {form : SmoothTwoForm ModelOf(Index) TargetOf(Index)} {A : StripData form} {O K : Set TargetOf(Index)}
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

include hFnative in
omit [NormedSpace ℝ Z] [ProperSpace Z] in
/-- The freezing obligation follows from the actual original family tails
and local native readback, simultaneously at all displaced states. -/
theorem moving_coefficient_freeze :
    ∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
      |p₀.1| + 3 ≤ |z.1| → ∀ x ∈ ball (0 : FibreOf(Index)) S.radius,
      F (p, background z, x) = F (p₀, background z, x) := by
  intro p hp z hz hfar x hx
  have hp₀ : p₀ ∈ movingNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)
  rw [hFnative p hp z hz x hx, hFnative p₀ hp₀ z hz x hx]
  exact moving_gaugeZeroth_local_tails W forward S Kplus Kminus bplus bminus
    p₀.1 hp p₀.2 p.2 z hfar x

include u hMap hBg hGnative hFnative in
/-- The same selected moving family is realized on the original completed
tube in a full geometric/Hilbert parameter neighborhood. The common support
condition is proved from its original data, and is absent from the inputs. -/
theorem moving_section_realizes :
    let Ψ : State × Parameter → TargetLpOf(Index) :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    let L : State →L[ℝ] TargetLpOf(Index) := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    @ContDiffOn ℝ _ (State × Parameter) _
      (by
        letI : NormedSpace ℝ State :=
          Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)
        exact Prod.normedSpace) TargetLpOf(Index) _ _ (∞ : ℕ∞ω)
      Ψ (S.region ×ˢ (univ : Set Parameter)) ∧
    HasFDerivAt (fun b : State ↦ Ψ (b, p₀)) L (0 : State) ∧
    (∀ b ∈ S.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
      ContMDiffOn 𝓘(ℝ, Point) ModelOf(Index) ∞ (stripMap ((relativeMovingTube (D := Index) W forward S p₀.1 p.1).map b)) Floer.closedStrip ∧
      Ψ (b, p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • (relativeMovingTube (D := Index) W forward S p₀.1 p.1).frame b z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus p.1 p.2)
          ((relativeMovingTube (D := Index) W forward S p₀.1 p.1).map b) z)) ∧
    (∀ b : State, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (p₀, background z, 0) (b.val z).2.2 +
        fderiv ℝ (fun x : FibreOf(Index) ↦ F (p₀, background z, x)) 0 (b.val z).1) ∧
    (∃ dParam : Parameter →L[ℝ] TargetLpOf(Index),
      HasFDerivAt (fun p : Parameter ↦ Ψ ((0 : State), p)) dParam p₀ ∧
      ∀ p : Parameter, dParam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q : Parameter ↦ ((relativeMovingTube (D := Index) W forward S p₀.1 q.1).frame 0 z : FibreOf(Index) ≃L[ℝ] FibreOf(Index))
          (continuationNativeResidual
            (translatedData Kplus Kminus bplus bminus q.1 q.2)
            ((relativeMovingTube (D := Index) W forward S p₀.1 q.1).map 0) z)) p₀ p) := by
  have hMap' :
      (S.postcomposeContinuationGauge
        (relativeContinuationTubeGauge (D := Index) W forward p₀.1 p₀.1)).map 0 = u.map := by
    change (relativeMovingTube (D := Index) W forward S p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact hMap
  exact S.nativeRelativeContinuation_gaugeSection_realizes
    (fun p : Parameter ↦ translatedData Kplus Kminus bplus bminus p.1 p.2)
    p₀ (fun p : Parameter ↦ relativeContinuationTubeGauge (D := Index) W forward p₀.1 p.1)
    u hMap' background U hU G F hG hF hBg
    (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
    hGnative hFnative (|p₀.1| + 3)
    (moving_coefficient_freeze W forward Kplus Kminus bplus bminus S p₀ background F hFnative)

include u hMap hBg hGnative hFnative in
/-- The state operator used in the moving Fredholm hypothesis is the
literal native coefficient operator of the same selected center datum. -/
theorem moving_stateDerivative_native :
    let L : State →L[ℝ] TargetLpOf(Index) := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    ∀ b : State, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 +
        (relativeMovingTube (D := Index) W forward S p₀.1 p₀.1).continuationPrincipalInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
        fderiv ℝ ((relativeMovingTube (D := Index) W forward S p₀.1 p₀.1).continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1 := by
  dsimp only
  obtain ⟨_, _, _, hState, _⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  have hp₀ : p₀ ∈ movingNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)
  intro b
  filter_upwards [hState b,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
  have hFnear : (fun x ↦ F (p₀, background z, x)) =ᶠ[𝓝 (0 : FibreOf(Index))]
      (relativeMovingTube (D := Index) W forward S p₀.1 p₀.1).continuationZerothResidualInFrame
        (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z := by
    filter_upwards [isOpen_ball.mem_nhds
      (mem_ball_self S.radius_pos : (0 : FibreOf(Index)) ∈ ball 0 S.radius)] with x hx
    exact hFnative p₀ hp₀ z hz x hx
  rwa [hGnative p₀ hp₀ z hz 0 (mem_ball_self S.radius_pos), hFnear.fderiv_eq] at hFormula

include u hMap hBg hGnative hFnative in
/-- The derivative of the literal selected moving relative section,
including the geometric neck direction, at its unchanged native zero. -/
theorem moving_section_jointAtCenter :
    let Ψ : State × Parameter → TargetLpOf(Index) :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    let L : State →L[ℝ] TargetLpOf(Index) := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    Ψ ((0 : State), p₀) = (0 : TargetLpOf(Index)) ∧
    ∃ Bparam : Parameter →L[ℝ] TargetLpOf(Index),
      HasFDerivAt Ψ (L.coprod Bparam) ((0 : State), p₀) ∧
      ∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q : Parameter ↦ ((relativeMovingTube (D := Index) W forward S p₀.1 q.1).frame 0 z : FibreOf(Index) ≃L[ℝ] FibreOf(Index))
          (continuationNativeResidual
            (translatedData Kplus Kminus bplus bminus q.1 q.2)
            ((relativeMovingTube (D := Index) W forward S p₀.1 q.1).map 0) z)) p₀ p := by
  have hMap' :
      (S.postcomposeContinuationGauge
        (relativeContinuationTubeGauge (D := Index) W forward p₀.1 p₀.1)).map 0 = u.map := by
    change (relativeMovingTube (D := Index) W forward S p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact hMap
  exact S.nativeRelativeContinuation_gaugeSection_jointAtCenter
    (fun p : Parameter ↦ translatedData Kplus Kminus bplus bminus p.1 p.2)
    p₀ (fun p : Parameter ↦ relativeContinuationTubeGauge (D := Index) W forward p₀.1 p.1)
    u hMap' background U hU G F hG hF hBg
    (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
    hGnative hFnative (|p₀.1| + 3)
    (moving_coefficient_freeze W forward Kplus Kminus bplus bminus S p₀ background F hFnative)

include u hMap hBg hGnative hFnative in
/-- Holding the same original pair of Hilbert parameters fixed gives the exact
state-plus-neck differential of the SAME section. Its parameter column is
the real-neck restriction of the already identified full derivative. -/
theorem moving_geometric_hasFDerivAt :
    let Ψ : State × Parameter → TargetLpOf(Index) :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    let L : State →L[ℝ] TargetLpOf(Index) := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    ∃ Bparam : Parameter →L[ℝ] TargetLpOf(Index),
      HasFDerivAt Ψ (L.coprod Bparam) ((0 : State), p₀) ∧
      HasFDerivAt (fun q : State × ℝ ↦ Ψ (q.1, (q.2, p₀.2)))
        (L.coprod (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Perturbation))) ((0 : State), p₀.1) ∧
      ∀ r : ℝ, Bparam (r, (0 : Perturbation)) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q : Parameter ↦ ((relativeMovingTube (D := Index) W forward S p₀.1 q.1).frame 0 z : FibreOf(Index) ≃L[ℝ] FibreOf(Index))
          (continuationNativeResidual
            (translatedData Kplus Kminus bplus bminus q.1 q.2)
            ((relativeMovingTube (D := Index) W forward S p₀.1 q.1).map 0) z)) p₀ (r, (0 : Perturbation)) := by
  dsimp only
  let Ψ : State × Parameter → TargetLpOf(Index) :=
    S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
  let L : State →L[ℝ] TargetLpOf(Index) := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
    (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  obtain ⟨_, Bparam, hB, hBformula⟩ :=
    moving_section_jointAtCenter W forward Kplus Kminus bplus bminus S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  have hB' : HasFDerivAt Ψ (L.coprod Bparam) ((0 : State), p₀) := hB
  refine ⟨Bparam, hB', ?_, fun r ↦ hBformula (r, (0 : Perturbation))⟩
  exact fixedPerturbation_hasFDerivAt Ψ L Bparam p₀.1 p₀.2 hB'

include u hMap hBg hGnative hFnative in
/-- The original selected moving section, restricted only by holding its
pair of Hilbert perturbations fixed, has a Fredholm state-plus-neck derivative whenever
its unchanged frozen-state derivative is Fredholm. -/
theorem moving_geometricDerivative_isFredholm
    (hL : (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).IsFredholm) :
    let Ψ : State × Parameter → TargetLpOf(Index) :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    (fderiv ℝ (fun q : State × ℝ ↦ Ψ (q.1, (q.2, p₀.2))) ((0 : State), p₀.1)).IsFredholm := by
  dsimp only
  obtain ⟨Bparam, _, hgeom, _⟩ :=
    moving_geometric_hasFDerivAt W forward Kplus Kminus bplus bminus S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  rw [hgeom.fderiv]
  exact hL.coprod_of_finiteDimensional (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Perturbation))


include u hMap hBg hGnative hFnative in
/-- The exact state-plus-neck derivative of the same selected section has
the same state index plus one. This is an operator formula; it does not
supply the separate geometric Maslov or cylindrical-index attachment. -/
theorem moving_geometricDerivative_index
    (hL : (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).IsFredholm) :
    let Ψ : State × Parameter → TargetLpOf(Index) :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    let L : State →L[ℝ] TargetLpOf(Index) := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    (fderiv ℝ (fun q : State × ℝ ↦ Ψ (q.1, (q.2, p₀.2))) ((0 : State), p₀.1)).index =
      L.index + 1 := by
  dsimp only
  obtain ⟨Bparam, _, hgeom, _⟩ :=
    moving_geometric_hasFDerivAt W forward Kplus Kminus bplus bminus S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  rw [hgeom.fderiv]
  have := hL.finite_ker
  have := hL.finite_coker
  simpa using
    (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).index_coprod
        (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Perturbation))

end JainFirst.Pairwise.NativeRelativeContinuationSection
