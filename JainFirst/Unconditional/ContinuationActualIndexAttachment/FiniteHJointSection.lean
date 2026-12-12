module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHNormalizedAnalyticPacket
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Attach a frozen physical state section to the literal original joint
neck/Hilbert section on the same completed tube.  Equality on its dense
smooth core gives equality throughout the original open state region and
hence equality of the actual state derivatives.  The joint coefficient
readbacks remain the original displayed chart inputs; no change of chart,
parameter, weight, or target framing is inferred from a zero-set map. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData
  _root_.JainFirst.Pairwise Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeRelativeContinuationSection ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "TargetOf(" d ")" => CobordismFixedBoundaryAmbient (d → UnitSphere)
local notation "ModelOf(" d ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel d))
local notation "FibreOf(" d ")" => ((ℂ × (R² × R²)) × (d → R²))
local notation "Fibre" => FibreOf(D)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ FibreOf(D)}
  (S : SpatialStripTube ModelOf(D) (M := TargetOf(D)) δ planes)

local notation "State" => StripW1p δ planes 4

private local instance finiteHJointStateNormedSpace : NormedSpace ℝ State :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)
private local instance finiteHJointParametersNormedSpace : NormedSpace ℝ (State × Parameter) :=
  Prod.normedSpace
private local instance finiteHJointNeckNormedSpace : NormedSpace ℝ (State × ℝ) :=
  Prod.normedSpace

/-- The parameter-relative gauge is literally the identity at its reference
neck, including the inverse vertical frame at every physical state. -/
theorem finiteH_relativeMovingTube_frame_reference
    (T : ℝ) {b : State} (hb : b ∈ S.region) {z : Point} (hz : z ∈ Floer.closedStrip) :
    ((relativeMovingTube W forward S T T).frame b z : Fibre ≃L[ℝ] Fibre) =
      (S.frame b z : Fibre ≃L[ℝ] Fibre) := by
  rw [(relativeMovingTube W forward S T T).frame_eq_tubeFrame hb hz,
    S.frame_eq_tubeFrame hb hz]
  exact S.postcomposeContinuationGauge_frame_eq_of_identity
    (relativeContinuationTubeGauge W forward T T) z
    (fun y ↦ sectionGaugeMotion_reference W forward T _ y)
    (S.value b ⟨z,hz⟩) (S.value_ball hb _)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {form : SmoothTwoForm ModelOf(D) TargetOf(D)} {A : StripData form} {O K : Set TargetOf(D)}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters) (p₀ : Parameter)
  {lower upper : ChordInterval → Set TargetOf(D)}
  {input output : C(ChordInterval,TargetOf(D))}
  (u : ContinuationStrip
    (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) lower upper input output)
  (hMap : S.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Parameter × (Z × FibreOf(D)) → FibreOf(D) →L[ℝ] FibreOf(D))
  (F : Parameter × (Z × FibreOf(D)) → FibreOf(D))
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : FibreOf(D)) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : FibreOf(D)) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (hGnative : ∀ p ∈ movingNeckNeighborhood p₀.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : FibreOf(D)) S.radius,
      G (p,background z,x) =
        (relativeMovingTube W forward S p₀.1 p.1).continuationPrincipalInFrame
          (translatedData Kplus Kminus bplus bminus p.1 p.2) z x)
  (hFnative : ∀ p ∈ movingNeckNeighborhood p₀.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : FibreOf(D)) S.radius,
      F (p,background z,x) =
        (relativeMovingTube W forward S p₀.1 p.1).continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p.1 p.2) z x)
  (Ψ₀ : StripW1p δ planes 4 → StripLp (E := FibreOf(D)) 4) (hSmooth₀ : ContDiffOn ℝ ∞ Ψ₀ S.region)
  (hResidual₀ : ∀ b ∈ S.core, Ψ₀ b =ᵐ[ν] fun z ↦
    Real.exp (δ * |z.1|) • S.frame b z
      (continuationNativeResidual
        (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (S.map b) z))

include u hMap hBg hGnative hFnative hSmooth₀ hResidual₀ in
/-- The original joint section has exactly the supplied physical frozen
section on its whole original state region.  Its state block is therefore
the identical Frechet derivative.  Only the same-tube physical residual
readback is used; neither an equality of indices nor a chart transition is
an input.  This applies to the frozen section produced by the finite-H
original-packet constructor, which retains precisely these two witnesses. -/
theorem finiteH_jointReference_eq_of_samePhysicalSection :
    let Ψ : State × Parameter → TargetLp :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    let L : State →L[ℝ] TargetLp := S.spatialLinearization background U hU
      (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    EqOn (fun b ↦ Ψ (b,p₀)) Ψ₀ S.region ∧
      fderiv ℝ (fun b ↦ Ψ (b,p₀)) 0 = fderiv ℝ Ψ₀ 0 ∧
      L = fderiv ℝ Ψ₀ 0 := by
  dsimp only
  let Ψ : State × Parameter → TargetLp :=
    S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
  let L : State →L[ℝ] TargetLp := S.spatialLinearization background U hU
    (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
    (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  obtain ⟨hSmooth,hState,hCore,_hStateAE,_hParameter⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus S p₀ u hMap
      background U hU G F hG hF hBg hGnative hFnative
  have hp₀ : p₀ ∈ movingNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)
  have hCoreEq : EqOn (fun b ↦ Ψ (b,p₀)) Ψ₀ S.core := by
    intro b hb
    apply Lp.ext
    filter_upwards [(hCore b hb p₀ hp₀).2,hResidual₀ b hb,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with z hJoint hFrozen hz
    have hFrame := finiteH_relativeMovingTube_frame_reference W forward S p₀.1
      (S.core_subset_region hb) (Ioo_subset_Icc_self hz)
    rw [relativeMovingTube_map_reference,hFrame] at hJoint
    exact hJoint.trans hFrozen.symm
  have hJointCont : ContinuousOn (fun b ↦ Ψ (b,p₀)) S.region :=
    hSmooth.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hb ↦ ⟨hb,mem_univ _⟩)
  have hEq : EqOn (fun b ↦ Ψ (b,p₀)) Ψ₀ S.region :=
    hCoreEq.of_subset_closure hJointCont hSmooth₀.continuousOn
      S.core_subset_region S.region_subset_closure_core
  have hNear : (fun b ↦ Ψ (b,p₀)) =ᶠ[𝓝 (0 : State)] Ψ₀ := by
    filter_upwards [S.region_isOpen.mem_nhds S.zero_mem_region] with b hb
    exact hEq hb
  exact ⟨hEq,hNear.fderiv_eq,hState.fderiv.symm.trans hNear.fderiv_eq⟩

include u hMap hBg hGnative hFnative hSmooth₀ hResidual₀ in
/-- The already constructed same-state normalized packet attaches to the
literal joint section.  The geometric neck column belongs to this very
section and adds exactly one to its unchanged frozen-state Fredholm index.
The original pair of Hilbert parameters is held fixed only in that final
state-plus-neck differential. -/
theorem finiteH_jointState_and_geometricIndex_of_samePacket
    (Q : Bool → Bool → Submodule ℝ Fibre) (gain : Bool → ℝ)
    (σ : SymplecticForm Fibre) (J₀ : AlmostComplexStructure Fibre)
    (a : FiniteHNormalizedAnalyticPacket δ planes Q gain σ J₀ (fderiv ℝ Ψ₀ 0)) :
    let Ψ : State × Parameter → TargetLp :=
      S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 3)
    Nonempty (FiniteHNormalizedAnalyticPacket δ planes Q gain σ J₀
      (fderiv ℝ (fun b ↦ Ψ (b,p₀)) 0)) ∧
    (fderiv ℝ (fun b ↦ Ψ (b,p₀)) 0).IsFredholm ∧
    (fderiv ℝ (fun q : State × ℝ ↦ Ψ (q.1,(q.2,p₀.2))) ((0 : State),p₀.1)).IsFredholm ∧
    (fderiv ℝ (fun q : State × ℝ ↦ Ψ (q.1,(q.2,p₀.2))) ((0 : State),p₀.1)).index =
      (fderiv ℝ Ψ₀ 0).index + 1 := by
  dsimp only
  obtain ⟨_hEq,hDerivative,hL⟩ :=
    finiteH_jointReference_eq_of_samePhysicalSection W forward S Kplus Kminus bplus bminus
      p₀ u hMap background U hU G F hG hF hBg hGnative hFnative Ψ₀ hSmooth₀ hResidual₀
  have hFredholm : (S.spatialLinearization background U hU
      (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).IsFredholm := by
    rw [hL]
    exact a.fredholm
  refine ⟨?_,?_,?_,?_⟩
  · rw [hDerivative]
    exact ⟨a⟩
  · rw [hDerivative]
    exact a.fredholm
  · exact moving_geometricDerivative_isFredholm W forward Kplus Kminus bplus bminus
      S p₀ u hMap background U hU G F hG hF hBg hGnative hFnative hFredholm
  · have hIndex := moving_geometricDerivative_index W forward Kplus Kminus bplus bminus
      S p₀ u hMap background U hU G F hG hF hBg hGnative hFnative hFredholm
    rwa [hL] at hIndex

end JainFirst.Unconditional.ContinuationActualIndexAttachment

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_relativeMovingTube_frame_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_relativeMovingTube_frame_reference

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_jointReference_eq_of_samePhysicalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_jointReference_eq_of_samePhysicalSection

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_jointState_and_geometricIndex_of_samePacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_jointState_and_geometricIndex_of_samePacket
