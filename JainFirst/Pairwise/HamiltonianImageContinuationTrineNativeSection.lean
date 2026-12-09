module

public import JainFirst.Pairwise.HamiltonianImageContinuationTrineIdentification
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedSection
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# An exact native state section for the fixed trine/equator continuation pair

A bounded first jet of the actual physical feature map supplies the
background. The positive-radius boundary-preserving state chart, nonlinear
native residual and its exact first derivative are then constructed, not
assumed. This result is independent of continuation invariance and does not
assert an a priori bound on the first jet for arbitrary continuation data.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Analysis NativeInterface.V2 Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 150000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Z" => TrineContinuationSpatialJets
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Z := FiniteDimensional.proper ℝ Z
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : ContinuationData trineProductForm} {input output : C(ChordInterval, TrineProduct)}
  (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "planes" => trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)
local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "G" => trineContinuationSpatialPrincipal u.map D
local notation "F" => trineContinuationSpatialZeroth u.map D

/-- Boundedness of the already geometric first derivative provides the true
background including both compact ends and the retained independent-data clock. -/
theorem exists_trineContinuationSpatialJetBackground
    {R : ℝ} (hR : 0 ≤ R) {B : ℝ}
    (hB : ∀ w ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip w‖ ≤ B) :
    ∃ b : Point →ᵇ Z,
      (∀ w ∈ closedStrip, b w = trineContinuationSpatialJetAt u T R w) ∧
      closure (range b) ⊆ (fun z : Z ↦ z.2.1) ⁻¹' range (trineSpatialFeatures u.map T) := by
  obtain ⟨b,hb,hb'⟩ := exists_stripJetFeatureBackground (trineSpatialFeatures u.map T)
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).of_le (by simp)) hB
  obtain ⟨c,hc,_,_⟩ := exists_continuationBoundedLength_compactification hR
  let g (w : Point) : Z := (c (stripParameter w.1),b w)
  have hgc : Continuous g := (c.continuous.comp (Floer.continuous_stripParameter.comp continuous_fst)).prodMk
    b.continuous
  obtain ⟨M,hM⟩ := (isCompact_range c.continuous).exists_bound_of_continuousOn (f := id) continuousOn_id
  have hgB (w : Point) : ‖g w‖ ≤ max M ‖b‖ := by
    change max ‖c (stripParameter w.1)‖ ‖b w‖ ≤ max M ‖b‖
    exact max_le_max (hM _ (mem_range_self (stripParameter w.1))) (b.norm_coe_le_norm w)
  let bg := BoundedContinuousFunction.ofNormedAddCommGroup g hgc _ hgB
  refine ⟨bg, ?_, ?_⟩
  · intro w hw
    change g w = _
    change (c (stripParameter w.1),b w) = _
    rw [hc, hb w hw]
    rfl
  · apply closure_minimal ?_ ((isCompact_range (trineSpatialFeatures u.map T).continuous).isClosed.preimage
      (continuous_fst.comp continuous_snd))
    rintro z ⟨w,rfl⟩
    exact hb' (subset_closure (mem_range_self w))

/-- The state chart with its exact realized nonlinear section and exact
linearization, while preserving the original native boundary conditions. -/
def TrineContinuationSpatialSectionOn (δ R : ℝ) : Prop :=
  ∃ background : Point →ᵇ Z,
  ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ planes,
  ∃ U : Set Z, ∃ hU : IsOpen U,
  ∃ hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius),
  ∃ hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius),
    (∀ w ∈ closedStrip, background w = trineContinuationSpatialJetAt u T R w) ∧
    background ∈ boundedCompositionDomain U ∧
    U ×ˢ ball (0 : Fibre) S.radius ⊆ trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain u.map ∧
    S.compactTube = trineSpatialCompactTube u.map T ∧ S.map 0 = u.map ∧
    (∀ b t, S.map b (chordStart,t) = u.map (chordStart,t) ∧
      S.map b (chordFinish,t) = u.map (chordFinish,t)) ∧
    (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
      (v : TangentSpace I₃ (stripMap (S.map b) (s, if side then 1 else 0))),
      S.frame b (s, if side then 1 else 0) v ∈ planes side s ↔
        (trineArcBrane side).TangentAt (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
    (∃ C > (0 : ℝ), ∀ b ∈ S.region, ∀ w ∈ closedStrip,
      ∀ v : TangentSpace I₃ (stripMap (S.map b) w),
        ‖S.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ≤ C * ‖S.frame b w v‖) ∧
    let Ψ := S.spatialSection background U hU G F hG hF
    let L := S.spatialLinearization background U hU G F hG hF
    ContDiffOn ℝ ∞ Ψ S.region ∧ HasFDerivAt Ψ L 0 ∧
    (∀ b ∈ S.core,
      ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (S.map b)) closedStrip ∧
        Ψ b =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) • S.frame b w (continuationNativeResidual D (S.map b) w)) ∧
    (∀ b : StripW1p δ planes 4, L b =ᵐ[ν] fun w ↦
      (b.val w).2.1 + G (background w, 0) (b.val w).2.2 +
        fderiv ℝ (fun x : Fibre ↦ F (background w, x)) 0 (b.val w).1)

/-- The literal native chart and state derivative of a genuinely independent
continuation datum, from the exact ordinary collars and the actual
geometric first-jet bound. No assumed realization or Fredholm model is used. -/
theorem exists_trineContinuation_nativeSpatialSection
    {P Q : StripData trineProductForm} {R : ℝ} (hR : 0 ≤ R)
    (hP : D.ExactOnStripData P (Iic (-R))) (hQ : D.ExactOnStripData Q (Ici R))
    (δ : ℝ) (hδ : 0 ≤ δ) {B : ℝ}
    (hB : ∀ w ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip w‖ ≤ B) :
    TrineContinuationSpatialSectionOn u T δ R := by
  obtain ⟨background,hb,hb'⟩ := exists_trineContinuationSpatialJetBackground u T hR hB
  obtain ⟨U₀,r,hU₀,hr,hRange,hDomain⟩ := exists_trineSpatialResidualDomain u.map T
  obtain ⟨S,hRad,hTube,hMap,hEnd,hPlanes,hNorm⟩ := exists_trineSpatialContinuationTube u T δ hδ r hr
  let U : Set Z := (fun z : Z ↦ z.2.1) ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage (continuous_fst.comp continuous_snd)
  have hBg : background ∈ boundedCompositionDomain U := fun _ h ↦ hRange (hb' h)
  have hdom : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain u.map :=
    fun _ h ↦ hDomain ⟨h.1, ball_subset_ball hRad h.2⟩
  have hGs := (contDiffOn_trineContinuationSpatialPrincipal u.map D).mono hdom
  have hFs := (contDiffOn_trineContinuationSpatialZeroth u.map D).mono hdom
  have hD (w : Point) (x : Fibre) (hx : x ∈ ball (0 : Fibre) S.radius) :
      (χ w,x) ∈ trineSpatialResidualDomain u.map :=
    hDomain ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hG (w : Point) (hw : w ∈ openStrip) (x : Fibre) (hx : x ∈ ball (0 : Fibre) S.radius) :
      G (background w,x) = S.continuationPrincipalInFrame D w x := by
    rw [hb w (Ioo_subset_Icc_self hw)]
    exact trineContinuationSpatialPrincipal_eq_native u T S hTube hR hP hQ w
      (Ioo_subset_Icc_self hw) x hx (hD w x hx)
  have hF (w : Point) (hw : w ∈ openStrip) (x : Fibre) (hx : x ∈ ball (0 : Fibre) S.radius) :
      F (background w,x) = S.continuationZerothResidualInFrame D w x := by
    rw [hb w (Ioo_subset_Icc_self hw)]
    exact trineContinuationSpatialZeroth_eq_native u T S hTube hR hP hQ w hw x hx (hD w x hx)
  exact ⟨background,S,U,hU,hGs,hFs,hb,hBg,hdom,hTube,hMap,hEnd,hPlanes,hNorm,
    S.spatialSection_realized_of_continuationCoefficients D u hMap background U hU G F hGs hFs hBg hG hF⟩

end JainFirst.Pairwise.TrineAmbient
