module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
public import JainFirst.Floer.V4.PairExistence.SpatialStripInteriorRegularity
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Interior regularity and the closed-strip weak equation for the original
joint continuation section. Neither the datum nor its physical tube is
replaced by length-independent strip data. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "State" => StripW1p δ planes 4
local notation "Λ" => HilbertParameters

variable (S : SpatialStripTube I (M := M) δ planes)

omit [ProperSpace E] [FiniteDimensional ℝ E] in
/-- The actual continuation representative at every point of the tube is
a conjugate of the original almost-complex structure at the actual `(s,t)`. -/
theorem continuationPrincipalInFrame_mul_self
    (D : ContinuationData form) (z : Point) {x : E} (hx : x ∈ ball 0 S.radius) :
    S.continuationPrincipalInFrame D z x * S.continuationPrincipalInFrame D z x = -1 := by
  apply ContinuousLinearMap.ext
  intro v
  let e := S.tube_frame z x hx
  let J := D.complexStructure.tangentEndomorphism (z, S.tube (z, x))
  let P := S.continuationPrincipalInFrame D z x
  have hp (w : E) : P w = e (J (e.symm w)) := by
    simp only [P, continuationPrincipalInFrame, dite_eq_left hx, ContinuousLinearMap.comp_apply]
    rfl
  change P (P v) = -v
  rw [hp (P v), hp v, e.symm_apply_apply]
  change e (D.complexStructure.tangentEndomorphism (z, S.tube (z, x))
    (D.complexStructure.tangentEndomorphism (z, S.tube (z, x)) (e.symm v))) = -v
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, map_neg, e.apply_symm_apply]

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  (A : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
  (param₀ : Λ)
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (A.data param₀) lower upper input output)
  (hMap : S.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (hGnative : ∀ a z, z ∈ Floer.openStrip → ∀ x ∈ ball (0 : E) S.radius,
    G (a, background z, x) = S.continuationPrincipalInFrame (A.data a) z x)
  (hFnative : ∀ a z, z ∈ Floer.openStrip → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) = S.continuationZerothResidualInFrame (A.data a) z x)

omit [FiniteDimensional ℝ E] in
include u hMap hBg hGnative hFnative in
/-- Every completed zero of the original full continuation section satisfies
the weak Cauchy--Riemann predicate over the actual closed complex strip. -/
theorem nativeContinuation_zero_isWeakCauchyRiemannOn (hδ : 0 ≤ δ)
    {b : State} (hb : b ∈ S.region) (a : Λ)
    (hZero : S.spatialRelativeSection background U hU param₀ G F hG hF 1 (b, a) = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ G (a, background (z.re, z.im), v))
      (fun z v ↦ -F (a, background (z.re, z.im), v))
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (S.fullBoundedValue b)
    (coordinateWeakDerivative b) (fun z v ↦ G (a, background z, v))
    (fun z v ↦ -F (a, background z, v)) (S.fullBoundedValue b).continuous.continuousOn
    (S.fullBoundedValue_memLp hδ b) (coordinateWeakDerivative_memLp hδ b)
    (S.fullBoundedValue_hasWeakFDeriv hδ b)
  have hw := S.nativeContinuation_completed_zero_weakEquation A param₀ u hMap
    background U hU G F hG hF hBg hGnative hFnative hb a hZero
  filter_upwards [hw, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hw hz
  have hx : S.fullBoundedValue b z ∈ ball 0 S.radius := S.value_ball hb (closedStripValuePoint z)
  rw [hGnative a z hz _ hx, hFnative a z hz _ hx]
  exact eq_neg_of_add_eq_zero_left hw

include u hMap hBg hGnative hFnative in
/-- A completed zero has a smooth original coordinate representative and
smooth literal physical map on the interior, at its own family parameter. -/
theorem nativeContinuation_zero_smooth_interior (hδ : 0 ≤ δ)
    (hBgSmooth : ContDiffOn ℝ ∞ (background : Point → Z) Floer.openStrip)
    {b : State} (hb : b ∈ S.region) (a : Λ)
    (hZero : S.spatialRelativeSection background U hU param₀ G F hG hF 1 (b, a) = 0) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) Floer.openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ Floer.openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 S.radius
  let feature (q : ℂ × E) : Λ × (Z × E) := (a, background (q.1.re, q.1.im), q.2)
  have hbg : ContDiffOn ℝ ∞ (fun z : ℂ ↦ background (z.re, z.im)) (Ω : Set ℂ) :=
    hBgSmooth.comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeature : ContDiffOn ℝ ∞ feature V :=
    contDiffOn_const.prodMk
      ((hbg.comp contDiff_fst.contDiffOn (fun (q : ℂ × E) (hq : q ∈ V) ↦ hq.1)).prodMk
        contDiff_snd.contDiffOn)
  have hmaps : MapsTo feature V (univ ×ˢ (U ×ˢ ball 0 S.radius)) := fun q hq ↦
    ⟨mem_univ _, hBg (subset_closure (mem_range_self (q.1.re, q.1.im))), hq.2⟩
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, S.fullBoundedValue b (z.re, z.im)) ∈ V :=
    fun z hz ↦ ⟨hz, S.value_ball hb (closedStripValuePoint (z.re, z.im))⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      G (a, background (z.re, z.im), S.fullBoundedValue b (z.re, z.im)) *
        G (a, background (z.re, z.im), S.fullBoundedValue b (z.re, z.im)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hx : S.fullBoundedValue b (z.re, z.im) ∈ ball 0 S.radius := (hgraph z hz).2
    rw [hGnative a _ hz _ hx]
    exact S.continuationPrincipalInFrame_mul_self (A.data a) (z.re, z.im) hx
  have hweak := (S.nativeContinuation_zero_isWeakCauchyRiemannOn A param₀ u hMap
    background U hU G F hG hF hBg hGnative hFnative hδ hb a hZero).mono
      (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ S.fullBoundedValue b (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ G (a, background (z.re, z.im), v))
      (η := fun z v ↦ -F (a, background (z.re, z.im), v))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hG.comp hfeature hmaps)
      (hF.comp hfeature hmaps).neg hgraph hJ2 hweak
  have hback : MapsTo e.symm Floer.openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ Floer.openStrip
    simpa only [e.apply_symm_apply] using hw
  have hp := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞ (fun w ↦ S.fullBoundedValue b (e (e.symm w))) Floer.openStrip at hp
  have hval : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) Floer.openStrip := by
    simpa only [e.apply_symm_apply] using hp
  refine ⟨hval, ?_⟩
  have htube := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hval).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) Floer.openStrip
      (Floer.closedStrip ×ˢ ball (0 : E) S.radius) from fun w hw ↦
        ⟨Ioo_subset_Icc_self hw, S.value_ball hb (closedStripValuePoint w)⟩)
  apply htube.congr
  intro w hw
  change stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w)
  rw [S.stripMap_eq_tube hb (Ioo_subset_Icc_self hw), S.fullBoundedValue_apply]
  exact congrArg (fun x ↦ S.tube (w, S.value b x))
    (Subtype.ext (closedStripValuePoint_coe (Ioo_subset_Icc_self hw))).symm

end JainFirst.NativeInterface.V2.SpatialStripTube
