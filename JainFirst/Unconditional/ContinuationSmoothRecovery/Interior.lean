module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Weak
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsInterior

/-!
# Interior regularity at the original continuation preglue

Apply the established weak elliptic regularity theorem directly to the
restored continuation equation. The actual almost-complex structure is
evaluated at the retained domain point and physical tube value. The centre
may have nonzero residual; it is not replaced by a native solution.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- Every regional zero of the original restored continuation section has
a smooth coordinate field and smooth literal physical map on the interior.
No core membership or native-strip hypothesis is used. -/
theorem FramedSectionAt.zero_smooth_interior
    (hδ : 0 ≤ δ) {b : StripW1p δ W.planes 4}
    (hb : b ∈ W.tube.region) (hZero : W.sectionMap b = 0) :
    ContDiffOn ℝ ∞ (W.tube.fullBoundedValue b : Point → X) Floer.openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map b)) Floer.openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ :=
    ⟨{z | (z.re, z.im) ∈ Floer.openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × X) := (Ω : Set ℂ) ×ˢ ball 0 W.tube.radius
  let feature (q : ℂ × X) : (F × (Point →L[ℝ] F)) × X :=
    (W.background (q.1.re, q.1.im), q.2)
  have hBgSmooth : ContDiffOn ℝ ∞ (W.background : Point → (F × (Point →L[ℝ] F)))
      Floer.openStrip :=
    W.background_smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hbg : ContDiffOn ℝ ∞ (fun z : ℂ ↦ W.background (z.re, z.im)) (Ω : Set ℂ) :=
    hBgSmooth.comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeature : ContDiffOn ℝ ∞ feature V :=
    (hbg.comp contDiff_fst.contDiffOn (fun (q : ℂ × X) (hq : q ∈ V) ↦ hq.1)).prodMk
      contDiff_snd.contDiffOn
  have hmaps : MapsTo feature V (A.domain ×ˢ ball 0 W.tube.radius) := fun q hq ↦
    ⟨W.background_mem_domain (subset_closure (mem_range_self (q.1.re, q.1.im))), hq.2⟩
  have hG : ContDiffOn ℝ ∞ A.principal (A.domain ×ˢ ball (0 : X) W.tube.radius) :=
    A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le))
  have hF : ContDiffOn ℝ ∞ A.zeroth (A.domain ×ˢ ball (0 : X) W.tube.radius) :=
    A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le))
  have hgraph : ∀ z ∈ (Ω : Set ℂ),
      (z, W.tube.fullBoundedValue b (z.re, z.im)) ∈ V := fun z hz ↦
    ⟨hz, W.tube.value_ball hb (closedStripValuePoint (z.re, z.im))⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      A.principal (W.background (z.re, z.im), W.tube.fullBoundedValue b (z.re, z.im)) *
        A.principal (W.background (z.re, z.im), W.tube.fullBoundedValue b (z.re, z.im)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hx : W.tube.fullBoundedValue b (z.re, z.im) ∈ ball 0 W.tube.radius :=
      (hgraph z hz).2
    rw [W.principal_native (z.re, z.im) hz _ (W.tube_radius ▸ hx)]
    exact W.tube.continuationPrincipalInFrame_mul_self K (z.re, z.im) hx
  have hweak := (W.zero_isWeakCauchyRiemannOn hδ hb hZero).mono
    (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ W.tube.fullBoundedValue b (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ A.principal (W.background (z.re, z.im), v))
      (η := fun z v ↦ -A.zeroth (W.background (z.re, z.im), v))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hG.comp hfeature hmaps)
      (hF.comp hfeature hmaps).neg hgraph hJ2 hweak
  have hback : MapsTo e.symm Floer.openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ Floer.openStrip
    simpa only [e.apply_symm_apply] using hw
  have hp := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞ (fun w ↦ W.tube.fullBoundedValue b (e (e.symm w)))
    Floer.openStrip at hp
  have hval : ContDiffOn ℝ ∞ (W.tube.fullBoundedValue b : Point → X) Floer.openStrip := by
    simpa only [e.apply_symm_apply] using hp
  refine ⟨hval, ?_⟩
  have htube := W.tube.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hval).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, W.tube.fullBoundedValue b w)) Floer.openStrip
      (Floer.closedStrip ×ˢ ball (0 : X) W.tube.radius) from fun w hw ↦
        ⟨Ioo_subset_Icc_self hw, W.tube.value_ball hb (closedStripValuePoint w)⟩)
  apply htube.congr
  intro w hw
  change stripMap (W.tube.map b) w = W.tube.tube (w, W.tube.fullBoundedValue b w)
  rw [W.tube.stripMap_eq_tube hb (Ioo_subset_Icc_self hw), W.tube.fullBoundedValue_apply]
  exact congrArg (fun x ↦ W.tube.tube (w, W.tube.value b x))
    (Subtype.ext (closedStripValuePoint_coe (Ioo_subset_Icc_self hw))).symm

end JainFirst.Unconditional.ContinuationBreakingFrames

