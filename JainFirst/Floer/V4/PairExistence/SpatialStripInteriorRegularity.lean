module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
public import JainFirst.CompactnessG3bBootstrap
import all JainFirst.Floer.Strip

/-!
# Interior smoothness of actual completed strip zeros

The full completed weak equation and the checked elliptic bootstrap make every
zero smooth in the strip interior. The assumptions concern the given geometric
coefficients and reference feature field, not regularity of the unknown zero.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "State" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : BoundedContinuousFunction Point Z) (U : Set Z)
  (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- Completed zeros are smooth in the interior under the actual smooth
background and almost-complex coefficient identity. -/
theorem spatialSection_zero_contDiffOn_interior (hδ : 0 ≤ δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hbackgroundSmooth : ContDiffOn ℝ ∞ (background : Point → Z) openStrip)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (b : State) (hb : b ∈ T.region)
    (hsection : T.spatialSection background U hU G F hG hF b = 0)
    (hsquare : ∀ z ∈ openStrip,
      G (background z, T.fullBoundedValue b z) * G (background z, T.fullBoundedValue b z) = -1) :
    ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ :=
    ⟨{z | (z.re, z.im) ∈ openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 T.radius
  have hbg : ContDiffOn ℝ ∞ (fun z : ℂ ↦ background (z.re, z.im)) (Ω : Set ℂ) :=
    hbackgroundSmooth.comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeatures : ContDiffOn ℝ ∞
      (fun q : ℂ × E ↦ (background (q.1.re, q.1.im), q.2)) V :=
    (hbg.comp contDiff_fst.contDiffOn (fun (q : ℂ × E) (hq : q ∈ V) ↦ hq.1)).prodMk
      contDiff_snd.contDiffOn
  have hmaps : MapsTo (fun q : ℂ × E ↦ (background (q.1.re, q.1.im), q.2))
      V (U ×ˢ ball 0 T.radius) := fun q hq ↦
    ⟨hbackground (subset_closure (mem_range_self (q.1.re, q.1.im))), hq.2⟩
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, T.fullBoundedValue b (z.re, z.im)) ∈ V :=
    fun z hz ↦ ⟨hz, T.value_ball hb _⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      G (background (z.re, z.im), T.fullBoundedValue b (z.re, z.im)) *
        G (background (z.re, z.im), T.fullBoundedValue b (z.re, z.im)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact hsquare (z.re, z.im) hz
  have hweak := (T.spatialSection_zero_isWeakCauchyRiemannOn background U hU G F hG hF
    hδ hbackground hzero b hb hsection).mono
      (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ T.fullBoundedValue b (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ G (background (z.re, z.im), v))
      (η := fun z v ↦ -F (background (z.re, z.im), v))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hG.comp hfeatures hmaps)
      (hF.comp hfeatures hmaps).neg hgraph hJ2 hweak
  have hback : MapsTo e.symm openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ openStrip
    simpa only [e.apply_symm_apply] using hw
  have h := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞ (fun w ↦ T.fullBoundedValue b (e (e.symm w))) openStrip at h
  simpa only [e.apply_symm_apply] using h

end JainFirst.NativeInterface.V2.SpatialStripTube
