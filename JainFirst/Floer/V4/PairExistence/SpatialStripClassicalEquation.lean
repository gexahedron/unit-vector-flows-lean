module

public import JainFirst.Floer.V4.PairExistence.SpatialStripInteriorRegularity
import all JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Classical equations and smooth representatives of completed states

Weak derivative uniqueness identifies the original raw derivative slots with
the actual classical derivatives whenever the value is smooth. The weak
equation is then the pointwise equation throughout the open strip. Smoothness
up to the boundary also places the state in the original represented core.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.StripGluing.Sobolev
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)
open JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "State" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)

/-- Classical derivatives of a smooth completed value are the genuine weak
derivatives encoded by its original raw slots. -/
theorem coordinateWeakDerivative_ae_fderiv (hδ : 0 ≤ δ) (b : State)
    (hξ : ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E) openStrip) :
    coordinateWeakDerivative b =ᵐ[ν] fderiv ℝ (T.fullBoundedValue b : Point → E) :=
  (T.fullBoundedValue_hasWeakFDeriv hδ b).ae_eq
    (show ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E)
      JainFirst.Native.StripAnalysis.stripInterior from hξ).hasWeakFDerivOn_fderiv

/-- A completed state smooth on the closed strip is represented by the
weighted jet of its actual value, including both derivative slots. -/
theorem fullBoundedValue_rawJet_of_contDiffOn (hδ : 0 ≤ δ) (b : State)
    (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) closedStrip) :
    (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ (T.fullBoundedValue b : Point → E) := by
  have hξi : ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E) openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  filter_upwards [T.fullBoundedValue_ae b, T.coordinateWeakDerivative_ae_fderiv hδ b hξi,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hv hd hz
  have hds := DFunLike.congr_fun hd (1, 0)
  have hdt := DFunLike.congr_fun hd (0, 1)
  simp only [coordinateWeakDerivative, smul_apply, jetDerivativeL_apply, one_smul,
    zero_smul, add_zero, zero_add] at hds hdt
  have hcancel (x : E) : Real.exp (δ * |z.1|) • (Real.exp (-δ * |z.1|) • x) = x := by
    simp only [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  unfold stripJet
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
  apply Prod.ext
  · exact (congrArg (Real.exp (δ * |z.1|) • ·) hv).trans (hcancel _)
      |>.symm
  · apply Prod.ext
    · exact ((congrArg (Real.exp (δ * |z.1|) • ·) hds).symm.trans (hcancel _)).symm
    · exact ((congrArg (Real.exp (δ * |z.1|) • ·) hdt).symm.trans (hcancel _)).symm

/-- Closed-strip smoothness puts an actual completed regional state in the
same represented core used by the geometric section realization. -/
theorem mem_core_of_fullBoundedValue_contDiffOn (hδ : 0 ≤ δ) {b : State}
    (hb : b ∈ T.region)
    (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) closedStrip) : b ∈ T.core := by
  change b ∈ T.valueTube.region ∩ range (representedInclusion δ planes)
  exact ⟨hb, ⟨⟨(T.fullBoundedValue b, b), hξ,
    T.fullBoundedValue_rawJet_of_contDiffOn hδ b hξ⟩, rfl⟩⟩

variable (background : BoundedContinuousFunction Point Z) (U : Set Z)
  (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- Interior smoothness turns the actual completed weak equation into its
pointwise classical equation at every interior point. -/
theorem spatialSection_zero_classicalEquation_of_contDiffOn (hδ : 0 ≤ δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (b : State) (hb : b ∈ T.region)
    (hsection : T.spatialSection background U hU G F hG hF b = 0)
    (hξ : ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E) openStrip) :
    ∀ z ∈ openStrip,
      fderiv ℝ (T.fullBoundedValue b : Point → E) z (1, 0) +
        G (background z, T.fullBoundedValue b z)
          (fderiv ℝ (T.fullBoundedValue b : Point → E) z (0, 1)) +
        F (background z, T.fullBoundedValue b z) = 0 := by
  have hd := T.coordinateWeakDerivative_ae_fderiv hδ b hξ
  have heq := T.spatialSection_zero_weakEquation background U hU G F hG hF
    hbackground hzero b hb hsection
  have hclassical : ∀ᵐ z ∂ν,
      fderiv ℝ (T.fullBoundedValue b : Point → E) z (1, 0) +
        G (background z, T.fullBoundedValue b z)
          (fderiv ℝ (T.fullBoundedValue b : Point → E) z (0, 1)) +
        F (background z, T.fullBoundedValue b z) = 0 := by
    filter_upwards [hd, heq] with z hz he
    rwa [hz] at he
  have hfeatures : ContinuousOn (fun z ↦ (background z, T.fullBoundedValue b z)) openStrip :=
    background.continuous.continuousOn.prodMk hξ.continuousOn
  have hmaps : MapsTo (fun z ↦ (background z, T.fullBoundedValue b z))
      openStrip (U ×ˢ ball 0 T.radius) := fun z _ ↦
    ⟨hbackground (subset_closure (mem_range_self z)), T.value_ball hb _⟩
  have hdc := hξ.continuousOn_fderiv_of_isOpen (isOpen_Ioo.preimage continuous_snd) le_rfl
  exact Measure.eqOn_open_of_ae_eq hclassical (isOpen_Ioo.preimage continuous_snd)
    (((hdc.clm_apply continuousOn_const).add
      ((hG.continuousOn.comp hfeatures hmaps).clm_apply
        (hdc.clm_apply continuousOn_const))).add (hF.continuousOn.comp hfeatures hmaps))
    continuousOn_const

end JainFirst.NativeInterface.V2.SpatialStripTube
