module
public import JainFirst.Unconditional.MovingEndInverse.Image
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets

/-! The actual restored section and a displaced strip both have compact frame images. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {δ : ℝ} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance endPhysicalFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endPhysicalJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endPhysicalJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}

open JainFirst.Unconditional.ContinuationPreglueResidual

theorem restored_vertical_smooth (A : FixedCoefficients incl F) :
    ContDiff ℝ ∞ (fun f ↦ fiberDerivative A.readout (f,(0 : E))) :=
  (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).comp
    (contDiff_id.prodMk contDiff_const)

theorem restored_vertical_injective (A : FixedCoefficients incl F) :
    ∀ a ∈ A.featureSet, Injective (fiberDerivative A.readout (a,(0 : E))) :=
  A.readout_injective

def restoredImage (A : FixedCoefficients incl F) : FrameImage E Amb F where
  vertical f := fiberDerivative A.readout (f,0)
  smooth := restored_vertical_smooth A
  carrier := A.featureSet
  compact := A.featureSet_compact
  injective := restored_vertical_injective A
  bound := A.jetBound

theorem restored_represents {A : FixedCoefficients incl F}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M}
    {input output : C(ChordInterval, M)} {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) :
    (restoredImage A).Represents incl W.tube 0 (stripMap W.features) := by
  refine ⟨⟨W.features_smooth,fun z _ ↦ W.features_mem (stripParameter z.1,chordParameter z.2),
    fun _ hz ↦ W.features_deriv_le hz⟩,?_⟩
  intro z hz a
  let f (p : M) : E →L[ℝ] Amb := mfderiv I 𝓘(ℝ, Amb) incl p
  change (restoredImage A).vertical (stripMap W.features z) a =
    f (stripMap (W.tube.map 0) z) ((W.tube.frame 0 z : E ≃L[ℝ] E).symm a)
  let v : E := (W.tube.frame 0 z).symm a
  refine Eq.trans (b := f (stripMap centre z) v) ?_
    (congrArg (fun p ↦ f (stripMap p z) v) W.centre_map.symm)
  have h := readout_vertical_centre_frame W hz v
  have he : W.tube.frame 0 z v = a := (W.tube.frame 0 z).apply_symm_apply a
  rw [he] at h
  exact h

theorem displaced_image
    (hx : x ∈ S.core)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip)
    (bg : Point →ᵇ (X × (Point →L[ℝ] X)))
    (hbg : ∀ z ∈ Floer.closedStrip, bg z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (V : X × E → Amb) (hV : ContDiff ℝ ∞ V)
    (hread : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : E) S.radius,
      V (χ z, v) = incl (S.tube (z,v)))
    (hinj : ∀ b ∈ closure (range bg), ∀ v ∈ ball (0 : E) S.radius,
      Injective (fiberDerivative V (b.1, v)))
    (hphys : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (incl ∘ stripMap (S.map x)) Floer.closedStrip z‖ ≤ B) :
    (∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ S.fullBoundedValue x w) Floer.closedStrip z‖ ≤ B) ∧
    ∃ g : FrameImage E Amb (X × E),
      g.Represents incl S x (fun z ↦ (χ z,S.fullBoundedValue x z)) := by
  let ξ := S.fullBoundedValue x
  have hr := S.core_subset_region hx
  have hmargin : ‖ξ‖ < S.radius := by
    rw [S.region_eq_fullBoundedValue_preimage] at hr
    exact mem_ball_zero_iff.mp hr
  have hv (z : Point) : ξ z ∈ ball 0 S.radius :=
    S.value_ball hr (closedStripValuePoint z)
  have hc : IsCompact (closure (range bg)) := by
    refine (isCompact_closedBall (0 : X × (Point →L[ℝ] X)) ‖bg‖).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_closedBall)
    rintro _ ⟨z,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact BoundedContinuousFunction.norm_coe_le_norm bg z
  let L := (Prod.fst '' closure (range bg)) ×ˢ closedBall (0 : E) ‖ξ‖
  have hL : IsCompact L := (hc.image continuous_fst).prod (isCompact_closedBall _ _)
  have hInj : L ⊆ {p | Injective (fiberDerivative V p)} := by
    rintro ⟨f,v⟩ ⟨⟨b,hb,rfl⟩,h⟩
    exact hinj b hb v (closedBall_subset_ball hmargin h)
  have hRange : MapsTo (fun z ↦ (χ z,ξ z)) Floer.closedStrip L := by
    intro z hz
    refine ⟨⟨bg z,subset_closure (mem_range_self z),congrArg Prod.fst (hbg z hz)⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact BoundedContinuousFunction.norm_coe_le_norm ξ z
  have hdχ (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ ‖bg‖ := by
    have hh := (norm_snd_le (bg z)).trans (BoundedContinuousFunction.norm_coe_le_norm bg z)
    rwa [hbg z hz] at hh
  have hξ : ContDiffOn ℝ ∞ (fun z ↦ ξ z) Floer.closedStrip := by
    obtain ⟨u,hu,hjet⟩ := S.core_realized hx
    exact hu.congr fun _ hz ↦ S.fullBoundedValue_smooth u x hu hjet hz
  have hr' : EqOn (fun z ↦ V (χ z,ξ z)) (incl ∘ stripMap (S.map x)) Floer.closedStrip := by
    intro z hz
    change V (χ z,ξ z) = incl (stripMap (S.map x) z)
    rw [hread z hz _ (hv z),S.stripMap_eq_tube_fullBoundedValue hr hz]
  obtain ⟨B,_,hB⟩ := hphys
  obtain ⟨D,hD₀,hD⟩ := RegionalReadoutJets.exists_readout_coordinate_deriv_bound
    V hV χ ξ hχ hξ hL hInj hRange ‖bg‖ B hdχ
    (fun z hz ↦ by rw [fderivWithin_congr' hr' hz]; exact hB z hz)
  let g : FrameImage E Amb (X × E) := ⟨fiberDerivative V,
    RegionalReadoutJets.contDiff_readout_fiberDerivative hV,L,hL,fun _ ha ↦ hInj ha,max ‖bg‖ D⟩
  refine ⟨⟨D,hD₀,hD⟩,g,⟨hχ.prodMk hξ,hRange,?_⟩,?_⟩
  · intro z hz
    have h₀ := (hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have h₁ := (hξ.differentiableOn (by simp) z hz).hasFDerivWithinAt
    rw [(h₀.prodMk h₁).fderivWithin (uniqueDiffOn_closedStrip z hz),ContinuousLinearMap.opNorm_prod]
    exact max_le_max (hdχ z hz) (hD z hz)
  · intro z hz a
    rw [S.frame_eq_tubeFrame_fullBoundedValue hr hz (hv z),S.stripMap_eq_tube_fullBoundedValue hr hz]
    have hh := readout_vertical_tube_frame S incl χ V hV hread hz (hv z)
      ((S.tube_frame z (ξ z) (hv z)).symm a)
    simpa only [g,ξ,fiberDerivative,ContinuousLinearEquiv.apply_symm_apply] using hh

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
