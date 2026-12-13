module
public import JainFirst.Unconditional.CompactEndInverse.EndJets
public import JainFirst.Unconditional.CompactCompositionInverse.AxisJets

public import JainFirst.Unconditional.CompactCompositionInverse.MiddleJets
public import JainFirst.Unconditional.CompactCompositionInverse.Axes
import all JainFirst.Native.BlockF2ClosedCore
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.StripGluingSmooth

/-! The shared chord controls the entire growing patch for arbitrary exact end thresholds. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Analysis JainFirst.Unconditional.ContinuationEndJets
variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

  [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
  [BoundarylessManifold I M] [CompactSpace M]

open JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice
set_option linter.unusedSectionVars false

theorem end_middle_small {F G : ContinuationData form}
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {δ : ℝ} (hRate : EndpointRateSupplier P L₀ L₁ δ)
    {l r' : ℝ} (hF : F.ExactOnStripData P (Ici l)) (hG : G.ExactOnStripData P (Iic r'))
    {x : HamiltonianChord P L₀ L₁} {a b : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (u : ContinuationStrip F (fun _ ↦ L₀) (fun _ ↦ L₁) x.val a)
    (v : ContinuationStrip G (fun _ ↦ L₀) (fun _ ↦ L₁) b x.val)
    (hω : form.IsSymplectic) (hFlow : ∀ t ∈ Width, C.flow t = chordFlow P 0 t) :
    let N := in_model (g := x) C (hFlow 1 ⟨zero_le_one,le_rfl⟩)
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ closedStrip, |z.1| < 7*T/16 →
      let m := stripMap (splice C u.map v.map T)
      chordFlow P z.2 0 (m z) ∈ N.chart.source ∧
        ‖N.read m z‖ ≤ ε ∧ (z ∈ openStrip → ‖fderiv ℝ (N.read m) z‖ ≤ ε) := by
  intro N ε hε
  let e : V ≃L[ℝ] E := (partialChartFrame C.chart (x.val chordStart) C.center_mem).symm
  let K := ‖e.toContinuousLinearMap‖
  have hK : 0 ≤ K := norm_nonneg _
  have h0 : (0 : V) ∈ C.chart.target := C.center_zero ▸ C.chart.map_source C.center_mem
  obtain ⟨r,hr,hTarget⟩ := Metric.mem_nhds_iff.mp (C.chart.open_target.mem_nhds h0)
  let η := min (r/2) (ε/(K+1))
  have hη : 0 < η := by unfold η; positivity
  have hKN : K * η ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < K + 1)).1 (min_le_right _ _)
  filter_upwards [end_middle_coordinates i hRate hF hG C u v η hη,
    eventually_good C u.map v.map u.smooth v.smooth u.atInput v.atOutput] with T ht hg
  let m := stripMap (splice C u.map v.map T)
  let y := cutoffCoordinate C u.map v.map T
  have he (z : Point) (hz : z ∈ closedStrip) (hw : |z.1| < 7*T/16) :
      chordFlow P z.2 0 (m z) ∈ N.chart.source ∧ N.read m z = e (y z) := by
    obtain ⟨ha,hb,hc,_⟩ := ht z hz hw
    have hym : y z ∈ C.chart.target := hTarget (by
      rw [mem_ball,dist_zero_right]
      exact lt_of_le_of_lt (hc.trans (min_le_left _ _)) (half_lt_self hr))
    have hx : chordFlow P z.2 0 (m z) = C.chart.symm (y z) := by
      unfold m
      rw [hg.read z hz,formula,JainFirst.StripGluing.chartPreglue_eq_inverse _ _ _ ha hb,
        hFlow z.2 hz,chordFlow_trans P hω.isNondegenerate,chordFlow_self]
      rfl
    have hsrc : chordFlow P z.2 0 (m z) ∈ C.chart.source := hx.symm ▸ C.chart.map_target hym
    refine ⟨?_,?_⟩
    · change _ ∈ (chartInModel C.chart e).source
      rwa [chartInModel_source]
    · change chartInModel C.chart e (chordFlow P z.2 0 (m z)) = _
      rw [chartInModel_apply,hx]
      exact congrArg e (C.chart.toPartialEquiv.right_inv hym)
  intro z hz hw
  obtain ⟨hp,hq⟩ := he z hz hw
  have hj := (ht z hz hw).2.2
  refine ⟨hp,?_,?_⟩
  · change ‖N.read m z‖ ≤ ε
    rw [hq]
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hj.1 hK).trans hKN)
  · intro ho
    have heq : N.read m =ᶠ[𝓝 z] e ∘ y := by
      filter_upwards [stripClosed_mem_nhds ho,
        (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hw] with q hq hq'
      exact (he q hq hq').2
    change ‖fderiv ℝ (N.read m) z‖ ≤ ε
    rw [heq.fderiv_eq, e.comp_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hj.2 ho) hK).trans hKN)

end JainFirst.Unconditional.CompactCompositionInverse
