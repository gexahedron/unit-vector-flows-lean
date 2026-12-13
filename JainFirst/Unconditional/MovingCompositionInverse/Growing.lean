module

public import JainFirst.Unconditional.MovingCompositionInverse.Tails
public import JainFirst.Unconditional.MovingCompositionInverse.Axes
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Native.BlockF2ClosedCore
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.StripGluingSmooth

/-! First-order smallness on the entire growing region for the chart in the splice formula. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingCompositionInverse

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
  [BoundarylessManifold I M]

open JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice
set_option linter.unusedSectionVars false

theorem growing_small {F G : ContinuationData form}
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {δ : ℝ} {x : HamiltonianChord P L₀ L₁} {a b : C(ChordInterval, M)}
    {A₀ A₁ B₀ B₁ : ChordInterval → Set M}
    (u : ContinuationStrip F A₀ A₁ x.val a)
    (v : ContinuationStrip G B₀ B₁ b x.val)
    (huv : ContinuationStripFullEndJets u δ) (hvv : ContinuationStripFullEndJets v δ)
    (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (Q₀ Q₁ : Submodule ℝ V) (hc : x.val chordStart ∈ ψ.source) (ho : ψ (x.val chordStart) = 0)
    (hl : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hh : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (m : ℝ → Point → M)
    (hm : ∀ᶠ T in atTop, EqOn (m T)
      (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap v.map) T) closedStrip) :
    let N := reframe (g := x) ψ Q₀ Q₁ hc ho hl hh
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ closedStrip, |z.1| < 7*T/16 →
      m T z ∈ N.chart.source ∧ ‖N.chart (m T z)‖ ≤ ε ∧
        (z ∈ openStrip → ‖fderiv ℝ (N.chart ∘ m T) z‖ ≤ ε) := by
  intro N ε hε
  let C := zeroHCoordinatesOfChart P hH x ψ hc ho Q₀ Q₁ hl hh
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
  filter_upwards [growing_coordinates i u v huv hvv C η hη, hm] with T ht hg
  let y := cutoffCoordinate C u.map v.map T
  have he (z : Point) (hz : z ∈ closedStrip) (hw : |z.1| < 7*T/16) :
      m T z ∈ N.chart.source ∧ N.chart (m T z) = e (y z) := by
    obtain ⟨ha,hb,hc,_⟩ := ht z hz hw
    have hym : y z ∈ C.chart.target := hTarget (by
      rw [mem_ball,dist_zero_right]
      exact lt_of_le_of_lt (hc.trans (min_le_left _ _)) (half_lt_self hr))
    have hx : m T z = C.chart.symm (y z) := by
      rw [hg hz,JainFirst.StripGluing.chartPreglue_eq_inverse _ _ _ (show
        stripMap u.map (z + (T,0)) ∈ ψ.source from ha)
        (show stripMap v.map (z - (T,0)) ∈ ψ.source from hb)]
      rfl
    have hsrc : m T z ∈ C.chart.source := hx.symm ▸ C.chart.map_target hym
    refine ⟨?_,?_⟩
    · change _ ∈ (chartInModel C.chart e).source
      rwa [chartInModel_source]
    · change chartInModel C.chart e (m T z) = _
      rw [chartInModel_apply,hx]
      exact congrArg e (C.chart.toPartialEquiv.right_inv hym)
  intro z hz hw
  obtain ⟨hp,hq⟩ := he z hz hw
  have hj := (ht z hz hw).2.2
  refine ⟨hp,?_,?_⟩
  · rw [hq]
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hj.1 hK).trans hKN)
  · intro ho
    have heq : (N.chart ∘ m T) =ᶠ[𝓝 z] e ∘ y := by
      filter_upwards [stripClosed_mem_nhds ho,
        (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hw] with q hq hq'
      exact (he q hq hq').2
    change ‖fderiv ℝ ((N.chart ∘ m T)) z‖ ≤ ε
    rw [heq.fderiv_eq, e.comp_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hj.2 ho) hK).trans hKN)

end JainFirst.Unconditional.MovingCompositionInverse
