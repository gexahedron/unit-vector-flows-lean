module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.StationaryStripTube
public import JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# The actual Hamiltonian-flow tube at a chord

The inverse of the stationary adapted chart gives initial conditions. The
native Hamiltonian flow produces the entire tube; the inverse of its fibre
derivative gives the frame used by the pointwise first variation.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsNondegenerate)

variable (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)

/-- The native time map applied to the inverse of one simultaneous chart. -/
def chordFlowChartTube (z : ℝ × E) : M := chordFlow P 0 z.1 (ψ.symm z.2)

include hform

theorem chordFlowChartTube_smooth :
    ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (chordFlowChartTube P ψ) (univ ×ˢ ψ.target) := by
  have ht : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun z : ℝ × E ↦ ((0 : ℝ), z.1)) :=
    contMDiff_const.prodMk contDiff_fst.contMDiff
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun z : ℝ × E ↦ ψ.symm z.2)
      (univ ×ˢ ψ.target) :=
    ψ.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  exact (chordFlow_contMDiff P hform).comp_contMDiffOn (ht.contMDiffOn.prodMk hx)

theorem chordFlowChartTube_injective (t : ℝ) :
    InjOn (fun v : E ↦ chordFlowChartTube P ψ (t, v)) ψ.target := by
  intro a ha b hb hab
  have h := congrArg (chordFlow P t 0) hab
  change chordFlow P t 0 (chordFlow P 0 t (ψ.symm a)) =
    chordFlow P t 0 (chordFlow P 0 t (ψ.symm b)) at h
  rw [chordFlow_trans P hform, chordFlow_trans P hform, chordFlow_self, chordFlow_self] at h
  exact ψ.toPartialEquiv.symm.injOn ha hb h

/-- Backward flow differentiation followed by the actual adapted chart derivative. -/
def chordFlowChartTubeFrame (t : ℝ) (q : E) (hq : q ∈ ψ.target) :
    TangentSpace I (chordFlowChartTube P ψ (t, q)) ≃L[ℝ] E :=
  (chordFlowTangentTransport P hform (ψ.symm q) t).symm.trans
    (partialChartFrame ψ (ψ.symm q) (ψ.toPartialEquiv.map_target hq))

theorem chordFlowChartTubeFrame_symm (t : ℝ) (q : E) (hq : q ∈ ψ.target) (v : E) :
    (chordFlowChartTubeFrame P hform ψ t q hq).symm v =
      mfderiv 𝓘(ℝ, E) I (fun a ↦ chordFlowChartTube P ψ (t, a)) q v := by
  let y := ψ.symm q
  have hy := ψ.toPartialEquiv.map_target hq
  have he : ψ y = q := ψ.toPartialEquiv.right_inv hq
  have hψ := partialChartFrame_symm_apply ψ y hy v
  have hψ' : ((partialChartFrame ψ y hy).symm v : E) = mfderiv 𝓘(ℝ, E) I ψ.symm q v :=
    hψ.trans (congrArg (fun a ↦ (mfderiv 𝓘(ℝ, E) I ψ.symm a v : E)) he)
  have hF : ContMDiff I I ∞ (chordFlow P 0 t) :=
    (chordFlow_contMDiff P hform).comp ((contMDiff_const (c := (0, t))).prodMk contMDiff_id)
  have hder := mfderiv_comp q ((hF y).mdifferentiableAt (by simp))
    (ψ.symm.mdifferentiableAt (by simp) hq)
  change chordFlowTangentTransport P hform y t ((partialChartFrame ψ y hy).symm v) = _
  rw [chordFlowTangentTransport_apply]
  exact (congrArg (fun a : E ↦ mfderiv I I (chordFlow P 0 t) y a) hψ').trans
    (DFunLike.congr_fun hder v).symm

omit [CompactSpace M] in
private theorem chordFlow_eq_self_of_zeroHamiltonian (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (s t : ℝ) (x : M) : chordFlow P s t x = x := by
  apply timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((chordVectorField_smooth P hform).of_le (by simp))
  intro u
  have he : (fun y ↦ P.hamiltonian (u, y)) = fun _ ↦ (0 : ℝ) := funext (hH u)
  simp [chordVectorField, he, SmoothTwoForm.hamiltonianVectorField_const]

omit [CompactSpace M] in
/-- For the actual zero Hamiltonian this is precisely the inverse chart at all times. -/
theorem chordFlowChartTube_eq_of_zero (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (t : ℝ) (q : E) : chordFlowChartTube P ψ (t, q) = ψ.symm q :=
  chordFlow_eq_self_of_zeroHamiltonian P hform hH 0 t (ψ.symm q)

theorem chordFlowChartTubeFrame_eq_of_zero (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (t : ℝ) (q : E) (hq : q ∈ ψ.target) :
    (chordFlowChartTubeFrame P hform ψ t q hq : E ≃L[ℝ] E) =
      partialChartFrame ψ (ψ.symm q) (ψ.toPartialEquiv.map_target hq) := by
  have hId : chordFlow P 0 t = id := funext (chordFlow_eq_self_of_zeroHamiltonian P hform hH 0 t)
  have he (v : TangentSpace I (ψ.symm q)) :
      (chordFlowTangentTransport P hform (ψ.symm q) t v : E) = v := by
    rw [chordFlowTangentTransport_apply, hId, mfderiv_id]
    rfl
  apply ContinuousLinearEquiv.ext
  funext v
  change (partialChartFrame ψ (ψ.symm q) (ψ.toPartialEquiv.map_target hq))
    ((chordFlowTangentTransport P hform (ψ.symm q) t).symm v) = _
  have hv := he ((chordFlowTangentTransport P hform (ψ.symm q) t).symm v)
  exact congrArg (partialChartFrame ψ (ψ.symm q) (ψ.toPartialEquiv.map_target hq))
    (hv.symm.trans ((chordFlowTangentTransport P hform (ψ.symm q) t).apply_symm_apply v))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "W" => StripW1p δ planes 4

omit hform [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] in
theorem exists_chartTubeRadius {x : M} (hx : x ∈ ψ.source) (hzero : ψ x = 0) :
    ∃ r > (0 : ℝ), closedBall (0 : E) r ⊆ ψ.target := by
  have hz : (0 : E) ∈ ψ.target := hzero ▸ ψ.toPartialEquiv.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ψ.open_target 0 hz
  exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩

variable {r : ℝ} (hr : 0 < r) (hball : ball (0 : E) r ⊆ ψ.target)

/-- Realize the genuine native tube on any ball inside the chart target. -/
def stripValueTubeOfChordFlowChart (R : W →L[ℝ] C₀(ClosedStripDomain, E))
    (hR : ∀ (ξ : ℝ × ℝ → E) (v : W),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ z : ClosedStripDomain, R v z = ξ z.val) :
    StripValueTube I (M := M) δ planes where
  value := R
  value_smooth := hR
  radius := r
  radius_pos := hr
  tube := chordFlowChartTube P ψ
  tube_smooth := (chordFlowChartTube_smooth P hform ψ).mono
    (fun _ hz ↦ ⟨hz.1, hball hz.2⟩)
  tube_injective := fun t ↦ (chordFlowChartTube_injective P hform ψ t).mono hball
  tube_frame := fun t q hq ↦ chordFlowChartTubeFrame P hform ψ t q (hball hq)
  tube_frame_symm := fun t q hq v ↦ chordFlowChartTubeFrame_symm P hform ψ t q (hball hq) v

end JainFirst.Floer.V4
