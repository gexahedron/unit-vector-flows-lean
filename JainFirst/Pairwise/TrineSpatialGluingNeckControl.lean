module

public import JainFirst.Pairwise.TrineHeightGluingTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueResidual
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Confinement of the actual preglue neck to the matching chord

The explicit interpolated coordinate tends uniformly to zero on the
buffered neck. Uniform continuity of the actual time-forward chord tube
turns this into physical convergence to the entire matching chord path,
including both boundary times. The estimate uses the original strips
and their chosen centered chord chart.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hω" => isSymplectic_trineProductForm
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- Small displacements in the original centered chord chart give
uniform physical closeness to the entire actual chord path. -/
theorem exists_trineChordFlowChartTube_uniform_chord_displacement
    (D : StripData trineProductForm)
    (middle : HamiltonianChord D globalTrine globalEquators) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (t : ChordInterval) (x : Fibre), ‖x‖ < η →
      dist (chordFlowChartTube D ψ (t.val,x)) (middle.val t) < ε := by
  obtain ⟨r,hr,hTarget⟩ := exists_chartTubeRadius ψ hm hzero
  have hK : IsCompact ((Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hCont : ContinuousOn (chordFlowChartTube D ψ)
      ((Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r) :=
    (chordFlowChartTube_smooth D hσ ψ).continuousOn.mono
      (fun q hq ↦ ⟨mem_univ _,hTarget hq.2⟩)
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hCont) ε hε
  have hInverse : ψ.symm 0 = middle.val chordStart := by
    rw [← hzero]
    exact ψ.toPartialEquiv.left_inv hm
  have hZero (t : ChordInterval) : chordFlowChartTube D ψ (t.val,0) = middle.val t := by
    change chordFlow D 0 t.val (ψ.symm 0) = middle.val t
    rw [hInverse]
    exact chord_eq_flow D hσ middle t
  refine ⟨min r η,lt_min hr hη,?_⟩
  intro t x hx
  have hxK : (t.val,x) ∈ (Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r :=
    ⟨t.property,by simpa only [mem_closedBall,dist_zero_right] using
      (lt_of_lt_of_le hx (min_le_left _ _)).le⟩
  have hzeroK : (t.val,(0 : Fibre)) ∈
      (Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r :=
    ⟨t.property,mem_closedBall_self hr.le⟩
  rw [← hZero t]
  apply hUniform _ hxK _ hzeroK
  simpa only [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg x)] using
    lt_of_lt_of_le hx (min_le_right _ _)

/-- The literal physical preglue becomes uniformly close to the matching
chord on its entire central neck, including both curved boundary traces.
No physical convergence estimate is included among the assumptions. -/
theorem eventually_trineChordFlowPreglue_neck_close
    (D : StripData trineProductForm)
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (s : ℝ), s ∈ Icc (-1 : ℝ) 1 → ∀ t : ChordInterval,
      dist (chordFlowChartPreglue D hω u v ψ ℓ (s,t.val)) (middle.val t) < ε := by
  obtain ⟨η,hη,hTube⟩ :=
    exists_trineChordFlowChartTube_uniform_chord_displacement D middle ψ hm hzero hε
  filter_upwards [eventually_chordFlowPreglue_coordinate_buffer D hω u v ψ hm hzero hη]
    with ℓ hBuffer
  intro s hs t
  have hz : (s,t.val) ∈ chordPreglueBuffer :=
    ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,t.property⟩
  obtain ⟨hLeft,hRight,hCoordinate⟩ := hBuffer (s,t.val) hz
  rw [chordFlowPreglue_eq_tube_of_buffer D hω u v ψ ℓ hLeft hRight]
  exact hTube t (chordFlowChartPreglueCoordinate D hω u v ψ ℓ (s,t.val))
    (mem_ball_zero_iff.1 hCoordinate)

end JainFirst.Pairwise.TrineAmbient
