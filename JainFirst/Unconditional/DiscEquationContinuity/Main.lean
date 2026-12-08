module

public import JainFirst.Unconditional.DiscEquationContinuity.Ordinary
public import JainFirst.Unconditional.DiscEquationContinuity.Trine

/-! The original positive-scale disc-equation action, on every retained
ordinary and local-S face, with the original named source and target maps. -/
@[expose] public noncomputable section
open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology
namespace JainFirst.Unconditional.DiscEquationContinuity
open Floer Floer.V4 NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace DiscScaleFrames
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)
local notation "Square" => ChordInterval × ChordInterval

section Contract
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : Pos → C(Square,M)}
  {δ node : ℝ} {side : Bool}
  {Q : ∀ a : Pos, ConformalRetainedDiscSection A x lower upper (centre a) δ side node a.val}
  {a₀ : Pos} (D : DiscScaleFrameFamily Q a₀)
local notation "X₀" => FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes

/-- One fixed closed ball, inside the actual regions, has uniform C1
scale continuity of the entire original transported equation. -/
def LocalC1Equation : Prop :=
  ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set D.gauge.neighborhood),
    IsOpen N ∧ (⟨a₀,D.gauge.base_mem⟩ : D.gauge.neighborhood) ∈ N ∧
    (∀ a ∈ N, ∀ v ∈ closedBall (0:X₀) ρ,
      D.source a v ∈ (Q a.val).region ∧ ContDiffAt ℝ ∞ (pulledEquation D a) v) ∧
    ∀ a₁ ∈ N, ∀ e > (0:ℝ), ∀ᶠ a in 𝓝[N] a₁,
      ∀ v ∈ closedBall (0:X₀) ρ,
        dist (pulledEquation D a v) (pulledEquation D a₁ v) < e ∧
        dist (fderiv ℝ (pulledEquation D a) v)
          (fderiv ℝ (pulledEquation D a₁) v) < e

/-- The nonzero centre is the actual residual of the retained preglue. -/
theorem pulledEquation_zero (a : D.gauge.neighborhood) :
    pulledEquation D a 0 = (D.target a).symm ((Q a.val).equation 0) := by
  simp only [pulledEquation,map_zero]
end Contract

section Original
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)

theorem ordinary_localC1 (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos) :
    LocalC1Equation (ordinaryFrames W hw stage c node a₀) :=
  exists_ordinary_closed_uniformC1 W hw stage c node a₀ hW

theorem trine_localC1 (hδ : 0 ≤ δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
    (hW : W.PhysicalDomains) (j : RetainedOriginalTrineDiscCarrier F aL)
    (node : ℝ) (a₀ : Pos) :
    LocalC1Equation (trineFrames W hδ hεL hπ j.1 j.2.1 j.2.2 node a₀) := by
  let D := trineFrames W hδ hεL hπ j.1 j.2.1 j.2.2 node a₀
  let X := FaceConformalW1p j.2.1 node a₀.val δ
    (W.trineMeasured j.1 j.2.1 j.2.2 node a₀.val a₀.property).native.chart.planes
  obtain ⟨r,hr,N,hN,hBase,hRegion,hSmooth,hC1⟩ :=
    exists_trineUniformC1 W j node hδ hεL hπ a₀ hW
  have hBall : closedBall (0:X) (r/2) ⊆ ball (0:X) r :=
    closedBall_subset_ball (half_lt_self hr)
  refine ⟨r/2,half_pos hr,N,hN,hBase,?_,?_⟩
  · intro a ha v hv
    exact ⟨hRegion a ha (hBall hv),hSmooth a ha v (hBall hv)⟩
  · intro a₁ ha₁ e he
    exact (hC1 a₁ ha₁ e he).mono fun a h v hv ↦ h v (hBall hv)

/-- Full original-carrier theorem. The same W and the already named
positive-scale maps are retained at every stage (including the empty
stage), face, fixed attaching node and positive reference scale. -/
theorem original_disc_equation_continuity (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    (∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos),
      LocalC1Equation (ordinaryFrames W hw stage c node a₀)) ∧
    (∀ (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ) (a₀ : Pos),
      LocalC1Equation (trineFrames W hw.1.le hεL hπ j.1 j.2.1 j.2.2 node a₀)) :=
  ⟨ordinary_localC1 W hw hW,trine_localC1 W hw.1.le hεL hπ hW⟩
end Original
end JainFirst.Unconditional.DiscEquationContinuity
