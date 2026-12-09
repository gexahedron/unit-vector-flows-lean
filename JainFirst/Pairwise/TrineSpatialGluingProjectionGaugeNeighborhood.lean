module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Local weighted source gauges for continuous projector profiles

Supremum-norm continuity of the actual projector profiles supplies one
parameter neighborhood on which both boundary transitions are small.
Smoothness and bounded first derivatives then produce isomorphisms of
the original completed weighted domains.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Endo" => V →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V

/-- Supremum-norm continuity supplies simultaneous near-identity weighted
source gauges at every parameter. The theorem preserves the literal
plane fields and applies to every nonnegative original weight. -/
theorem eventually_weightedSourceGauge_of_projectionProfiles
    (P : ℝ → Planes) (p : ℝ → Bool → (ℝ →ᵇ Endo))
    (hCont : ∀ b, Continuous (fun a ↦ p a b))
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (p a b))
    (hIdem : ∀ a b s, p a b s * p a b s = p a b s)
    (hPlane : ∀ a b s v, p a b s v = v ↔ v ∈ P a b s)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hBound : ∀ a b s, ‖p a b s‖ ≤ M)
    (hDeriv : ∀ a b s, ‖deriv (p a b) s‖ ≤ K) (a₀ : ℝ) :
    ∀ᶠ a in 𝓝 a₀, ∃ A : WeightedSourceGauge (P a₀) (P a),
      (∀ b s, A.forward.toFun (s, if b then 1 else 0) =
        p a b s * p a₀ b s + (1 - p a b s) * (1 - p a₀ b s)) ∧
      (∀ z, ‖A.forward.toFun z - 1‖ ≤ 1/2 ∧ ‖A.inverse.toFun z‖ ≤ 2) := by
  have hM' : 0 < 2*M+1 := by positivity
  let ε : ℝ := (1/2)/(2*M+1)
  have hε : 0 < ε := div_pos (by norm_num) hM'
  have hEach (b : Bool) : ∀ᶠ a in 𝓝 a₀, dist (p a b) (p a₀ b) < ε := by
    have h : Continuous (fun a ↦ dist (p a b) (p a₀ b)) := (hCont b).dist continuous_const
    exact (isOpen_lt h continuous_const).mem_nhds (by
      change dist (p a₀ b) (p a₀ b) < ε
      simpa only [dist_self] using hε)
  filter_upwards [eventually_all.2 hEach] with a ha
  apply exists_weightedSourceGauge_of_projections (P a₀) (P a)
    (fun b s ↦ p a₀ b s) (fun b s ↦ p a b s)
    (hSmooth a₀) (hSmooth a) (hIdem a₀) (hIdem a) (hPlane a₀) (hPlane a)
    hM hK (hBound a₀) (hBound a) (hDeriv a₀) (hDeriv a)
  intro b s
  have hPoint : ‖p a b s - p a₀ b s‖ < ε :=
    (BoundedContinuousFunction.abs_sub_coe_le_dist (f := p a b) (g := p a₀ b) (x := s)).trans_lt (ha b)
  exact ((lt_div_iff₀ hM').1 hPoint).le

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
