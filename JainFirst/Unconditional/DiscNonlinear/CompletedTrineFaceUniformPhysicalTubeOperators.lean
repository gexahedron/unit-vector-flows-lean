module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentification
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Unconditional.TrineCollarSobolev.FrameNorm
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! Uniform bounds for the true local-S finite spatial tube operators on
its fixed compact feature range and a fixed physical sub-ball. The Gram
readout is the actual inverse fibre coordinate, not a proxy norm. -/

@[expose] public noncomputable section

open Bundle Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Z" => TrineSpatialFeatures
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

theorem exists_trineSpatial_operator_bounds_of_midpoint
    (f₀ : C(Square,TrineProduct))
    {K U : Set Z} {r : ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hr : 0 < r) (hDom : U ×ˢ ball (0 : Fibre) r ⊆ trineSpatialResidualDomain f₀) :
    ∃ C ≥ (0:ℝ), ∀ (f : C(Square,TrineProduct)), f m = f₀ m →
      ∀ q ∈ K, ∀ v ∈ ball (0 : Fibre) (r/2),
        ‖trineSpatialResidualHorizontal f (q,v)‖ ≤ C ∧
          ‖fiberDerivative (trineSpatialResidualAmbient f) (q,v)‖ ≤ C ∧
          ‖trineSpatialResidualRead f (q,v)‖ ≤ C := by
  let K' : Set (Z × Fibre) := K ×ˢ closedBall 0 (r/2)
  let : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  have hKD : K' ⊆ trineSpatialResidualDomain f₀ :=
    fun _ hp ↦ hDom ⟨hKU hp.1,closedBall_subset_ball (half_lt_self hr) hp.2⟩
  obtain ⟨H,hH⟩ := hK'.exists_bound_of_continuousOn
    (contDiff_trineSpatialResidualHorizontal f₀).continuous.continuousOn
  obtain ⟨V,hV⟩ := hK'.exists_bound_of_continuousOn
    (contDiff_trineSpatialResidualVertical f₀).continuous.continuousOn
  obtain ⟨R,hR⟩ := hK'.exists_bound_of_continuousOn
    ((contDiffOn_trineSpatialResidualRead f₀).continuousOn.mono hKD)
  let C := max 0 (max H (max V R))
  refine ⟨C,le_max_left _ _,?_⟩
  intro f hf q hq v hv
  have hA : trineSpatialResidualAmbient f = trineSpatialResidualAmbient f₀ := by
    funext p
    unfold trineSpatialResidualAmbient
    rw [trineSpatialAmbientFeature_eq_of_midpoint f f₀ hf]
  have hH' : trineSpatialResidualHorizontal f = trineSpatialResidualHorizontal f₀ := by
    unfold trineSpatialResidualHorizontal
    rw [hA]
  have hR' : trineSpatialResidualRead f = trineSpatialResidualRead f₀ := by
    unfold trineSpatialResidualRead
    rw [hA]
  have hp : (q,v) ∈ K' := ⟨hq,ball_subset_closedBall hv⟩
  rw [hH',hA,hR']
  exact ⟨(hH _ hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hV _ hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (hR _ hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_operator_bounds_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_operator_bounds_of_midpoint
