module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGauge
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels

/-! The two literal boundary tracks in the actual tapered gauge, for arbitrary
physical maps including maps not defined continuously at their puncture. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)

theorem physicalGraphGauge_lower_membership
    (P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))) {z : R2} (hz : z.2 = 0)
    (x : M) :
    (physicalGraphGauge W forward (z,x)).2 ∈
      cobordismFixedBoundaryLower (movingProfile W forward (stripParameter z.1)) P ↔
      x ∈ cobordismFixedBoundaryLower W.outgoingProfile P := by
  change planarGaugeMotion W (originalClockExtended forward z) x ∈ _ ↔ _
  rw [show originalClockExtended forward z = movingBoundaryClock forward (stripParameter z.1) by simp [originalClockExtended,hz]]
  exact planarGaugeMotion_lower_iff W forward (stripParameter z.1) x P

theorem physicalGraphGauge_upper_value {z : R2} (hz : z.2 = 1) (x : M) :
    (physicalGraphGauge W forward (z,x)).2 = x := by
  change planarGaugeMotion W (originalClockExtended forward z) x = x
  simp [originalClockExtended,hz]

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.physicalGraphGauge_lower_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.physicalGraphGauge_lower_membership

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.physicalGraphGauge_upper_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.physicalGraphGauge_upper_value
