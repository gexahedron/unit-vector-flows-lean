module

public import JainFirst.Pairwise.NativeCylindricalTrace
public import JainFirst.Pairwise.NativeCompletedTrace
import all JainFirst.Pairwise.PlaneHandleAnnulus
import all JainFirst.Pairwise.NativeCircleCollarFamily

/-! The global cylindrical carrier extends the original local circle trace literally. -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

/-- The actual local trace, with its circle fibre, maps into the single global
carrier through the corresponding part of the global annular handle. -/
def localCylindricalTraceInclusion {R : ℝ} (hR : 0 < R)
    (p : localAnnularTraceSource hR × Circle) : cylindricalTrace hR :=
  nonpolarCylindricalTracePiece hR
    (⟨localAnnularTrace hR p.1, Or.inl (mem_range_self p.1)⟩, p.2)

/-- The local inclusion is exactly the already constructed local circle lift;
the exterior and polar completion does not change this map. -/
theorem localCylindricalTraceInclusion_val {R : ℝ} (hR : 0 < R)
    (p : localAnnularTraceSource hR) (v : Circle) :
    (localCylindricalTraceInclusion hR (p, v) : ℂ × (UnitSphere × UnitSphere)) =
      completedCircleTrace hR horizontalTraceRotation (⟨p.val, p.property.1⟩, v) := by
  rfl

/-- Every point of the original local lift in the injective reduced chart
belongs to the global cylindrical trace. -/
theorem completedCircleTrace_mem_cylindricalTrace {R : ℝ} (hR : 0 < R)
    (p : localAnnularTraceSource hR) (v : Circle) :
    completedCircleTrace hR horizontalTraceRotation (⟨p.val, p.property.1⟩, v) ∈
      cylindricalTrace hR := by
  rw [← localCylindricalTraceInclusion_val hR p v]
  exact (localCylindricalTraceInclusion hR (p, v)).property

end JainFirst.Pairwise.GraphTrace
