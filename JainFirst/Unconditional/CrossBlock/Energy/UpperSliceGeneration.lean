module

public import JainFirst.Unconditional.CrossBlock.Energy.UpperFactor
public import JainFirst.Unconditional.CrossBlock.Energy.ProductPairSlices
public import JainFirst.Pairwise.NativeCylindricalTraceHomologyCover
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Slice generation of the upper label

The upper label of the literal product is `T × range Q` inside `Xₘ = (ℂ × (S² × S²)) × (D → S²)`, with `T` the
actual cylindrical trace. Both factors `ℂ × (S² × S²)` and `D → S²` are simply connected and the trace is nonempty
(`cylindricalTrace_nonempty`, from a polar point of the trace), so the general slice generation of product pairs
(`productPair_sliceGeneration`) gives `UpperSliceGeneration` for every nonempty remaining-factor set
(`upperSliceGeneration`). The trace and remaining-factor slice maps of `UpperFactor` are literally the slices of
the product pair.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti Topology

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false

variable (D : Type)

/-- The actual cylindrical trace is nonempty: it contains a polar point. -/
theorem cylindricalTrace_nonempty {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (cylindricalTrace hR).Nonempty := by
  let b : UnitSphere := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hb : 1 / 4 < |(b : Vec3) 2| := by
    have h : (b : Vec3) 2 = 1 := by simp [b]
    rw [h, abs_one]
    norm_num
  exact ⟨_, polarArc_mem_cylindricalTrace_of_quarter hR hsmall 0 b hb⟩

/-- The trace factor `ℂ × (S² × S²)` is simply connected. -/
theorem traceAmbient_simplyConnected : SimplyConnectedSpace (ℂ × (UnitSphere × UnitSphere)) := by
  let : SimplyConnectedSpace UnitSphere := TauCeti.simplyConnectedSpace_sphere_euclideanSpace
    (n := 2) (by decide)
  infer_instance

/-- **Slice generation of the upper label**, for every nonempty remaining-factor set. -/
theorem upperSliceGeneration {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) {rest : Set (D → UnitSphere)}
    (hrest : rest.Nonempty) : UpperSliceGeneration D hR rest := by
  let : SimplyConnectedSpace (ℂ × (UnitSphere × UnitSphere)) := traceAmbient_simplyConnected
  let : SimplyConnectedSpace (D → UnitSphere) := mixedStageCobordismRelativeSphereProduct_simplyConnected D
  intro B
  exact productPair_sliceGeneration (A := ℂ × (UnitSphere × UnitSphere)) (B := D → UnitSphere)
    (cylindricalTrace hR) rest (cylindricalTrace_nonempty hR hsmall) hrest B

end JainFirst.Unconditional.CrossBlock
