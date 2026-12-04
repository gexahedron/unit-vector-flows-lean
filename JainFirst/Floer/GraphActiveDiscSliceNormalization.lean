module

public import JainFirst.Floer.GraphDiscSliceNormalization
public import JainFirst.Floer.RoundTrineDiscAmbientFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundTrineDiscAmbientSlice
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm

/-!
# The actual marked-source vectors of the active graph-disc factors

These normalizations reuse the already identified physical source
reparametrization vectors of the moving trine and moving hemisphere.
The real sphere model receives those same vectors through its original
raw-jet equivalence. No unrelated kernel complement is selected.
-/

@[expose] public noncomputable section

open Complex Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The active trine uses its two original marked source orbit fields. -/
def graphActiveTrineDiscNormalization (hq : 2 < q) (i : Fin 3) :
    GraphDiscSliceNormalization (roundTrineAmbientResidualL (q := q) i) where
  slice := roundTrineDiscAmbientSlice hq i
  orbit₀ := roundTrineDiscAmbientOrbit hq i 0
  orbit₁ := roundTrineDiscAmbientOrbit hq i 1
  kernel₀ := roundTrineAmbientResidualL_orbit_zero hq i 0
  kernel₁ := roundTrineAmbientResidualL_orbit_zero hq i 1
  slice₀ := roundTrineDiscAmbientSlice_orbit_zero hq i
  slice₁ := roundTrineDiscAmbientSlice_orbit_one hq i

/-- The scalar hemisphere uses the genuine two source fields that fix
the boundary mark, with their original centre-slice normalization. -/
def graphActiveHemisphereScalarNormalization (hq : 2 < q) :
    GraphDiscSliceNormalization
      (compactDiscResidualL (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscScalarPlanes) where
  slice := roundTorusMovingHemisphereDiscScalarSlice hq
  orbit₀ := roundTorusMovingHemisphereDiscScalarOrbit hq 0
  orbit₁ := roundTorusMovingHemisphereDiscScalarOrbit hq 1
  kernel₀ := (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 0).2.2
  kernel₁ := (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 1).2.2
  slice₀ := (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).1
  slice₁ := (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).2

/-- The same hemisphere source directions in the actual sphere model;
all three original raw slots and the actual Lp target are transported. -/
def graphActiveHemisphereDiscNormalization (hq : 2 < q) :
    GraphDiscSliceNormalization (roundTorusMovingHemisphereDiscNativeResidual (q := q)) where
  slice := (roundTorusMovingHemisphereDiscScalarSlice hq).comp
    roundTorusMovingHemisphereDiscNativeEquiv.toContinuousLinearMap
  orbit₀ := roundTorusMovingHemisphereDiscNativeEquiv.symm
    (roundTorusMovingHemisphereDiscScalarOrbit hq 0)
  orbit₁ := roundTorusMovingHemisphereDiscNativeEquiv.symm
    (roundTorusMovingHemisphereDiscScalarOrbit hq 1)
  kernel₀ := by
    rw [roundTorusMovingHemisphereDiscNativeResidual.eq_def]
    change (roundDiscEquatorTargetEquiv (q := q)).symm
      (compactDiscResidualL roundTorusMovingHemisphereDiscScalarPlanes
        (roundTorusMovingHemisphereDiscNativeEquiv
          (roundTorusMovingHemisphereDiscNativeEquiv.symm _))) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply,
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 0).2.2, map_zero]
  kernel₁ := by
    rw [roundTorusMovingHemisphereDiscNativeResidual.eq_def]
    change (roundDiscEquatorTargetEquiv (q := q)).symm
      (compactDiscResidualL roundTorusMovingHemisphereDiscScalarPlanes
        (roundTorusMovingHemisphereDiscNativeEquiv
          (roundTorusMovingHemisphereDiscNativeEquiv.symm _))) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply,
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 1).2.2, map_zero]
  slice₀ := by
    change roundTorusMovingHemisphereDiscScalarSlice hq
      (roundTorusMovingHemisphereDiscNativeEquiv
        (roundTorusMovingHemisphereDiscNativeEquiv.symm _)) = (1, 0)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).1
  slice₁ := by
    change roundTorusMovingHemisphereDiscScalarSlice hq
      (roundTorusMovingHemisphereDiscNativeEquiv
        (roundTorusMovingHemisphereDiscNativeEquiv.symm _)) = (0, 1)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).2

/-- The resulting real native slice is exactly the original scalar
centre slice evaluated on the original raw-jet reader. -/
theorem graphActiveHemisphereDiscNormalization_slice (hq : 2 < q)
    (x : RoundTorusMovingHemisphereDiscNativeGraph (q := q)) :
    (graphActiveHemisphereDiscNormalization hq).slice x =
      roundTorusMovingHemisphereDiscScalarSlice hq
        (roundTorusMovingHemisphereDiscNativeEquiv x) := rfl

end JainFirst.NativeInterface.V2
