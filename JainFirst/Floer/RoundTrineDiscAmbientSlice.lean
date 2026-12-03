module

public import JainFirst.Floer.RoundTrineDiscAmbientCoordinates
public import JainFirst.Floer.RoundTrineDiscMarkedCentre
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundTrineDiscMarkedCentre
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscTrineSlice

/-!
# The two genuine marked source directions in the real native model

The literal marked slice, its first-mark evaluation and the actual
source fields are converted through all three raw Cartesian slots.
The real native slice is exactly the same nonlinear centre gauge
as the already constructed weak graph slice.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 3000000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual normalized two-dimensional source slice in the physical model. -/
def roundTrineDiscAmbientSlice (hq : 2 < q) (i : Fin 3) :
    RoundTrineDiscAmbientGraph (q := q) i →L[ℝ] (ℝ × ℝ) :=
  (compactTrineSlice (triangleFactorRotation i) hq (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i)).comp
      (roundTrineDiscAmbientNativeEquiv i).toContinuousLinearMap

/-- The marked source derivative vectors in the true real native completion. -/
def roundTrineDiscAmbientOrbit (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    RoundTrineDiscAmbientGraph (q := q) i :=
  (roundTrineDiscAmbientNativeEquiv i).symm
    (compactTrineSourceOrbit (triangleFactorRotation i) hq (roundTrineNativePlanes i)
      (roundTrineNativePlanes_circle i) j)

/-- Coordinate conversion preserves each literal raw jet of the source orbit. -/
theorem roundTrineDiscAmbientOrbit_raw (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    ((roundTrineDiscAmbientOrbit hq i j).val : ℂ → T × T × T) =ᵐ[μ]
      surfaceJet compactDiscNorm closedDisc
        (roundTrineAmbientLinear.symm ∘ compactTrineSourceField (triangleFactorRotation i) j) := by
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let L := roundTrineAmbientLinear
  let y := compactTrineSourceOrbit (triangleFactorRotation i) hq (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i) j
  let x := G.symm y
  have h : (G x).val = compactDiscRawSlotMapLp L.toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  have h' := congrArg (compactDiscRawSlotMapLp L.symm.toContinuousLinearMap) h
  have hx : G x = y := G.apply_symm_apply y
  rw [hx, compactDiscRawSlotMapLp_symm_left] at h'
  rw [show (roundTrineDiscAmbientOrbit hq i j).val = x.val from rfl, ← h']
  exact compactDiscRawSlotMapLp_represented L.symm.toContinuousLinearMap y.val
    (contDiff_compactTrineSourceField (triangleFactorRotation i) j).contDiffOn
    (compactTrineSourceOrbit_raw (triangleFactorRotation i) hq (roundTrineNativePlanes i)
      (roundTrineNativePlanes_circle i) j)

@[simp] theorem roundTrineDiscAmbientSlice_orbit_zero (hq : 2 < q) (i : Fin 3) :
    roundTrineDiscAmbientSlice hq i (roundTrineDiscAmbientOrbit hq i 0) = (1, 0) := by
  change compactTrineSlice _ hq _ _
    ((roundTrineDiscAmbientNativeEquiv i) ((roundTrineDiscAmbientNativeEquiv i).symm _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact compactTrineSlice_sourceOrbit_zero (triangleFactorRotation i) hq _ _

@[simp] theorem roundTrineDiscAmbientSlice_orbit_one (hq : 2 < q) (i : Fin 3) :
    roundTrineDiscAmbientSlice hq i (roundTrineDiscAmbientOrbit hq i 1) = (0, 1) := by
  change compactTrineSlice _ hq _ _
    ((roundTrineDiscAmbientNativeEquiv i) ((roundTrineDiscAmbientNativeEquiv i).symm _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact compactTrineSlice_sourceOrbit_one (triangleFactorRotation i) hq _ _

/-- The native normalized slice and the exact graphical centre gauge
have exactly the same kernel, despite their different scale conventions. -/
theorem roundTrineDiscAmbientSlice_ker_iff (hq : 2 < q) (i : Fin 3)
    (x : RoundTrineDiscAmbientGraph (q := q) i) :
    x ∈ (roundTrineDiscAmbientSlice hq i).ker ↔
      roundTrineDiscAmbientWeakEquiv hq i x ∈ (roundTrineDiscMarkedSlice hq i).ker := by
  change trineSourceScale⁻¹ • (roundTrineDiscMarkedSlice hq i)
    (roundTrineDiscAmbientWeakEquiv hq i x) = 0 ↔
    (roundTrineDiscMarkedSlice hq i) (roundTrineDiscAmbientWeakEquiv hq i x) = 0
  exact smul_eq_zero_iff_right (inv_ne_zero trineSourceScale_ne_zero)

end JainFirst.NativeInterface.V2
