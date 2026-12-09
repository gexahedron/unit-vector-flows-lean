module

public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore

/-!
# The actual normalized native section has the original corrected derivative

The section here is the canonical completed spatial section built from the
recovered map's actual finite coefficients.  On its open local source it equals
the translated original restored section.  Equality on the smooth core follows
from the two actual physical residual formulas; continuity and core density
then prove equality on every completed state of that region.  Hence its native
linearization is exactly the original derivative at the retained correction.

The global off-region extensions need not agree.  No chart conjugacy is assumed.
This fixed-datum realization still leaves the full retained parameter-family
and zero-neighbourhood attachment to the native atlas as separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open Floer NativeInterface.V2 Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {X H M Amb : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  {S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre}
  {b : StripW1p δ S.planes 4} {hb : b ∈ S.tube.core}

namespace RecenteredFixedCoefficients

variable (C : RecenteredFixedCoefficients S b hb)

/-- The smaller realized tube, on the same original weighted completed source. -/
def tube : SpatialStripTube I (M := M) δ S.planes :=
  (recenteredTube S.tube b hb).shrink C.radius C.radius_pos C.radius_le

/-- The canonical completed native section of the actual recentered coefficients. -/
def sectionMap : StripW1p δ S.planes 4 → StripLp (E := X) 4 :=
  C.tube.spatialSection C.background C.domain C.domain_open
    (shiftedPrincipal A.principal) (shiftedZeroth A.principal A.zeroth)
    C.principal_smooth C.zeroth_smooth

/-- The actual spatial linearization of the same realized native coefficients. -/
def stateLinearization : StripW1p δ S.planes 4 →L[ℝ] StripLp (E := X) 4 :=
  C.tube.spatialLinearization C.background C.domain C.domain_open
    (shiftedPrincipal A.principal) (shiftedZeroth A.principal A.zeroth)
    C.principal_smooth C.zeroth_smooth

theorem tube_region_add {x : StripW1p δ S.planes 4} (hx : x ∈ C.tube.region) :
    b + x ∈ S.tube.region :=
  recenteredTube_region_add S.tube b hb
    ((recenteredTube S.tube b hb).shrink_region_subset C.radius C.radius_pos C.radius_le hx)

theorem tube_core_add {x : StripW1p δ S.planes 4} (hx : x ∈ C.tube.core) :
    b + x ∈ S.tube.core :=
  recenteredTube_core_add S.tube b hb
    (((recenteredTube S.tube b hb).shrink_core_iff C.radius C.radius_pos C.radius_le
      (C.tube.core_subset_region hx)).mp hx)

theorem tube_map {x : StripW1p δ S.planes 4} (hx : x ∈ C.tube.region) :
    C.tube.map x = S.tube.map (b + x) :=
  ((recenteredTube S.tube b hb).shrink_map C.radius C.radius_pos C.radius_le hx).trans
    (recenteredTube_map S.tube b hb
      ((recenteredTube S.tube b hb).shrink_region_subset C.radius C.radius_pos C.radius_le hx))

@[simp] theorem tube_map_zero : C.tube.map 0 = S.tube.map b := by
  simpa only [add_zero] using C.tube_map C.tube.zero_mem_region

theorem tube_frame {x : StripW1p δ S.planes 4} (hx : x ∈ C.tube.region)
    {z : Point} (hz : z ∈ closedStrip) :
    (C.tube.frame x z : X ≃L[ℝ] X) = S.tube.frame (b + x) z :=
  ((recenteredTube S.tube b hb).shrink_frame C.radius C.radius_pos C.radius_le hx hz).trans
    (recenteredTube_frame S.tube b hb
      ((recenteredTube S.tube b hb).shrink_region_subset C.radius C.radius_pos C.radius_le hx) hz)

theorem sectionMap_smooth : ContDiffOn ℝ ∞ C.sectionMap C.tube.region :=
  C.tube.spatialSection_smooth C.background C.domain C.domain_open
    (shiftedPrincipal A.principal) (shiftedZeroth A.principal A.zeroth)
    C.principal_smooth C.zeroth_smooth C.background_mem

@[simp] theorem sectionMap_zero : C.sectionMap 0 = 0 :=
  C.tube.spatialSection_zero C.background C.domain C.domain_open
    (shiftedPrincipal A.principal) (shiftedZeroth A.principal A.zeroth)
    C.principal_smooth C.zeroth_smooth

theorem hasFDerivAt_sectionMap_zero : HasFDerivAt C.sectionMap C.stateLinearization 0 :=
  C.tube.spatialSection_hasFDerivAt_zero C.background C.domain C.domain_open
    (shiftedPrincipal A.principal) (shiftedZeroth A.principal A.zeroth)
    C.principal_smooth C.zeroth_smooth C.background_mem

/-- The normalized zeroth coefficient vanishes because its centre is the actual
recovered solution of the original continuation equation. -/
theorem zeroth_at_zero (u : ContinuationStrip K lower upper input output)
    (hMap : S.tube.map b = u.map) {z : Point} (hz : z ∈ openStrip) :
    shiftedZeroth A.principal A.zeroth (C.background z, 0) = 0 := by
  rw [C.zeroth_native z hz 0 (mem_ball_self C.radius_pos)]
  change C.tube.continuationZerothResidualInFrame K z 0 = 0
  rw [C.tube.continuationZerothResidualInFrame_eq_framed_origin K hz]
  have hZero : continuationNativeResidual K (C.tube.map 0) z = 0 := by
    rw [C.tube_map_zero, hMap]
    exact u.equation z hz
  rw [hZero, map_zero]

/-- The canonical native section realizes the exact original fixed-datum
physical residual on its whole smooth core. -/
theorem sectionMap_physical_residual (u : ContinuationStrip K lower upper input output)
    (hMap : S.tube.map b = u.map)
    {x : StripW1p δ S.planes 4} (hx : x ∈ C.tube.core) :
    (C.sectionMap x : Point → X) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • C.tube.frame x z (continuationNativeResidual K (C.tube.map x) z) := by
  have hOff : ((0 : StripLp (E := X) 4) : Point → X) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • shiftedZeroth A.principal A.zeroth (C.background z, 0) := by
    filter_upwards [Lp.coeFn_zero X 4 ν,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzOpen
    rw [hz, C.zeroth_at_zero u hMap hzOpen, smul_zero]
    rfl
  have h := restoredSection_physical C.tube C.background C.domain C.domain_open
    (shiftedPrincipal A.principal) (shiftedZeroth A.principal A.zeroth)
    C.principal_smooth C.zeroth_smooth 0 K C.background_mem
    C.principal_native C.zeroth_native hOff hx
  simpa only [restoredSection, add_zero, sectionMap] using h

/-- The canonical native section agrees with the translated original section
on the dense original smooth core, by exact physical realization. -/
theorem sectionMap_eq_original_on_core (u : ContinuationStrip K lower upper input output)
    (hMap : S.tube.map b = u.map)
    {x : StripW1p δ S.planes 4} (hx : x ∈ C.tube.core) :
    C.sectionMap x = S.sectionMap (b + x) := by
  apply Lp.ext
  filter_upwards [C.sectionMap_physical_residual u hMap hx,
    S.physical_residual (b + x) (C.tube_core_add hx),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hn ho hz
  rw [C.tube_map (C.tube.core_subset_region hx),
    C.tube_frame (C.tube.core_subset_region hx) (Ioo_subset_Icc_self hz)] at hn
  exact hn.trans ho.symm

/-- Equality extends to every completed state in the actual local coordinate
region.  No global identity of the off-region section extensions is claimed. -/
theorem sectionMap_eq_original (u : ContinuationStrip K lower upper input output)
    (hMap : S.tube.map b = u.map) :
    EqOn C.sectionMap (fun x ↦ S.sectionMap (b + x)) C.tube.region := by
  have hCore : EqOn C.sectionMap (fun x ↦ S.sectionMap (b + x)) C.tube.core :=
    fun _ hx ↦ C.sectionMap_eq_original_on_core u hMap hx
  have hShift : ContinuousOn (fun x ↦ S.sectionMap (b + x)) C.tube.region :=
    S.sectionMap_smooth.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hx ↦ C.tube_region_add hx)
  exact hCore.of_subset_closure C.sectionMap_smooth.continuousOn hShift
    C.tube.core_subset_region C.tube.region_subset_closure_core

/-- The actual normalized native coefficient linearization is exactly the
original completed derivative at the correction.  This identity is derived
from physical readouts and local equality, with no conjugacy premise. -/
theorem stateLinearization_eq_original_derivative
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map) :
    C.stateLinearization = fderiv ℝ S.sectionMap b := by
  have hEq : C.sectionMap =ᶠ[𝓝 (0 : StripW1p δ S.planes 4)]
      (fun x ↦ S.sectionMap (b + x)) := by
    filter_upwards [C.tube.region_isOpen.mem_nhds C.tube.zero_mem_region] with x hx
    exact C.sectionMap_eq_original u hMap hx
  calc
    C.stateLinearization = fderiv ℝ C.sectionMap 0 := C.hasFDerivAt_sectionMap_zero.fderiv.symm
    _ = fderiv ℝ (fun x ↦ S.sectionMap (b + x)) 0 := hEq.fderiv_eq
    _ = fderiv ℝ S.sectionMap b := by rw [fderiv_comp_add_left, add_zero]

end RecenteredFixedCoefficients

/-- Actual original native end jets construct a coefficient realization whose
linearization equals the derivative at the retained corrected state. -/
theorem exists_actual_nativeLinearization_of_recovered
    [FiniteDimensional ℝ Amb]
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ C : RecenteredFixedCoefficients S b hb,
      C.tube.map 0 = u.map ∧ C.stateLinearization = fderiv ℝ S.sectionMap b := by
  obtain ⟨C⟩ := exists_recenteredFixedCoefficients S b hb u hMap hEnd
  exact ⟨C, C.tube_map_zero.trans hMap, C.stateLinearization_eq_original_derivative u hMap⟩

end JainFirst.Unconditional.ContinuationBreakingIndex
