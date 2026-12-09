module

public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
public import Mathlib.Topology.Homotopy.Basic
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-! A radial homotopy in the original weighted tube, with its true
compactified physical map at every point of the radial segment. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local instance localClassFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)

local notation "X" => StripW1p δ planes 4
local notation "Square" => ChordInterval × ChordInterval

/-- Every point of the radial segment belongs to the very same open source
region, with its unchanged weighted completion and tangent planes. -/
theorem radial_mem_region {x : X} (hx : x ∈ S.region) (t : ChordInterval) :
    (t : ℝ) • x ∈ S.region := by
  change ‖S.value x‖ < S.radius at hx
  change ‖S.value ((t : ℝ) • x)‖ < S.radius
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hx

/-- The resulting homotopy is jointly continuous on the actual compactified
square, and evaluates to the original tube map on every radial state. -/
theorem exists_radial_native_homotopy {x : X} (hx : x ∈ S.region) :
    ∃ H : (S.map 0).Homotopy (S.map x),
      ∀ (t : ChordInterval) (q : Square), H (t,q) = S.map ((t : ℝ) • x) q := by
  let p : ChordInterval → X := fun t ↦ (t : ℝ) • x
  have hp : Continuous p := continuous_subtype_val.smul continuous_const
  have hm : Continuous (S.map ∘ p) :=
    S.continuousOn_map.comp_continuous hp (fun t ↦ radial_mem_region S hx t)
  let c : C(ChordInterval,C(Square,M)) := ⟨S.map ∘ p, hm⟩
  let H : (S.map 0).Homotopy (S.map x) :=
    { toContinuousMap := c.uncurry
      map_zero_left := fun q ↦ by
        change S.map ((0 : ℝ) • x) q = S.map 0 q
        rw [zero_smul]
      map_one_left := fun q ↦ by
        change S.map ((1 : ℝ) • x) q = S.map x q
        rw [one_smul] }
  exact ⟨H, fun _ _ ↦ rfl⟩

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.radial_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.radial_mem_region

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_radial_native_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_radial_native_homotopy
