module

public import JainFirst.Pairwise.TrineHeightCriticalClassBody
public import JainFirst.Pairwise.TrineHeightCriticalNeckMass
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.StripCore
import all JainFirst.StripBubble2Native

/-!
# The original critical source and principal labelled strip

The selected principal strip is retyped at its proved original endpoints.
Its stationary Hamiltonian map and zero integral labelled class are retained.
For every actual critical first-bubble witness, its full-area footprint gives
punctured uniform convergence on the complete native compact square, on that
same witness subsequence and without additional compactness selections.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

namespace TrineHeightCriticalBoundaryProfile

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- The literal original sequence after its retained profile shifts. -/
def shiftedSource (n : ℕ) : Strip D input output :=
  (u (P.subsequence n)).longitudinalShift (P.shift n)

/-- The actual stationary profile at its proved original source endpoints. -/
def principalStrip : Strip D input output := {
  P.profile.strip with
  atOutput := fun t ↦ by rw [P.profile.strip.atOutput, P.output_eq]
  atInput := fun t ↦ by rw [P.profile.strip.atInput, P.input_eq] }

@[simp] theorem principalStrip_map : P.principalStrip.map = P.profile.strip.map := rfl

theorem principalStrip_stationary : StationaryStrip D P.principalStrip := by
  intro z
  change P.profile.strip.map z = input.val z.2
  rw [P.stationary z, P.input_eq]

/-- The original Hamiltonian chord component has zero in the full integral
labelled group, not only after area or Maslov evaluation. -/
theorem principalStrip_polygonClass_zero : P.principalStrip.polygonClass = 0 :=
  stationaryStrip_polygonClass_zero P.principalStrip P.principalStrip_stationary

theorem shiftedSource_energy (n : ℕ) : (P.shiftedSource n).energy = 2 * Real.pi :=
  ((u (P.subsequence n)).longitudinalShift_energy (P.shift n)).trans
    (P.source_energy (P.subsequence n))

/-- The retained profile translation preserves the original full labelled
class, including the complete Hamiltonian chord paths. -/
theorem shiftedSource_polygonClass (n : ℕ) :
    (P.shiftedSource n).polygonClass = (u (P.subsequence n)).polygonClass := by
  apply (P.shiftedSource n).polygonClass_eq_of_translation (u (P.subsequence n)) (P.shift n)
  intro s t
  change ((u (P.subsequence n)).longitudinalShift (P.shift n)).map (stripParameter s,t) = _
  rw [Strip.longitudinalShift_map, compactStripShift_finite]

/-- The principal map is the original local limit away from the single
concentration point, with no change of source sequence. -/
theorem shiftedSource_local_convergence :
    TendstoLocallyUniformlyOn (fun n ↦ (P.shiftedSource n).complexMap)
      P.principalStrip.complexMap atTop (complexStrip \ {P.point}) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  simpa only [P.concentration_eq, Finset.coe_singleton, shiftedSource,
    principalStrip, Strip.complexMap, Function.comp_apply] using
    Metric.tendstoLocallyUniformlyOn_iff.1 P.profile.convergence

/-- Every actual first-bubble witness at the critical profile exhausts
the original energy on its own source subsequence. -/
theorem physicalFirstBubble_full_area {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi)) :
    ∀ n, (P.shiftedSource (w.sub n)).energy ≤ w.component.area trineProductForm := by
  intro n
  rw [P.shiftedSource_energy]
  exact trinePhysicalFirstBubble_two_pi_le_area w

/-- The same actual bubble subsequence converges uniformly to the
stationary principal map outside every compact-square neighbourhood
of its attaching point. Both full original end chords are included. -/
theorem physicalFirstBubble_compact_body
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi)) :
    ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter P.point.re, chordParameter P.point.im) →
        dist ((P.shiftedSource (w.sub n)).map z) (P.principalStrip.map z) < η := by
  apply trineHeight_critical_compact_body_of_exterior_mass ε D hH hε hπ
    (fun n ↦ P.shiftedSource (w.sub n)) P.principalStrip P.principalStrip_stationary
    (fun n ↦ (P.shiftedSource_energy (w.sub n)).le) P.point
  · exact nativeProfileLocallyUniformOn_subsequence P.shiftedSource_local_convergence
      w.strictMono.tendsto_atTop
  · exact w.mass_outside_ball_tendsto_zero (P.physicalFirstBubble_full_area w) zero_lt_one

end TrineHeightCriticalBoundaryProfile

end JainFirst.Pairwise.TrineAmbient
