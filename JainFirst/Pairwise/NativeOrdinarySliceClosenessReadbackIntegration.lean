module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessPatch
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessWeightedAssembly
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.NativeInterface.V2.Sobolev

/-! The three uniquely matching local inverses become a single actual
weighted zero, with the original edge traces, section and offset. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" E => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m} {R δ : ℝ}

set_option quotPrecheck false in
local notation "planes" B:max =>
  mixedStageCompatibleCoreSpatialPlanes G φ (B).auxiliaryAxes
    (FullPhysicalPreglue.core G ((B).construction.physical G φ P)) (B).transport

/-- The exact trace and continuous-value clauses for pointwise gluing. -/
def recoveredCoordinatePoint
    (B : RestoredPreglue G φ P u v R δ) (η : ℝ) (z : Point) (x : Fibre E) : Prop :=
  ‖x‖ ≤ η ∧
  (z.2 = 0 → x ∈ (planes B) false z.1) ∧
  (z.2 = 1 → x ∈ (planes B) true z.1)

/-- Compatible original local inverses glue to the same weighted
actual zero, rather than only a pointwise map or a substitute equation. -/
theorem exists_actual_weighted_zero_of_three_readers
    (B : RestoredPreglue G φ P u v R δ) (w : Strip (P.data s) i o) (hδ : 0 < δ)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {e : Point → A} (he : MemLp (stripJet δ e) 4 μ) {K η : ℝ} (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hRad : η < B.coefficientSection.tube.radius)
    (L C Q : Point → Fibre E)
    (hL : ContDiffOn ℝ ∞ L (Floer.closedStrip ∩ {z | z.1 < -1}))
    (hC : ContDiffOn ℝ ∞ C (Floer.closedStrip ∩ {z | |z.1| ≤ 2}))
    (hQ : ContDiffOn ℝ ∞ Q (Floer.closedStrip ∩ {z | 1 < z.1}))
    (vL : ∀ z ∈ Floer.closedStrip, z.1 < -1 →
      B.coefficientSection.tube.tube (z,L z) = stripMap w.map z ∧ B.recoveredCoordinatePoint η z (L z) ∧
        ‖stripJet δ L z‖ ≤ K * ‖stripJet δ e z‖)
    (vC : ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
      B.coefficientSection.tube.tube (z,C z) = stripMap w.map z ∧ B.recoveredCoordinatePoint η z (C z))
    (vQ : ∀ z ∈ Floer.closedStrip, 1 < z.1 →
      B.coefficientSection.tube.tube (z,Q z) = stripMap w.map z ∧ B.recoveredCoordinatePoint η z (Q z) ∧
        ‖stripJet δ Q z‖ ≤ K * ‖stripJet δ e z‖) :
    ∃ b : StripW1p δ (planes B) 4,
      b ∈ B.coefficientSection.tube.region ∧ b ∈ B.coefficientSection.tube.core ∧
      B.coefficientSection.tube.map b = w.map ∧ B.coefficientSection.equation B.offset b = 0 ∧
      ‖B.coefficientSection.tube.fullBoundedValue b‖ ≤ η := by
  let T := B.coefficientSection.tube
  have inside {x : Fibre E} {z : Point} (hx : B.recoveredCoordinatePoint η z x) :
      x ∈ ball (0 : Fibre E) T.radius := mem_ball_zero_iff.mpr (hx.1.trans_lt hRad)
  obtain ⟨ξ,hs,hξ,hξL,hξC,hξQ⟩ :=
    exists_patched_original_strip_coordinate
      (fun z x ↦ T.tube (z,x)) (stripMap w.map) (fun z _ ↦ T.tube_injective z)
      (B.recoveredCoordinatePoint η) L C Q hL hC hQ
      (fun z hz hs ↦ ⟨inside (vL z hz hs).2.1,(vL z hz hs).1,(vL z hz hs).2.1⟩)
      (fun z hz hs ↦ ⟨inside (vC z hz hs).2,(vC z hz hs).1,(vC z hz hs).2⟩)
      (fun z hz hs ↦ ⟨inside (vQ z hz hs).2.1,(vQ z hz hs).1,(vQ z hz hs).2.1⟩)
  have hj := memLp_patched_original_jet_of_exterior_bounds δ K hK ξ L Q e hs he hξL hξQ
    (fun z hz hj ↦ (vL z hz hj).2.2)
    (fun z hz hj ↦ (vQ z hz hj).2.2)
  have ht (a : ℝ) : ξ (a,0) ∈ (planes B) false a ∧
      ξ (a,1) ∈ (planes B) true a := by
    exact ⟨(hξ (a,0) ⟨le_rfl,zero_le_one⟩).2.2.2.1 rfl,
      (hξ (a,1) ⟨zero_le_one,le_rfl⟩).2.2.2.2 rfl⟩
  exact B.exists_actual_weighted_zero_of_coordinate_readback
    hδ w ξ hs ht hj (K := 1) (fun _ _ ↦ by rw [one_mul]) hη hRad (fun z hz ↦ (hξ z hz).2.2.1) (fun z hz ↦ (hξ z hz).2.1)

end JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.exists_actual_weighted_zero_of_three_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.exists_actual_weighted_zero_of_three_readers
