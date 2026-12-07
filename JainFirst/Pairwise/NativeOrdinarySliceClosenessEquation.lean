module

public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-! The exact restored completed section is zero on a recovered actual
ordinary strip in its original smooth core. The preglue need not solve
the equation and its original centre offset is not discarded. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m} {R δ : ℝ}

/-- The recovered state's equation is the actual completed one at its
retained neck, including the original offset of the preglue. -/
theorem nativeChart_section_zero_of_actual_core (B : RestoredPreglue G φ P u v R δ)
    (hδ : 0 < δ) (w : Strip (P.data s) i o) (b : StripW1p δ B.nativeChart.planes 4)
    (hb : b ∈ B.nativeChart.core) (hMap : B.nativeChart.map b = w.map) :
    B.nativeChart.sectionMap b = 0 := by
  have h := B.nativeChart_realized hδ
  have hAE := (h.2.2.2.2.2.2.2.2.2.1 b hb).2
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hAE,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hzOpen
  have he : stripResidual (P.data s) (B.nativeChart.map b) z = 0 := by
    rw [hMap]
    exact w.equation z hzOpen
  simpa only [he,map_zero,smul_zero,Pi.zero_apply] using hz

end JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.nativeChart_section_zero_of_actual_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.nativeChart_section_zero_of_actual_core
