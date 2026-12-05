module

public import JainFirst.Pairwise.NativeBaseStagePreglueClass
public import JainFirst.Pairwise.NativeRestoredStageEnergyAdd
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
import all JainFirst.Pairwise.NativeRestoredStageEnergyAdd
import all JainFirst.Pairwise.NativeGraphStrips

/-!
# Exact energy and coefficients for the restored base and every stage

The actual all-stage homotopy is carried to the Hamiltonian final frame.
The original area functional and the original full matching chord terms
then give exact physical energy addition, including the protected base.
The same native recovery has the additive integral graph exponent and the
multiplicative coefficient used in the paper. These are implications for
zeros of the actual retained equation; existence of base-stage corrections
and coherent collars remain separate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseStagePreglueEnergyExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
  (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)

/-- Exact physical energy addition for every original restored zero at
every ordinary stage. Neither a native recovery, a class equation, an
energy equation nor a separate base nondegeneracy premise is supplied. -/
theorem eventually_restoredPreglue_nativeStrip_energy_add_allStage
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
      (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
      (hz : B.nativeChart.sectionMap b = 0),
      (restoredPreglue_nativeStrip G φ B hδ hH b hb hz).energy = u.energy + v.energy := by
  have hnd := JainFirst.Unconditional.OrderedLevels.stageNondegenerate G φ axes F aL P stage
  filter_upwards [eventually_restoredPreglue_region_relative_concatenation_allStage
    G φ P u v hδ.le] with R hR B hH b hb hz
  obtain ⟨q,hq₀,hq₁,H,hL,hU,hO,hI⟩ := hR B b hb
  exact energy_add_of_finalFrame_class G φ hnd
    (restoredPreglue_nativeStrip G φ B hδ hH b hb hz) u v
    (finalFrame_class_add_of_reparam_homotopy G
      (restoredPreglue_nativeStrip G φ B hδ hH b hb hz) u v q hq₀ hq₁ H hL hU hO hI)

/-- Exact original energy addition on the one retained framed family,
including its base-stage auxiliary axes and its unchanged original weight. -/
theorem eventually_retainedFrames_nativeStrip_energy_add_allStage
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (retainedFrames_nativeStrip G φ W R hR b hb hz).energy = u.energy + v.energy := by
  filter_upwards [eventually_restoredPreglue_nativeStrip_energy_add_allStage G φ P u v hw.1]
    with R hR hNeck b hb hz
  exact hR (W.restored R hNeck) (by
    rw [(W.restored_framed R hNeck).1]
    exact W.hamiltonian_eq) b hb hz

/-- An actually moving component makes every regional retained zero a
nonstationary native strip at sufficiently long necks, at every stage. -/
theorem eventually_retainedFrames_nativeStrip_nonstationary_allStage
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (hMoving : u.Nonstationary ∨ v.Nonstationary) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (retainedFrames_nativeStrip G φ W R hR b hb hz).Nonstationary := by
  have hPositive : 0 < u.energy + v.energy := by
    rcases hMoving with hu | hv
    · exact add_pos_of_pos_of_nonneg (u.energy_pos_of_nonstationary_hamiltonian hu) v.energy_nonneg
    · exact add_pos_of_nonneg_of_pos u.energy_nonneg (v.energy_pos_of_nonstationary_hamiltonian hv)
  filter_upwards [eventually_retainedFrames_nativeStrip_energy_add_allStage G φ P u v W]
    with R hR hNeck b hb hz
  by_contra hn
  have hZero := stageStrip_energy_eq_zero_of_not_nonstationary G
    (retainedFrames_nativeStrip G φ W R hNeck b hb hz) hn
  rw [hR hNeck b hb hz] at hZero
  exact hPositive.ne' hZero

/-- The literal native graph exponent of any actual retained zero is the
sum of the original component exponents, at the base as at a proper stage. -/
theorem eventually_retainedFrames_nativeStrip_exponent_add_allStage
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      GraphCoefficients.stageStripExponent G φ (retainedFrames_nativeStrip G φ W R hR b hb hz) =
        GraphCoefficients.stageStripExponent G φ u + GraphCoefficients.stageStripExponent G φ v := by
  filter_upwards [eventually_retainedFrames_nativeStrip_class_add_allStage G φ P u v W]
    with R hR hNeck b hb hz
  unfold GraphCoefficients.stageStripExponent
  rw [hR hNeck b hb hz, map_add]

/-- The original coefficient monomial multiplies on each genuine
retained correction, uniformly over its regional zeros and over every
commutative coefficient monoid. No weight identity is an input. -/
theorem eventually_retainedFrames_nativeStrip_monomial_mul_allStage
    {K : Type} [CommMonoid K] (f : E → Kˣ)
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (∏ e, f e ^ GraphCoefficients.stageStripExponent G φ
        (retainedFrames_nativeStrip G φ W R hR b hb hz) e) =
        (∏ e, f e ^ GraphCoefficients.stageStripExponent G φ u e) *
        (∏ e, f e ^ GraphCoefficients.stageStripExponent G φ v e) := by
  filter_upwards [eventually_retainedFrames_nativeStrip_exponent_add_allStage G φ P u v W]
    with R hR hNeck b hb hz
  rw [hR hNeck b hb hz]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

end JainFirst.Pairwise.NativeRestoredStage
