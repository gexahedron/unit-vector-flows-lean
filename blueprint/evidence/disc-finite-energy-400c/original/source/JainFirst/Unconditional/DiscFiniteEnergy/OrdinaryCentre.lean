module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceCore
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.NativeDiscFacePreglueFibre

/-! The genuine ordinary disc preglue has square-integrable longitudinal
velocity at every positive scale. Outside its original insertion window it
is the full stationary Hamiltonian chord, not necessarily a constant point.
No equation or finite-energy assertion is imposed on the inserted centre. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscFiniteEnergy

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage DiscNonlinear
open JainFirst.Pairwise
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {side : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "ds" => ((1,0) : Point)

/-- The literal original centre's ambient longitudinal derivative lies in
L² for all ordinary stages, including the empty stage. -/
theorem ordinary_preglue_longitudinal_memLp_two
    (b : OrdinaryFaceFibre G φ P s x side) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun z ↦ fderiv ℝ
      (sphereProductInclusion (Dart E) ∘ stripMap (ordinaryPreglue b node hε)) z ds) 2 ν := by
  let γ : Point → (Dart E → Vec3) :=
    sphereProductInclusion (Dart E) ∘ stripMap (ordinaryPreglue b node hε)
  let u := chordStationaryStrip (P.data s) x
  let f : Point → (Dart E → Vec3) := sphereProductInclusion (Dart E) ∘ stripMap u.map
  have hγ : ContDiffOn ℝ ∞ γ Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn
      (ordinaryPreglue_geometry b node hε).1).contDiffOn
  have hf : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν :=
    sphereProduct_strip_longitudinal_memLp_two (Dart E) (P.data s) u
  let K : Set Point := Icc (node-1) (node+1) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hds : ContinuousOn (fun z : Point ↦ fderivWithin ℝ γ Floer.closedStrip z ds)
      Floer.closedStrip :=
    (hγ.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hds.mono (fun _ hz ↦ hz.2))
  let B : ℝ := |M|
  have hμ : ν K < (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ _) : ν K ≤ volume K).trans_lt hK.measure_lt_top
  have hB := memLp_indicator_const (μ := ν) 2
    hK.isClosed.measurableSet.nullMeasurableSet B (Or.inr hμ.ne)
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hreg : ContDiffOn ℝ 1 γ Floer.openStrip :=
    (hγ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hm : AEStronglyMeasurable (fun z : Point ↦ fderiv ℝ γ z ds) ν :=
    ((hreg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      continuousOn_const).aestronglyMeasurable ho.measurableSet
  apply (hf.norm.add hB).of_le hm
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  change ‖fderiv ℝ γ z ds‖ ≤ ‖‖fderiv ℝ f z ds‖ + K.indicator (fun _ ↦ B) z‖
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)),
      ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact (hM z hzK).trans ((le_abs_self M).trans (le_add_of_nonneg_left (norm_nonneg _)))
  · have hfar : (1:ℝ)/4 < |z.1-node| := by
      by_contra! hle
      have hh := abs_le.1 hle
      exact hzK ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,Ioo_subset_Icc_self hz⟩
    have hc : Continuous (fun q : Point ↦ |q.1-node|) :=
      (continuous_fst.sub continuous_const).abs
    have he : γ =ᶠ[𝓝 z] f := by
      filter_upwards [stripClosed_mem_nhds hz,
        continuousAt_const.eventually_lt hc.continuousAt hfar] with q hq hqfar
      exact congrArg (sphereProductInclusion (Dart E))
        (fibrePreglue_eq_chord_of_far (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
          b node hε hq hqfar.le)
    rw [he.fderiv_eq,indicator_of_notMem hzK,add_zero,norm_norm]

end JainFirst.Unconditional.DiscFiniteEnergy
