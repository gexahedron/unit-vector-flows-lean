module

public import JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Unconditional.SelectedEndJets.Interfaces
public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Native.StripAnalysis.DecayingMembership
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic

public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
public import JainFirst.Floer.StripLongitudinalShift

/-! The exact preglue exterior formulas transfer end jets to its
nonsolution centre. The ambient displacement to an actual same-ended
strip is in the original weighted space. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.StageRegularity JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance inverseCoverageExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


variable {ax : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ ax F aL}
  {s : Finset E} {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m} {R δ rate : ℝ}

/-- The actual weighted ambient difference uses the original translated
left and right strips on their respective tails. The preglue itself is
not required to be a solution at the seam. -/
theorem memLp_actual_difference_of_spliced_end_jets
    (B : RestoredPreglue G φ P u v R δ) (hδ : δ < rate)
    (hW : AmbientEndJets G (P.data s) s i o rate)
    (hL : AmbientEndJets G (P.data s) s m o rate)
    (hR : AmbientEndJets G (P.data s) s i m rate) (w : Strip (P.data s) i o) :
    MemLp (stripJet δ (fun z : Point ↦ ι (stripMap w.map z) -
      ι (stripMap B.map z))) 4 μ := by
  let f : Point → Ambient := ι ∘ stripMap w.map
  let g : Point → Ambient := ι ∘ stripMap B.map
  let ends (out : Bool) (z : Point) := ι ((if out then o else i).val (chordParameter z.2))
  have hB := B.construction.physical G φ P
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn w.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hB.1).contDiffOn
  have hends (out : Bool) : ContDiffOn ℝ ∞ (ends out) Floer.closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn
      (if out then o else i).property.2.2.1).contDiffOn).comp contDiffOn_snd (fun _ hz ↦ hz)
  have fEnd (out : Bool) (k : ℕ) :
      ∃ C W : ℝ, 0 ≤ C ∧ 0 ≤ W ∧ ∀ z ∈ Floer.closedStrip,
        (if out then z.1 ≤ -W else W ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (f - ends out) Floer.closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|) := by
    obtain ⟨C,W,hC,hW₀,hb⟩ := hW w out k
    exact ⟨C,W,hC,hW₀,fun z hz hs ↦ hb z.1 z.2 hz hs⟩
  have gEnd (out : Bool) (k : ℕ) :
      ∃ C W : ℝ, 0 ≤ C ∧ 0 ≤ W ∧ ∀ z ∈ Floer.closedStrip,
        (if out then z.1 ≤ -W else W ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (g - ends out) Floer.closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|) := by
    cases out
    · let q := v.longitudinalShift (-R)
      obtain ⟨C,W,hC,hW₀,hdec⟩ := hR q false k
      refine ⟨C,max W 2,hC,zero_le_two.trans (le_max_right _ _),fun z hz hZ ↦ ?_⟩
      have hWz : W ≤ z.1 := (le_max_left _ _).trans hZ
      have hTwo : 2 ≤ z.1 := (le_max_right _ _).trans hZ
      let g₁ : Point → Ambient := ι ∘ stripMap q.map
      have he (y : Point) (hy : y ∈ Floer.closedStrip) (hy₁ : 1 < y.1) :
          (g - ends false) y = (g₁ - ends false) y := by
        have h := hB.2.2.2.2.2.2.1 y hy hy₁.le
        have hm : stripMap B.map y = stripMap q.map y := by
          dsimp only [q]
          rw [Strip.longitudinalShift_map,stripMap_compactStripShift]
          convert h using 2
          ext <;> simp [sub_eq_add_neg]
        exact congrArg (fun x ↦ ι x - ends false y) hm
      have hEv : g - ends false =ᶠ[𝓝[Floer.closedStrip] z] g₁ - ends false := by
        filter_upwards [self_mem_nhdsWithin,
          continuous_fst.continuousWithinAt.tendsto.eventually
            (Ioi_mem_nhds (one_lt_two.trans_le hTwo))] with y hy hy₁
        exact he y hy hy₁
      rw [hEv.iteratedFDerivWithin_eq (he z hz (one_lt_two.trans_le hTwo)) k]
      exact hdec z.1 z.2 hz hWz
    · let q := u.longitudinalShift R
      obtain ⟨C,W,hC,hW₀,hdec⟩ := hL q true k
      refine ⟨C,max W 2,hC,zero_le_two.trans (le_max_right _ _),fun z hz hZ ↦ ?_⟩
      have hWz : z.1 ≤ -W := hZ.trans (neg_le_neg (le_max_left _ _))
      have hTwo : z.1 ≤ -2 := hZ.trans (neg_le_neg (le_max_right _ _))
      let g₀ : Point → Ambient := ι ∘ stripMap q.map
      have he (y : Point) (hy : y ∈ Floer.closedStrip) (hy₁ : y.1 < -1) :
          (g - ends true) y = (g₀ - ends true) y := by
        have h := hB.2.2.2.2.2.1 y hy hy₁.le
        have hm : stripMap B.map y = stripMap q.map y := by
          dsimp only [q]
          rw [Strip.longitudinalShift_map,stripMap_compactStripShift]
          convert h using 2
          ext <;> simp
        exact congrArg (fun x ↦ ι x - ends true y) hm
      have hEv : g - ends true =ᶠ[𝓝[Floer.closedStrip] z] g₀ - ends true := by
        filter_upwards [self_mem_nhdsWithin,
          continuous_fst.continuousWithinAt.tendsto.eventually
            (Iio_mem_nhds (hTwo.trans_lt (by norm_num : (-2 : ℝ) < -1)))] with y hy hy₁
        exact he y hy hy₁
      rw [hEv.iteratedFDerivWithin_eq (he z hz (hTwo.trans_lt (by norm_num))) k]
      exact hdec z.1 z.2 hz hWz
  obtain ⟨C,S,_,_,hBound⟩ := exists_strip_firstJet_decay_of_jets (f-g) rate
    (exists_stripDifference_jet_decay f g ends hf hg hends rate fEnd gEnd)
  apply memLp_stripJet_of_exp_decay hδ (f-g) ((hf.sub hg).of_le (by simp)) (C := C) (R := S) ?_ 4
  intro z hz hS
  let L := fderivWithin ℝ (f-g) Floer.closedStrip z
  have hds : ‖L (1,0)‖ ≤ ‖L‖ := by simpa [Prod.norm_def] using L.le_opNorm (1,0)
  have hdt : ‖L (0,1)‖ ≤ ‖L‖ := by simpa [Prod.norm_def] using L.le_opNorm (0,1)
  have hv : ‖(f-g) z‖ ≤ ‖(f-g) z‖ + ‖L‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hD : ‖L‖ ≤ ‖(f-g) z‖ + ‖L‖ := le_add_of_nonneg_left (norm_nonneg _)
  exact (max_le hv (max_le (hds.trans hD) (hdt.trans hD))).trans
    (by simpa only [neg_mul] using hBound z hz hS)

end JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.memLp_actual_difference_of_spliced_end_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.memLp_actual_difference_of_spliced_end_jets
