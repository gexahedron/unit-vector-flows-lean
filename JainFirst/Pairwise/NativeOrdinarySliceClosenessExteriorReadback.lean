module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesComponentFrames
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesRetained
public import JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialStripTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.NativeInterface.V2.Strips

/-! Fixed ordinary components supply one physical inverse radius before
all neck lengths. The same compactified component tube reads both true
boundary traces. No new tube is substituted for the retained splice. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageRegularity
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "time" j => (ite (j = true) (1 : ℝ) 0)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Pt" => (Dart E → UnitSphere)
local notation "ι" => sphereProductInclusion (Dart E)

/-- A fixed compatible-core component has a smooth inverse on every
translated open band with one radius chosen before the band and shift.
Both original curved branes are read into their actual trace planes. -/
theorem exists_ordinary_component_physical_readback
    (axes : Dart E → Vec3) {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes))
    (align : Fibre ≃ₗᵢ[ℝ] Fibre) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ {A : StripData (sphereProductForm (Dart E))}
      {i o : mixedStageChord G A stage} (w : Strip A i o) (a : ℝ) (Ω : Set Point),
      (∀ z ∈ Floer.closedStrip ∩ Ω,
        dist (stripMap w.map z) (stripMap m.map (z + (a,0))) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ Ω) ∧
        (∀ z ∈ Floer.closedStrip ∩ Ω,
          ξ z ∈ ball 0 r ∧ mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
            ((stripParameter (z.1+a),chordParameter z.2),align (ξ z)) = stripMap w.map z) ∧
        (∀ j s, (s,time j) ∈ Ω → align (ξ (s,time j)) ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m T j (s+a)) := by
  obtain ⟨S,hrS,hTube,_,_,_,_⟩ :=
    exists_mixedStageCompatibleCore_spatialStripTube G φ axes m T 0 le_rfl r hr
  let r₀ := min S.radius r
  have hr₀ : 0 < r₀ := lt_min S.radius_pos hr
  obtain ⟨ρ,U,Q,hρ,hU,hRange,hQ,hQ₀,hRead⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m T hr₀
  have hRead' (p : Sq) (y : Pt) (hy : ‖ι y - ι (m.map p)‖ < ρ) :
      let x := Q (mixedStageCompatibleCoreSpatialFeatures G axes m T p,
        ι y - ι (m.map p))
      x ∈ ball 0 S.radius ∧ mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (p,x) = y := by
    obtain ⟨hx,he⟩ := hRead p y hy
    exact ⟨ball_subset_ball (min_le_left _ _) hx,he⟩
  obtain ⟨η,hη,hηρ,hTrace⟩ := exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius
    G φ axes m T S hTube hρ Q hRange hQ.continuousOn hQ₀ hRead'
  refine ⟨η,hη,fun w a Ω hClose ↦ ?_⟩
  let g (z : Point) := z + (a,0)
  let p (z : Point) : Sq := (stripParameter (g z).1,chordParameter (g z).2)
  let d (z : Point) := ι (stripMap w.map z) - ι (m.map (p z))
  let χ (z : Point) := mixedStageCompatibleCoreSpatialFeatureMap G axes m T (g z)
  let ξ (z : Point) := align.symm (Q (χ z,d z))
  have hNear (z : Point) (hz : z ∈ Floer.closedStrip ∩ Ω) : ‖d z‖ < η := by
    rw [← dist_eq_norm,mixedReadout_inclusion_dist]
    exact hClose z hz
  have hg (z : Point) (hz : z ∈ Floer.closedStrip) : g z ∈ Floer.closedStrip := by
    change (g z).2 ∈ Icc (0:ℝ) 1
    simpa only [g,Prod.snd_add,add_zero] using (show z.2 ∈ Icc (0:ℝ) 1 from hz)
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).comp
      (contDiff_id.add contDiff_const).contDiffOn hg
  have hd : ContDiffOn ℝ ∞ d Floer.closedStrip := by
    have h₀ : ContDiffOn ℝ ∞ (fun z : Point ↦ ι (stripMap w.map z)) Floer.closedStrip :=
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn w.smooth).contDiffOn
    have h₁ : ContDiffOn ℝ ∞ (fun z : Point ↦ ι (stripMap m.map (g z))) Floer.closedStrip :=
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn
        (m.smooth.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hg)).contDiffOn
    exact h₀.sub h₁
  refine ⟨ξ,align.symm.contDiff.comp_contDiffOn
    (hQ.comp ((hχ.mono inter_subset_left).prodMk (hd.mono inter_subset_left)) ?_),?_,?_⟩
  · intro z hz
    exact ⟨hRange (mem_range_self (p z)),mem_ball_zero_iff.mpr ((hNear z hz).trans_le hηρ)⟩
  · intro z hz
    obtain ⟨hx,hEq⟩ := hRead (p z) (stripMap w.map z) ((hNear z hz).trans_le hηρ)
    have hBall : Q (χ z,d z) ∈ ball (0:Fibre) r₀ := hx
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff,show ‖ξ z‖ = ‖Q (χ z,d z)‖ from align.symm.norm_map _]
      exact (mem_ball_zero_iff.mp hBall).trans_le (min_le_right _ _)
    · simpa only [ξ,χ,d,p,g,Prod.fst_add,Prod.snd_add,add_zero,
        LinearIsometryEquiv.apply_symm_apply,mixedStageCompatibleCoreSpatialFeatureMap] using hEq
  · intro j s hs
    let z : Point := (s,time j)
    have hz : z ∈ Floer.closedStrip ∩ Ω := ⟨by cases j <;> norm_num [z,Floer.closedStrip],hs⟩
    have hpar : p z = (stripParameter (s+a),if j then chordFinish else chordStart) := by
      cases j <;> simp [p,g,z,chordParameter]
    have hLabel : stripMap w.map z ∈ (mixedStageBoundaryBrane G φ stage j).support := by
      have hh := mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ
        (MixedStageCompatibleCoreMap.ofStrip G w) j (stripParameter s)
      cases j <;> simpa [z,stripMap,projIcc_of_mem,MixedStageCompatibleCoreMap.ofStrip] using hh
    have hD : ‖ι (stripMap w.map z) -
        ι (m.map (stripParameter (s+a),if j then chordFinish else chordStart))‖ < η := by
      simpa only [d,hpar] using hNear z hz
    have hh := hTrace j (s+a) (stripMap w.map z) hLabel hD
    change align (ξ z) ∈ _
    simpa only [ξ,LinearIsometryEquiv.apply_symm_apply,χ,d,
      mixedStageCompatibleCoreSpatialFeatureMap,g,p,hpar] using hh

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_ordinary_component_physical_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_ordinary_component_physical_readback
