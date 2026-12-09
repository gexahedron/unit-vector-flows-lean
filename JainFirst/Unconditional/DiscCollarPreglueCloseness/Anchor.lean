module

public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.StripBubble3Boundary
import all JainFirst.StripBubble3Boundary

/-! The exterior stationary principal provides the actual real outer ray
anchor in the homogeneous neck comparison. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

theorem discOuterAnchorStraightened
    (hω : form.IsSymplectic) (x : HamiltonianChord D L₀ L₁)
    (u : ℕ → Strip D x x) (upper : Bool) (s : ℝ)
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop
      (complexStrip \ {boundaryAffine upper s 1 0}))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).complexMap
      (boundaryAffine upper s 1 (b : ℂ))) atTop (𝓝 (x.val chordStart)) := by
  let t : ChordInterval := if upper then chordFinish else chordStart
  let p : ℂ := boundaryAffine upper s 1 (b : ℂ)
  have ht : p.im = (t : ℝ) := by
    cases upper <;> simp [p,t,boundaryAffine,chordStart,chordFinish]
  have hpS : p ∈ complexStrip := by
    change p.im ∈ Icc (0 : ℝ) 1
    rw [ht]
    exact t.property
  have hp : p ∈ complexStrip \ {boundaryAffine upper s 1 0} := by
    refine ⟨hpS,?_⟩
    intro heq
    have h := congrArg Complex.re (mem_singleton_iff.1 heq)
    cases upper <;> simp [p,boundaryAffine] at h <;> linarith only [h,hb]
  have hLim := hBody.tendsto_at hp
  have hValue : (chordStationaryStrip D x).complexMap p = x.val t := by
    change x.val (chordParameter p.im) = x.val t
    rw [ht,show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  rw [hValue] at hLim
  let F : M → M := chordFlow D t 0
  have hF : Continuous F := (chordFlow_contMDiff D hω.isNondegenerate).continuous.comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hPoint : F (x.val t) = x.val chordStart := by
    change chordFlow D t 0 (x.val t) = x.val chordStart
    rw [← chord_eq_flow D hω.isNondegenerate x t,
      chordFlow_trans D hω.isNondegenerate,chordFlow_self]
  have hCon := (hF.tendsto (x.val t)).comp hLim
  rw [hPoint] at hCon
  apply hCon.congr
  intro n
  have hRead := congrArg (chordFlow D p.im 0)
    (chordFlowStraightenedStrip_complexMap_recover hω (u n) hpS)
  rw [chordFlow_trans D hω.isNondegenerate,chordFlow_self,ht] at hRead
  exact hRead.symm

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discOuterAnchorStraightened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discOuterAnchorStraightened
