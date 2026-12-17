module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
public import JainFirst.Unconditional.ContinuationChordEnds.Compactify

/-! Put the actual same spliced gauge and its inverse on the original
compactified parameter square, retaining both full transverse end maps. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer JainFirst.Unconditional.ContinuationChordEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type}

local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

/-- A single continuous scalar clock for the verified smooth transition, on
the original native compactified interval. Its two endpoints remain exactly
zero and one, so neither frozen transverse gauge is redefined. -/
theorem exists_continuationIndex_compactSpliceClock :
    ∃ c : C(ChordInterval, ℝ),
      (∀ s, c (stripParameter s) = Real.smoothTransition s) ∧
      c chordStart = 0 ∧ c chordFinish = 1 := by
  let f : Point → ℝ := fun z ↦ Real.smoothTransition z.1
  have hf : Continuous f := (Real.smoothTransition.contDiff (n := 0)).continuous.comp continuous_fst
  have hL : TendstoUniformlyOn (fun s t ↦ f (s,t))
      (fun t ↦ (ContinuousMap.const ChordInterval (0 : ℝ)) (chordParameter t)) atBot Width := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs t ht
    simpa only [f,ContinuousMap.const_apply,Real.smoothTransition.zero_of_nonpos hs,dist_self] using hε
  have hR : TendstoUniformlyOn (fun s t ↦ f (s,t))
      (fun t ↦ (ContinuousMap.const ChordInterval (1 : ℝ)) (chordParameter t)) atTop Width := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs t ht
    simpa only [f,ContinuousMap.const_apply,Real.smoothTransition.one_of_one_le hs,dist_self] using hε
  obtain ⟨g,hg,hgL,hgR⟩ := exists_square_of_chords hf.continuousOn hL hR
  let c : C(ChordInterval,ℝ) := ⟨fun t ↦ g (t,chordStart),g.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨c,fun s ↦ ?_,hgL chordStart,hgR chordStart⟩
  have hh := hg (s,0) (show (s, (0 : ℝ)) ∈ closedStrip from chordStart.property)
  change g (stripParameter s,chordParameter 0) = Real.smoothTransition s at hh
  change g (stripParameter s,chordStart) = Real.smoothTransition s
  have he : chordParameter (0 : ℝ) = chordStart := chordParameter_coe chordStart
  simpa only [he] using hh

/-- Both compactified components are the actual invertible real-linear
maps, not an interpolation of arbitrary terminal matrices. Their original
transverse endpoint clocks remain literal. -/
theorem exists_continuationIndex_compactSpliceFibre (am ap : ℝ) :
    ∃ k : C(Square,ℝ),
      (∀ s t, continuationIndexFibreShear (D := D) (k (stripParameter s,t)) =
        continuationIndexSplicedShear am ap (s,t)) ∧
      (∀ s t, continuationIndexFibreShear (D := D) (-k (stripParameter s,t)) =
        continuationIndexSplicedShear (-am) (-ap) (s,t)) ∧
      (∀ t, k (chordStart,t) = (t : ℝ) * am) ∧
      (∀ t, k (chordFinish,t) = (t : ℝ) * ap) := by
  obtain ⟨c,hc,hL,hR⟩ := exists_continuationIndex_compactSpliceClock
  let k : C(Square,ℝ) := ⟨fun q ↦ (q.2 : ℝ) * ((1-c q.1)*am+c q.1*ap),
    (continuous_subtype_val.comp continuous_snd).mul
      (((continuous_const.sub (c.continuous.comp continuous_fst)).mul continuous_const).add
        ((c.continuous.comp continuous_fst).mul continuous_const))⟩
  refine ⟨k,?_,?_,?_,?_⟩
  · intro s t
    change continuationIndexFibreShear (D := D) ((t : ℝ)*((1-c (stripParameter s))*am+c (stripParameter s)*ap)) = _
    simp only [hc,continuationIndexSplicedShear]
  · intro s t
    unfold continuationIndexSplicedShear
    congr 1
    change -((t : ℝ)*((1-c (stripParameter s))*am+c (stripParameter s)*ap)) =
      (t : ℝ)*((1-Real.smoothTransition s)*(-am)+Real.smoothTransition s*(-ap))
    rw [hc]
    ring
  · intro t
    change (t : ℝ) * ((1-c chordStart)*am+c chordStart*ap) = _
    rw [hL,sub_zero,one_mul,zero_mul,add_zero]
  · intro t
    change (t : ℝ) * ((1-c chordFinish)*am+c chordFinish*ap) = _
    rw [hR,sub_self,zero_mul,one_mul,zero_add]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndex_compactSpliceClock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndex_compactSpliceClock

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndex_compactSpliceFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndex_compactSpliceFibre
