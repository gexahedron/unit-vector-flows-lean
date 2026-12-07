module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! A genuinely injective continuous interval inside an actual local
one-dimensional quotient has open image and continuous inverse. The
argument is the real intermediate-value theorem on a short closed
subinterval within each chosen chart. -/

public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- Only the points in the image need local real charts. In particular
this applies to an index-two branch even before the other strata of its
native quotient have been classified. -/
theorem isOpenEmbedding_cylindrical_realRay_of_localRealCharts
    {Y : Type} [TopologicalSpace Y] {S : Set ℝ} (hS : IsOpen S)
    (f : S → Y) (hf : Continuous f) (hi : Injective f)
    (hChart : ∀ s, ∃ e : OpenPartialHomeomorph Y ℝ, f s ∈ e.source) :
    IsOpenEmbedding f := by
  classical
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi
  intro U hU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨e,he⟩ := hChart s
  let V : Set S := U ∩ f ⁻¹' e.source
  let W : Set ℝ := (Subtype.val : S → ℝ) '' V
  have hW : IsOpen W := hS.isOpenMap_subtype_val _ (hU.inter (e.open_source.preimage hf))
  have hsW : (s : ℝ) ∈ W := ⟨s,⟨hs,he⟩,rfl⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hsW)
  let a := (s : ℝ)-ε/2
  let b := (s : ℝ)+ε/2
  have ha : a < (s : ℝ) := by dsimp [a]; linarith
  have hb : (s : ℝ) < b := by dsimp [b]; linarith
  have hI : Icc a b ⊆ W := by
    intro x hx
    refine hBall (mem_ball.2 ?_)
    rw [Real.dist_eq]
    have hxa : (s : ℝ) - ε / 2 ≤ x := hx.1
    have hxb : x ≤ (s : ℝ) + ε / 2 := hx.2
    exact abs_lt.mpr ⟨by linarith only [hε,hxa],by linarith only [hε,hxb]⟩
  have hData (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ (hxS : x ∈ S), (⟨x,hxS⟩ : S) ∈ U ∧ f ⟨x,hxS⟩ ∈ e.source := by
    obtain ⟨w,hw,rfl⟩ := hI hx
    exact ⟨w.property,hw⟩
  let g (x : ℝ) : ℝ := if hx : x ∈ S then e (f ⟨x,hx⟩) else 0
  have hG (x : ℝ) (hx : x ∈ Icc a b) :
      g x = e (f ⟨x,(hData x hx).choose⟩) := by simp [g,(hData x hx).choose]
  have hGc : ContinuousOn g (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift (x : Icc a b) : S := ⟨x.val,(hData x.val x.property).choose⟩
    have hl : Continuous lift := continuous_subtype_val.subtype_mk _
    have hh := e.continuousOn.comp_continuous (hf.comp hl)
      (fun x : Icc a b ↦ (hData x.val x.property).choose_spec.2)
    exact hh.congr (fun x ↦ (hG x.val x.property).symm)
  have hGi : InjOn g (Icc a b) := by
    intro x hx y hy hxy
    rw [hG x hx,hG y hy] at hxy
    exact congrArg Subtype.val (hi (e.injOn
      (hData x hx).choose_spec.2 (hData y hy).choose_spec.2 hxy))
  let J := Ioo (min (g a) (g b)) (max (g a) (g b)) ∩ e.target
  have hsI : (s : ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hSg : g (s : ℝ) = e (f s) := hG _ hsI
  have hBetween : e (f s) ∈ Ioo (min (g a) (g b)) (max (g a) (g b)) := by
    rw [← hSg]
    rcases hGc.strictMonoOn_of_injOn_Icc' (ha.trans hb).le hGi with hMon | hAnti
    · have h₀ := hMon (left_mem_Icc.mpr (ha.trans hb).le) hsI ha
      have h₁ := hMon hsI (right_mem_Icc.mpr (ha.trans hb).le) hb
      exact ⟨(min_le_left _ _).trans_lt h₀,h₁.trans_le (le_max_right _ _)⟩
    · have h₀ := hAnti hsI (right_mem_Icc.mpr (ha.trans hb).le) hb
      have h₁ := hAnti (left_mem_Icc.mpr (ha.trans hb).le) hsI ha
      exact ⟨(min_le_right _ _).trans_lt h₀,h₁.trans_le (le_max_left _ _)⟩
  have hOpen : IsOpen (e.symm '' J) :=
    e.symm.isOpen_image_of_subset_source (isOpen_Ioo.inter e.open_target) inter_subset_right
  have hMem : f s ∈ e.symm '' J := ⟨e (f s),⟨hBetween,e.map_source he⟩,e.left_inv he⟩
  refine mem_of_superset (hOpen.mem_nhds hMem) ?_
  rintro _ ⟨z,hz,rfl⟩
  have hJ : z ∈ Set.uIcc (g a) (g b) := ⟨hz.1.1.le,hz.1.2.le⟩
  have hGc' : ContinuousOn g (Set.uIcc a b) := by
    simpa only [uIcc_of_le (ha.trans hb).le] using hGc
  obtain ⟨y,hy,hyz⟩ := intermediate_value_uIcc hGc' hJ
  have hyI : y ∈ Icc a b := by simpa only [uIcc_of_le (ha.trans hb).le] using hy
  let y' : S := ⟨y,(hData y hyI).choose⟩
  have hty' : f y' ∈ e.source := (hData y hyI).choose_spec.2
  exact ⟨y',(hData y hyI).choose_spec.1,(e.left_inv hty').symm.trans
    (congrArg e.symm ((hG y hyI).symm.trans hyz))⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.isOpenEmbedding_cylindrical_realRay_of_localRealCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.isOpenEmbedding_cylindrical_realRay_of_localRealCharts
