module

public import JainFirst.NativeInterface.V2.AffineTreeFibreEnds
public import JainFirst.NativeInterface.V2.AffineCutExclusiveGerms
public import JainFirst.Floer.StripLikeEndLengthShift
import all JainFirst.NativeInterface.V2.AffineCutExclusiveGerms
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction

/-! Transport an arbitrary prescribed strip-like end into its exclusive cut image. -/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)}
variable {A : AffineContraction T hT keep} (C : AffineCutFamily A)
variable {w : Fin (A.contraction.tree.edges + 1)} {j : Fin (A.contraction.tree.arity w + 1)}

/-- The source flag of a surviving puncture under the actual contraction. -/
def AffineContraction.originalPuncture (A : AffineContraction T hT keep)
    (w : Fin (A.contraction.tree.edges + 1)) (j : Fin (A.contraction.tree.arity w + 1)) :
    Σ v : Fin (T.edges + 1), Fin (T.arity v + 1) :=
  Fin.cases ⟨A.contraction.origin w, 0⟩ (fun k ↦
    let x := A.contraction.inputs.symm ⟨w, k⟩
    ⟨x.val.1, x.val.2.succ⟩) j

private theorem originalPuncture_zero (A : AffineContraction T hT keep)
    (w : Fin (A.contraction.tree.edges + 1)) :
    A.originalPuncture w 0 = ⟨A.contraction.origin w, 0⟩ := by
  simp only [AffineContraction.originalPuncture, Fin.cases_zero]

private theorem originalPuncture_succ (A : AffineContraction T hT keep)
    (w : Fin (A.contraction.tree.edges + 1)) (k : Fin (A.contraction.tree.arity w)) :
    A.originalPuncture w k.succ =
      let x := A.contraction.inputs.symm ⟨w, k⟩
      ⟨x.val.1, x.val.2.succ⟩ := by
  simp only [AffineContraction.originalPuncture, Fin.cases_succ]

private theorem source_cutGerm_of_image {v : Fin (T.edges + 1)} {i : Fin (T.arity v + 1)}
    (hmark : (A.gauge v).toFun ((T.domain v).puncture i) = (A.contraction.tree.domain w).puncture j)
    {V : Set ℂ} (hV : V ∈ 𝓝[(A.contraction.tree.domain w).surface] ((A.contraction.tree.domain w).puncture j))
    (hVC : V ⊆ C.image v) :
    C.region v ∩ (A.gauge v).toFun ⁻¹' V ∈ 𝓝[(T.domain v).surface] ((T.domain v).puncture i) := by
  let d := T.domain v
  let e := A.contraction.tree.domain w
  let g := A.gauge v
  have hi : d.puncture i ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i)
  have hg : Tendsto g.toFun (𝓝[d.surface] (d.puncture i)) (𝓝 (e.puncture j)) := by
    rw [← hmark]
    exact (g.continuous _ hi).mono (fun _ hz ↦ hz.1)
  let P : Set ℂ := range e.puncture \ {e.puncture j}
  have hP : IsClosed P := ((finite_range e.puncture).subset sdiff_subset).isClosed
  have hj : e.puncture j ∈ Pᶜ := by
    intro h
    exact h.2 rfl
  have hS : ∀ᶠ z in 𝓝[d.surface] (d.puncture i), g.toFun z ∈ e.surface := by
    filter_upwards [self_mem_nhdsWithin, hg.eventually (hP.isOpen_compl.mem_nhds hj)] with z hz hzP
    refine ⟨g.mapsTo_closed hz.1, ?_⟩
    intro h
    have heq : g.toFun z = e.puncture j := by
      by_contra hne
      exact hzP ⟨h, hne⟩
    exact hz.2 ⟨i, g.inverse.1.injOn hi hz.1 (hmark.trans heq.symm)⟩
  have hgS := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g.toFun hg hS
  filter_upwards [self_mem_nhdsWithin, hgS.eventually hV] with z hz hzV
  have hm := C.inv_mem_region_of_mem_image (hVC hzV)
  rw [g.inverse.1 hz.1] at hm
  exact ⟨hm, hzV⟩

private theorem exists_markedFibreEnd_of_exclusiveGerm
    (B : ∀ v i, StripLikeEnd (T.domain v) i)
    {v : Fin (T.edges + 1)} {i : Fin (T.arity v + 1)} (hv : A.contraction.vertex v = w)
    (hmark : (A.gauge v).toFun ((T.domain v).puncture i) = (A.contraction.tree.domain w).puncture j)
    (hout : (i = 0) ↔ (j = 0)) (hlabels : T.punctureLabels v i = A.contraction.tree.punctureLabels w j)
    (hGerm : C.exclusiveImage v ∈ 𝓝[(A.contraction.tree.domain w).surface] ((A.contraction.tree.domain w).puncture j)) :
    ∃ (E : AffineFibreEnd C w j) (r : ℝ) (hr : 0 ≤ r),
      (⟨E.vertex, E.index⟩ : Σ v : Fin (T.edges + 1), Fin (T.arity v + 1)) = ⟨v, i⟩ ∧
      E.sourceChart = (B E.vertex E.index).deepen r hr ∧
      E.chart.toFun '' endHalfStrip (decide (j = 0)) ⊆ C.exclusiveImage E.vertex := by
  let e := A.contraction.tree.domain w
  let U := ball (e.puncture j) (stableEndRadius e)
  let V := C.exclusiveImage v ∩ U
  have hU : U ∈ 𝓝[e.surface] (e.puncture j) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (stableEndRadius_pos e))
  have hV : V ∈ 𝓝[e.surface] (e.puncture j) := inter_mem hGerm hU
  have hVC : V ⊆ C.image v := inter_subset_left.trans (C.exclusiveImage_subset_image v)
  obtain ⟨r, hr, hB⟩ := (B v i).exists_deepen_mapsTo (source_cutGerm_of_image C hmark hV hVC)
  let E : AffineFibreEnd C w j :=
    { vertex := v
      index := i
      fibre := hv
      sourceChart := (B v i).deepen r hr
      mark := hmark
      direction := hout
      labels := hlabels
      source_in_cut := fun _ hq ↦ (hB hq).1
      target_in_ball := fun _ hq ↦ (hB hq).2.2 }
  refine ⟨E, r, hr, rfl, rfl, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [AffineFibreEnd.chart_apply]
  exact (hB ((decide_eq_decide.mpr hout).symm ▸ hq)).2.1

/-- Every marked collar is the transport of the selected original collar after a finite
length shift. Its full image is contained in its owning cut and excludes all competitors. -/
theorem exists_exclusivePrescribedEnd
    (B : ∀ v i, StripLikeEnd (T.domain v) i) (hI : C.ExclusiveInputGerms) (hO : C.ExclusiveOutputGerms)
    (w : Fin (A.contraction.tree.edges + 1)) (j : Fin (A.contraction.tree.arity w + 1)) :
    ∃ (E : AffineFibreEnd C w j) (r : ℝ) (hr : 0 ≤ r),
      (⟨E.vertex, E.index⟩ : Σ v : Fin (T.edges + 1), Fin (T.arity v + 1)) = A.originalPuncture w j ∧
      E.sourceChart = (B E.vertex E.index).deepen r hr ∧
      E.chart.toFun '' endHalfStrip (decide (j = 0)) ⊆ C.exclusiveImage E.vertex := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · let v := A.contraction.origin w
    have hv : A.contraction.vertex v = w := A.contraction.vertex_origin w
    have hmark := A.outputPoint_eq v
    rw [hv] at hmark
    rw [originalPuncture_zero]
    exact exists_markedFibreEnd_of_exclusiveGerm C B hv hmark ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      (A.contraction.output_labels w).symm (hO w)
  · let y : A.contraction.tree.InputFlag := ⟨w, k⟩
    let x := A.contraction.inputs.symm y
    let v := x.val.1
    have hy : A.contraction.inputs x = y := A.contraction.inputs.apply_symm_apply y
    have hv := A.contraction.input_vertex x
    rw [hy] at hv
    have hmark := A.inputPoint_eq x
    rw [hy] at hmark
    have hlabels := A.contraction.input_labels x
    rw [hy] at hlabels
    have hout : (x.val.2.succ = 0) ↔ (k.succ = 0) :=
      ⟨fun h ↦ (x.val.2.succ_ne_zero h).elim, fun h ↦ (k.succ_ne_zero h).elim⟩
    have hGerm := hI x
    change C.exclusiveImage v ∈ 𝓝[(A.contraction.tree.domain (A.contraction.vertex v)).surface]
      ((A.gauge v).toFun (T.inputPoint x.val)) at hGerm
    rw [← hv, hmark] at hGerm
    rw [originalPuncture_succ]
    exact exists_markedFibreEnd_of_exclusiveGerm C B hv.symm hmark hout hlabels.symm hGerm

end JainFirst.NativeInterface.V2.DomainTree

