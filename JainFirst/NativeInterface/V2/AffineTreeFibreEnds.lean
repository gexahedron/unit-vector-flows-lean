module

public import JainFirst.NativeInterface.V2.AffineTreeInputGerms
public import JainFirst.NativeInterface.V2.AffineTreeOutputGerms
public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.AffineTreeInputGerms
import all JainFirst.NativeInterface.V2.AffineTreeOutputGerms
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.TwoEdgeCornerEnds
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.Polygon

/-!
At each fixed nonnegative affine parameter, every marked end of the actual
contracted surface is inherited from its tracked original component. Deepen
its original chart inside the cut and a small target ball. This gives pairwise
disjoint marked ends on every actual fibre, including partial corners.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.StableStrip TwoEdgeCorner

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- Ordered brane pair at an input or at the output. -/
def punctureLabels (T : DomainTree O) (v : Fin (T.edges + 1)) (i : Fin (T.arity v + 1)) : O × O :=
  Fin.cases (T.outputLabels v) (fun k ↦ T.inputLabels ⟨v, k⟩) i

private theorem exists_deeperStableEnd_in_germ {n : ℕ} (d : Domain n) (i : Fin (n + 1))
    (S : Set ℂ) (hS : S ∈ 𝓝[d.surface] (d.puncture i)) :
    ∃ (r : ℝ) (hr : 0 ≤ r), MapsTo (deeperStableEnd d i r hr).toFun (endHalfStrip (decide (i = 0))) S := by
  let A := stableEndChart d i
  let out : Bool := decide (i = 0)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hS
  have hnear := Metric.tendstoUniformlyOn_iff.mp A.tendsTo_puncture ε hε
  have hcomp (q : ℝ × ℝ) (hq : q ∈ endHalfStrip out) (hd : dist (d.puncture i) (A.toFun q) < ε) :
      A.toFun q ∈ S :=
    hsub ⟨mem_ball.mpr (by simpa only [dist_comm] using hd), A.mapsTo_surface hq⟩
  change (∀ᶠ s in endFilter out, ∀ t ∈ Icc (0 : ℝ) 1, dist (d.puncture i) (A.toFun (s, t)) < ε) at hnear
  change ∃ (r : ℝ) (_ : 0 ≤ r), MapsTo (A.toFun ∘ cutShift out r) (endHalfStrip out) S
  cases ho : out
  · rw [ho] at hnear
    obtain ⟨c, hc⟩ := eventually_atTop.mp hnear
    let r := max 0 c
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hq' : q ∈ endHalfStrip false := hq
    have hcut : c ≤ (cutShift false r q).1 := by
      change c ≤ q.1 + r
      exact (le_max_right 0 c).trans (le_add_of_nonneg_left hq'.1)
    have ht : (cutShift false r q).2 ∈ Icc (0 : ℝ) 1 := by simpa [cutShift] using hq'.2
    exact hcomp _ (ho.symm ▸ cutShift_mem hr hq') (hc _ hcut _ ht)
  · rw [ho] at hnear
    obtain ⟨c, hc⟩ := eventually_atBot.mp hnear
    let r := max 0 (-c)
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hq' : q ∈ endHalfStrip true := hq
    have hcut : (cutShift true r q).1 ≤ c := by
      change q.1 + -r ≤ c
      linarith [show q.1 ≤ 0 from hq'.1, le_max_right (0 : ℝ) (-c)]
    have ht : (cutShift true r q).2 ∈ Icc (0 : ℝ) 1 := by simpa [cutShift] using hq'.2
    exact hcomp _ (ho.symm ▸ cutShift_mem hr hq') (hc _ hcut _ ht)

/-- A strip-like end of the actual target fibre, carried from one original
component with its actual gauge and the same ordered branes. -/
structure AffineFibreEnd {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
    (C : AffineCutFamily A) (w : Fin (A.contraction.tree.edges + 1))
    (j : Fin (A.contraction.tree.arity w + 1)) where
  vertex : Fin (T.edges + 1)
  index : Fin (T.arity vertex + 1)
  fibre : A.contraction.vertex vertex = w
  sourceChart : StripLikeEnd (T.domain vertex) index
  mark : (A.gauge vertex).toFun ((T.domain vertex).puncture index) = (A.contraction.tree.domain w).puncture j
  direction : (index = 0) ↔ (j = 0)
  labels : T.punctureLabels vertex index = A.contraction.tree.punctureLabels w j
  source_in_cut : MapsTo sourceChart.toFun (endHalfStrip (decide (index = 0))) (C.region vertex)
  target_in_ball : MapsTo ((A.gauge vertex).toFun ∘ sourceChart.toFun) (endHalfStrip (decide (index = 0)))
    (ball ((A.contraction.tree.domain w).puncture j) (stableEndRadius (A.contraction.tree.domain w)))

namespace AffineFibreEnd

variable {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep} {C : AffineCutFamily A}
variable {w : Fin (A.contraction.tree.edges + 1)} {j : Fin (A.contraction.tree.arity w + 1)}

/-- The transported original strip on the indicated actual contracted fibre. -/
def chart (E : AffineFibreEnd C w j) : StripLikeEnd (A.contraction.tree.domain w) j :=
  E.sourceChart.transportMarked (A.gauge E.vertex) E.mark E.direction (by
    intro q hq
    have h := C.mapsTo E.vertex (E.source_in_cut hq)
    rwa [E.fibre] at h)

theorem chart_apply (E : AffineFibreEnd C w j) (q : ℝ × ℝ) :
    E.chart.toFun q = (A.gauge E.vertex).toFun (E.sourceChart.toFun q) :=
  StripLikeEnd.transportMarked_apply ..

theorem chart_image_subset_ball (E : AffineFibreEnd C w j) :
    E.chart.toFun '' endHalfStrip (decide (j = 0)) ⊆
      ball ((A.contraction.tree.domain w).puncture j) (stableEndRadius (A.contraction.tree.domain w)) := by
  rintro _ ⟨q, hq, rfl⟩
  rw [chart_apply]
  exact E.target_in_ball ((decide_eq_decide.mpr E.direction).symm ▸ hq)

theorem pairwise_chart_images (E : ∀ j, AffineFibreEnd C w j) :
    Pairwise fun i j ↦ Disjoint ((E i).chart.toFun '' endHalfStrip (decide (i = 0)))
      ((E j).chart.toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hz hw
  let d := A.contraction.tree.domain w
  have hi := mem_ball.mp ((E i).chart_image_subset_ball hz)
  have hj := mem_ball.mp ((E j).chart_image_subset_ball hw)
  have ht := dist_triangle (d.puncture i) z (d.puncture j)
  rw [dist_comm (d.puncture i) z] at ht
  linarith [stableEndRadius_chord d hij, stableEndRadius_pos d]

end AffineFibreEnd

private def chooseAffineFibreEnd {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
    (C : AffineCutFamily A) (w : Fin (A.contraction.tree.edges + 1)) (j : Fin (A.contraction.tree.arity w + 1))
    (v : Fin (T.edges + 1)) (i : Fin (T.arity v + 1)) (hv : A.contraction.vertex v = w)
    (hmark : (A.gauge v).toFun ((T.domain v).puncture i) = (A.contraction.tree.domain w).puncture j)
    (hout : (i = 0) ↔ (j = 0)) (hlabels : T.punctureLabels v i = A.contraction.tree.punctureLabels w j)
    (hGerm : C.region v ∈ 𝓝[(T.domain v).surface] ((T.domain v).puncture i)) :
    AffineFibreEnd C w j := by
  let d := T.domain v
  let e := A.contraction.tree.domain w
  let g := A.gauge v
  let U := ball (e.puncture j) (stableEndRadius e)
  let S := C.region v ∩ g.toFun ⁻¹' U
  have hz : d.puncture i ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i)
  have hlim : Tendsto g.toFun (𝓝[d.surface] (d.puncture i)) (𝓝 (e.puncture j)) := by
    rw [← hmark]
    exact (g.continuous _ hz).mono (fun _ hzS ↦ hzS.1)
  have hU : U ∈ 𝓝 (e.puncture j) := ball_mem_nhds _ (stableEndRadius_pos e)
  have hS : S ∈ 𝓝[d.surface] (d.puncture i) := inter_mem hGerm (hlim.eventually hU)
  let h := exists_deeperStableEnd_in_germ d i S hS
  let r := Classical.choose h
  let hr := Classical.choose (Classical.choose_spec h)
  let B := deeperStableEnd d i r hr
  have hB : MapsTo B.toFun (endHalfStrip (decide (i = 0))) S := Classical.choose_spec (Classical.choose_spec h)
  exact
    { vertex := v
      index := i
      fibre := hv
      sourceChart := B
      mark := hmark
      direction := hout
      labels := hlabels
      source_in_cut := fun _ hq ↦ (hB hq).1
      target_in_ball := fun _ hq ↦ (hB hq).2 }

/-- Every marked end in the actual tracked corner has an original cut chart.
The output comes from the fibre representative. Each input uses the exact
surviving flag carried to that ordered input by the contraction. -/
def affineFibreEnd (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b)
    (hp : ∀ e, 0 ≤ p.1 e) :
    let A := T.affineContract hT p hp
    ∀ (w : Fin (A.contraction.tree.edges + 1)) (j : Fin (A.contraction.tree.arity w + 1)),
      AffineFibreEnd (T.affineCutFamily hT p hp) w j := by
  dsimp only
  let A := T.affineContract hT p hp
  let C := T.affineCutFamily hT p hp
  intro w j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · let v := A.contraction.origin w
    have hv : A.contraction.vertex v = w := A.contraction.vertex_origin w
    have hmark := A.outputPoint_eq v
    rw [hv] at hmark
    exact chooseAffineFibreEnd C w 0 v 0 hv hmark ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      (A.contraction.output_labels w).symm (affineCutFamily_outputGerms T hT p hp w)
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
    exact chooseAffineFibreEnd C w k.succ v x.val.2.succ hv.symm hmark hout hlabels.symm
      (affineCutFamily_inputGerms T hT p hp x)

end JainFirst.NativeInterface.V2.DomainTree
