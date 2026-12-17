module

public import JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
The original representative of each actual contracted fibre keeps a whole
surface germ at its output. The one-splice parent cut retains this germ
because its half-plane radius diverges toward the output.
-/

open Complex Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- The representative output at every actual fibre has a surface germ
in the corresponding original cut. -/
def AffineCutFamily.OutputGerms {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
    (C : AffineCutFamily A) : Prop :=
  ∀ w : Fin (A.contraction.tree.edges + 1),
    let d := T.domain (A.contraction.origin w)
    C.region (A.contraction.origin w) ∈ 𝓝[d.surface] (d.puncture 0)

private theorem parentCut_mem_nhdsWithin_output {n : ℕ} (d : Domain n) (a : Fin n) (r : ℝ) :
    parentCut d a r ∈ 𝓝[d.surface] (d.puncture 0) := by
  let f := outputFrame d
  let c : ℂ := (cutCenter d a r : ℂ)
  let m := innerRadius d a r
  let N (w : ℂ) := I * (1 + w) - c * (1 - w)
  let U := {w : ℂ | m * ‖1 - w‖ < ‖N w‖}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by dsimp only [N]; fun_prop)
  have h1 : (1 : ℂ) ∈ U := by
    change m * ‖1 - (1 : ℂ)‖ < ‖I * (1 + 1) - c * (1 - 1)‖
    simp only [sub_self, norm_zero, mul_zero, sub_zero, norm_mul, norm_I, one_mul]
    apply norm_pos_iff.mpr
    norm_num
  have hz : d.puncture 0 ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary 0)
  have hf : Tendsto f.toFun (𝓝[d.surface] (d.puncture 0)) (𝓝 1) := by
    rw [← outputFrame_output d]
    exact (f.continuous _ hz).mono (fun _ hzS ↦ hzS.1)
  filter_upwards [self_mem_nhdsWithin, hf.eventually (hU.mem_nhds h1)] with z hzS hcut
  let w := f.toFun z
  have hw := (outputFrame_on_surface hzS).2
  change w ≠ 1 at hw
  have hd : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hrad : rootOffset d a r w = N w / (1 - w) := by
    change I * (1 + w) / (1 - w) - c = (I * (1 + w) - c * (1 - w)) / (1 - w)
    field_simp
  refine ⟨hzS, ?_⟩
  change m < ‖rootOffset d a r w‖
  rw [hrad, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hd)]
  exact hcut

theorem singleAffineCutFamily_outputGerms (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : (T.singleAffineCutFamily hT a r hr hr').OutputGerms := by
  intro w
  let A := singleAt T hT a r hr hr'
  let v := A.contraction.origin w
  have hv : v ≠ a.succ := (retainedVertices a w).property
  change singleCutRegion T hT a r hr v ∈ 𝓝[(T.domain v).surface] ((T.domain v).puncture 0)
  rw [singleCutRegion, ite_eq_right hv]
  by_cases h : v = T.parent a
  · rw [ite_eq_left h, h]
    exact parentCut_mem_nhdsWithin_output _ _ _
  · rw [ite_eq_right h]
    exact self_mem_nhdsWithin

theorem AffineCutFamily.trans_outputGerms {step keep : Set (Fin T.edges)}
    {A : AffineContraction T hT step} (hsub : keep ⊆ step)
    {B : AffineContraction A.contraction.tree A.contraction.valid (A.contraction.pullbackKeep keep)}
    (C : AffineCutFamily A) (D : AffineCutFamily B) (hC : C.OutputGerms) (hD : D.OutputGerms) :
    (C.trans hsub D).OutputGerms := by
  intro w
  let U := A.contraction.tree
  let v := B.contraction.origin w
  let u := A.contraction.origin v
  let f := (A.gauge u).toFun
  let z := (T.domain u).puncture 0
  let S := (T.domain u).surface
  let R := (U.domain v).surface
  have hv : A.contraction.vertex u = v := A.contraction.vertex_origin v
  have hmark : f z = (U.domain v).puncture 0 := by
    have h := A.outputPoint_eq u
    rwa [hv] at h
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((T.domain u).puncture_mem_discBoundary 0)
  have hlim : Tendsto f (𝓝[S] z) (𝓝 (f z)) :=
    ((A.gauge u).continuous z hz).mono (fun _ hzS ↦ hzS.1)
  have htail : ∀ᶠ y in 𝓝[S] z, y ∈ C.region u := hC v
  have hSq : ∀ᶠ y in 𝓝[S] z, f y ∈ R := htail.mono fun y hy ↦ by
    have h := C.mapsTo u hy
    rwa [hv] at h
  have hlimR := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim hSq
  have hD' : D.region v ∈ 𝓝[R] (f z) := by
    rw [hmark]
    exact hD w
  filter_upwards [htail, hlimR.eventually hD'] with y hy hfy
  refine ⟨hy, ?_⟩
  change f y ∈ D.region (A.contraction.vertex u)
  rwa [hv]

private theorem outputGerms_congr {keep : Set (Fin T.edges)}
    {A B : AffineContraction T hT keep} {C : AffineCutFamily A} {D : AffineCutFamily B}
    (h : A = B) (hCD : HEq C D) : C.OutputGerms ↔ D.OutputGerms := by
  cases h
  cases hCD
  rfl

private theorem affineBoundedCuts_outputGerms (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    (affineBoundedCuts fuel T hT p hp hF).OutputGerms := by
  induction fuel generalizing T with
  | zero =>
    rw [affineBoundedCuts]
    intro w
    exact self_mem_nhdsWithin
  | succ fuel ih =>
    classical
    by_cases hall : ∀ e, p e = 0
    · let A := affineIdentity T hT {e | p e = 0} hall
      let D := identityCutFamily T hT {e | p e = 0} hall
      have hA : affineBounded (fuel + 1) T hT p hp hF = A := by
        simp only [affineBounded, dite_eq_left hall, A]
      have hD : HEq (affineBoundedCuts (fuel + 1) T hT p hp hF) D := by
        simp only [affineBoundedCuts, dite_eq_left hall, D]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      apply (outputGerms_congr hA hD).mpr
      intro w
      exact self_mem_nhdsWithin
    · let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have ha : p a ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem sewn hn)).2
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (lt_of_le_of_ne (hp a) ha.symm)
      have hr' : r < 1 / 4 := oneNodeScale_lt _
      let A := singleAt T hT a r hr hr'
      have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he hEq ↦ ha (hEq ▸ he)
      let q (e : Fin A.contraction.tree.edges) := p (A.contraction.retained e).val
      have hq (e : Fin A.contraction.tree.edges) : 0 ≤ q e := hp _
      have hFuel : A.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := affineBounded fuel A.contraction.tree A.contraction.valid q hq hFuel
      let C := singleAffineCutFamily T hT a r hr hr'
      let D := affineBoundedCuts fuel A.contraction.tree A.contraction.valid q hq hFuel
      have hA : affineBounded (fuel + 1) T hT p hp hF = A.trans hsub B := by
        rw [affineBounded, dite_eq_right hall]
      have hCD : HEq (affineBoundedCuts (fuel + 1) T hT p hp hF) (C.trans hsub D) := by
        simp only [affineBoundedCuts, dite_eq_right hall]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      apply (outputGerms_congr hA hCD).mpr
      have hc : C.OutputGerms := singleAffineCutFamily_outputGerms T hT a r hr hr'
      have hd : D.OutputGerms := ih A.contraction.tree A.contraction.valid q hq hFuel
      exact C.trans_outputGerms hsub D hc hd

theorem affineCutFamily_outputGerms (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) : (T.affineCutFamily hT p hp).OutputGerms :=
  affineBoundedCuts_outputGerms T.edges T hT p.1 hp le_rfl

end JainFirst.NativeInterface.V2.DomainTree
