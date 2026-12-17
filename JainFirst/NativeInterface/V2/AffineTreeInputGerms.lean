module

public import JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V4.RelativeRescaling

/-!
The actual recursive cut keeps a whole surface germ at each surviving
input flag. This includes retained nodal inputs on partial faces and every
external input of the fully sewn polygon.
-/

open Complex Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice EdgeSetContraction

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- Every surviving input has a neighborhood along the original punctured
surface contained in its cut region. -/
def AffineCutFamily.InputGerms {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
    (C : AffineCutFamily A) : Prop :=
  ∀ x : T.KeptInput keep, C.region x.val.1 ∈ 𝓝[(T.domain x.val.1).surface] (T.inputPoint x.val)

private theorem tendsto_cutRadius_at_input {n m : ℕ} (d : Domain n) (e : Domain m)
    (a : Fin n) (r : ℝ) (f : DiscAutomorphism) (hOut : f.toFun (e.puncture 0) = 1) (i : Fin m) :
    Tendsto (fun z ↦ ‖rootOffset d a r (f.toFun z)‖) (𝓝[e.surface] (e.puncture i.succ))
      (𝓝 ‖rootOffset d a r (f.toFun (e.puncture i.succ))‖) := by
  have h₀ : e.puncture 0 ∈ closedDisc := sphere_subset_closedBall (e.puncture_mem_discBoundary 0)
  have h₁ : e.puncture i.succ ∈ closedDisc := sphere_subset_closedBall (e.puncture_mem_discBoundary i.succ)
  have hf : Tendsto f.toFun (𝓝[e.surface] (e.puncture i.succ)) (𝓝 (f.toFun (e.puncture i.succ))) :=
    (f.continuous (e.puncture i.succ) h₁).mono (fun _ hz ↦ hz.1)
  have hne : f.toFun (e.puncture i.succ) ≠ 1 := by
    intro he
    have h := V4.polygonDomain_puncture_injective e (f.inverse.1.injOn h₁ h₀ (he.trans hOut.symm))
    exact i.succ_ne_zero h
  have hC := (contDiffAt_inverseCayley hne).continuousAt.tendsto.comp hf
  exact (hC.sub tendsto_const_nhds).norm

private theorem parentCut_mem_nhdsWithin {n : ℕ} (d : Domain n) (a : Fin n) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 4) {i : Fin n} (hi : i ≠ a) :
    parentCut d a r ∈ 𝓝[d.surface] (d.puncture i.succ) := by
  have h := tendsto_cutRadius_at_input d d a r (outputFrame d) (outputFrame_output d) i
  have hmin := (innerRadius_lt_outer d a r).trans (parent_mark_outside d a r hr hr' ⟨i, hi⟩)
  filter_upwards [self_mem_nhdsWithin, h.eventually (Ioi_mem_nhds hmin)] with z hz hreg
  exact ⟨hz, hreg⟩

private theorem childCut_mem_nhdsWithin {n m : ℕ} (d : Domain n) (e : Domain m) (a : Fin n)
    (hc : 1 ≤ m) (r : ℝ) (hr : 0 < r) (i : Fin m) :
    childCut d e a hc r hr ∈ 𝓝[e.surface] (e.puncture i.succ) := by
  have h := tendsto_cutRadius_at_input d e a r (childGauge d e a hc r hr)
    (childGauge_output d e a hc r hr) i
  have hmax := (child_mark_inside d e a hc r hr i).trans_lt (innerRadius_lt_outer d a r)
  filter_upwards [self_mem_nhdsWithin, h.eventually (Iio_mem_nhds hmax)] with z hz hreg
  exact ⟨hz, hreg⟩

theorem singleAffineCutFamily_inputGerms (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : (T.singleAffineCutFamily hT a r hr hr').InputGerms := by
  rintro ⟨⟨v, i⟩, hx⟩
  change singleCutRegion T hT a r hr v ∈ 𝓝[(T.domain v).surface] ((T.domain v).puncture i.succ)
  by_cases hC : v = a.succ
  · subst v
    rw [singleCutRegion, ite_eq_left rfl]
    exact childCut_mem_nhdsWithin _ _ _ _ _ _ _
  · rw [singleCutRegion, ite_eq_right hC]
    by_cases hP : v = T.parent a
    · subst v
      rw [ite_eq_left rfl]
      have hi : i ≠ T.slot a := by
        intro hi
        subst i
        exact hx a (by simp) rfl
      exact parentCut_mem_nhdsWithin _ _ _ hr hr' hi
    · rw [ite_eq_right hP]
      exact self_mem_nhdsWithin

theorem AffineCutFamily.trans_inputGerms {step keep : Set (Fin T.edges)}
    {A : AffineContraction T hT step} (hsub : keep ⊆ step)
    {B : AffineContraction A.contraction.tree A.contraction.valid (A.contraction.pullbackKeep keep)}
    (C : AffineCutFamily A) (D : AffineCutFamily B) (hC : C.InputGerms) (hD : D.InputGerms) :
    (C.trans hsub D).InputGerms := by
  intro x
  let U := A.contraction.tree
  let x₁ := liftKeptInput hsub x
  let x₂ := A.contraction.restrictInputMap hsub x
  let v := x.val.1
  let w := A.contraction.vertex v
  let f := (A.gauge v).toFun
  let z := T.inputPoint x.val
  let S := (T.domain v).surface
  let R := (U.domain w).surface
  have hw : x₂.val.1 = w := A.contraction.input_vertex x₁
  have hmark : f z = U.inputPoint x₂.val := A.inputPoint_eq x₁
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((T.domain v).puncture_mem_discBoundary x.val.2.succ)
  have hlim : Tendsto f (𝓝[S] z) (𝓝 (f z)) :=
    ((A.gauge v).continuous z hz).mono (fun _ hzS ↦ hzS.1)
  have htail : ∀ᶠ y in 𝓝[S] z, y ∈ C.region v := hC x₁
  have hS : ∀ᶠ y in 𝓝[S] z, f y ∈ R := htail.mono fun _ hy ↦ C.mapsTo v hy
  have hlimR := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim hS
  have hD' : D.region w ∈ 𝓝[R] (f z) := by
    change D.region w ∈ 𝓝[(U.domain w).surface] (f z)
    rw [hmark, ← hw]
    exact hD x₂
  filter_upwards [htail, hlimR.eventually hD'] with y hy hfy
  exact ⟨hy, hfy⟩

private theorem affineBoundedCuts_inputGerms (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    (affineBoundedCuts fuel T hT p hp hF).InputGerms := by
  induction fuel generalizing T with
  | zero =>
    rw [affineBoundedCuts]
    intro x
    exact self_mem_nhdsWithin
  | succ fuel ih =>
    classical
    intro x
    by_cases hall : ∀ e, p e = 0
    · let A := affineIdentity T hT {e | p e = 0} hall
      let D := identityCutFamily T hT {e | p e = 0} hall
      have hA : affineBounded (fuel + 1) T hT p hp hF = A := by
        simp only [affineBounded, dite_eq_left hall, A]
      have hD : HEq (affineBoundedCuts (fuel + 1) T hT p hp hF) D := by
        simp only [affineBoundedCuts, dite_eq_left hall, D]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      rw [region_eq_of_heq hA hD x.val.1]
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
      rw [region_eq_of_heq hA hCD x.val.1]
      have hc : C.InputGerms := singleAffineCutFamily_inputGerms T hT a r hr hr'
      have hd : D.InputGerms := ih A.contraction.tree A.contraction.valid q hq hFuel
      exact C.trans_inputGerms hsub D hc hd x

theorem affineCutFamily_inputGerms (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) : (T.affineCutFamily hT p hp).InputGerms :=
  affineBoundedCuts_inputGerms T.edges T hT p.1 hp le_rfl

end JainFirst.NativeInterface.V2.DomainTree
