module

public import JainFirst.Floer.AffineCenteredCutFamily
public import JainFirst.NativeInterface.V2.AffineCutExclusiveGerms
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineCutExclusiveGerms
import JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.Coherence

/-! Surviving punctures retain exclusive collars on the actual centered tree cuts. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hN" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hN
local notation "S" => PolygonDomain.surface (T.affineParentDomain hT p hp)
local notation "Outer" => T.affineCenteredOuterCollar hT R p hp
local notation "Inner" => T.affineCenteredInnerCollar hT R p hp
local notation "distance" => T.affineCenteredNodeDistance hT p hN

variable (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)

local notation "C" => T.affineCenteredCutFamily hT R p hp hBound

/-- Being in the incoming inner collar and outside every outgoing outer collar
places a point entirely in the cut assigned to its source vertex. -/
theorem mem_affineCenteredExclusiveImage (v : Fin (T.edges + 1)) {y : ℂ}
    (hy : y ∈ S) (hIn : y ∈ T.incomingCollar Inner v)
    (hOut : ∀ e, T.parent e = v → y ∉ Outer e) : y ∈ (C).exclusiveImage v := by
  have hV : y ∈ T.affineCenteredImageRegion hT R p hp v := by
    refine ⟨hy, ?_, fun e he hI ↦ hOut e he (T.affineCenteredInner_subset_outer hT R p hp hBound e hI)⟩
    cases v using Fin.cases with
    | zero => simp only [incomingCollar_zero, mem_univ]
    | succ e =>
        rw [incomingCollar_succ] at hIn ⊢
        exact T.affineCenteredInner_subset_outer hT R p hp hBound e hIn
  refine ⟨(T.affineCenteredCutFamily_image_eq hT R p hp hBound v).symm ▸ hV, ?_⟩
  intro w hne _ hw
  rw [T.affineCenteredCutFamily_image_eq hT R p hp hBound w] at hw
  rcases T.affineCenteredImageRegion_overlap_adjacent hT R p hp hBound hne.symm hV hw with
    ⟨e, hev, hew⟩ | ⟨e, hew, hev⟩
  · have hO := hw.2.1
    rw [← hew, incomingCollar_succ] at hO
    exact hOut e hev hO
  · have hI := hIn
    rw [← hev, incomingCollar_succ] at hI
    exact hw.2.2 e hew hI

private theorem outputFrame_tendsto_at_inherited (v : Fin (T.edges + 1)) (i : Fin (T.arity v + 1)) :
    Tendsto ((outputFrame (T.domain v)).toFun ∘ ((A).gauge v).invFun)
      (𝓝[S] (((A).gauge v).toFun ((T.domain v).puncture i)))
      (𝓝 ((outputFrame (T.domain v)).toFun ((T.domain v).puncture i))) := by
  let d := T.domain v
  let g := (A).gauge v
  let z := d.puncture i
  have hz : z ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i)
  have hg : Tendsto g.invFun (𝓝[S] (g.toFun z)) (𝓝 z) := by
    have hcont := (g.continuous_inv (g.toFun z) (g.mapsTo_closed hz)).mono (fun _ (hy : _ ∈ S) ↦ hy.1)
    have ht := hcont.tendsto
    rwa [g.inverse.1 hz] at ht
  have hD : ∀ᶠ y in 𝓝[S] (g.toFun z), g.invFun y ∈ closedDisc :=
    (show ∀ᶠ y in 𝓝[S] (g.toFun z), y ∈ S from self_mem_nhdsWithin).mono
      (fun _ hy ↦ g.symm.mapsTo_closed hy.1)
  exact ((outputFrame d).continuous z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg hD)

private theorem outputCoordinate_tendsto_at_inheritedInput (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    Tendsto (outputHalfPlaneCoordinate (T.domain v) ∘ ((A).gauge v).invFun)
      (𝓝[S] (((A).gauge v).toFun ((T.domain v).puncture i.succ))) (𝓝 (finiteCoordinate (T.domain v) i : ℂ)) := by
  let x := finiteCoordinate (T.domain v) i
  have h := T.outputFrame_tendsto_at_inherited hT p hp v i.succ
  rw [outputFrame_input] at h
  have ht := (inverseCayley_continuousAt (realBoundaryPoint_ne_one x)).tendsto.comp h
  change Tendsto (outputHalfPlaneCoordinate (T.domain v) ∘ ((A).gauge v).invFun)
    (𝓝[S] (((A).gauge v).toFun ((T.domain v).puncture i.succ))) (𝓝 (inverseCayley (cayley (x : ℂ)))) at ht
  rw [inverseCayley_cayley (by simp)] at ht
  exact ht

private theorem outputCoordinate_eventually_large_at_inheritedOutput (v : Fin (T.edges + 1)) (c r : ℝ) :
    ∀ᶠ y in 𝓝[S] (((A).gauge v).toFun ((T.domain v).puncture 0)),
      r < ‖outputHalfPlaneCoordinate (T.domain v) (((A).gauge v).invFun y) - (c : ℂ)‖ := by
  let F := (outputFrame (T.domain v)).toFun ∘ ((A).gauge v).invFun
  let N (w : ℂ) := I * (1 + w) - (c : ℂ) * (1 - w)
  let U := {w : ℂ | r * ‖1 - w‖ < ‖N w‖}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by dsimp only [N]; fun_prop)
  have h1 : (1 : ℂ) ∈ U := by
    change r * ‖1 - (1 : ℂ)‖ < ‖I * (1 + 1) - (c : ℂ) * (1 - 1)‖
    simp only [sub_self, norm_zero, mul_zero, sub_zero, norm_mul, norm_I, one_mul]
    exact norm_pos_iff.mpr (by norm_num)
  have ht := T.outputFrame_tendsto_at_inherited hT p hp v 0
  rw [outputFrame_output] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually (hU.mem_nhds h1)] with y hy hw
  have hy' : y ∈ ((A).contraction.tree.domain ((A).contraction.vertex v)).surface := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp v]
    exact hy
  have hOrig := T.affineContract_inverse_maps_surface hT p hN v hy'
  have hne : F y ≠ 1 := (outputFrame_on_surface hOrig).2
  have hd : 1 - F y ≠ 0 := sub_ne_zero.mpr hne.symm
  change r < ‖inverseCayley (F y) - (c : ℂ)‖
  have hr : inverseCayley (F y) - (c : ℂ) = N (F y) / (1 - F y) := by
    dsimp only [inverseCayley, N]
    field_simp
  rw [hr, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hd)]
  exact hw

private theorem incomingInner_eventually_at_inheritedInput (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    ∀ᶠ y in 𝓝[S] (((A).gauge v).toFun ((T.domain v).puncture i.succ)), y ∈ T.incomingCollar Inner v := by
  cases v using Fin.cases with
  | zero => exact Filter.Eventually.of_forall (fun y ↦ by simp only [incomingCollar_zero, mem_univ])
  | succ e =>
      let d := T.domain e.succ
      let x : ℂ := (finiteCoordinate d i : ℂ)
      let o : ℂ := (finiteCoordinate d (T.affineFirstInput hT e.succ) : ℂ)
      have hDist : ‖x - o‖ < (R e.succ).output :=
        (R e.succ).inputCap_within_outputRadius i (w := x)
          (by simpa only [x, d, sub_self, norm_zero] using ((R e.succ).input_pos i).le)
      have ht := ((T.outputCoordinate_tendsto_at_inheritedInput hT p hp e.succ i).sub
        (tendsto_const_nhds (x := o))).norm
      filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hDist)] with y hy hnear
      rw [incomingCollar_succ]
      refine ⟨hy, ?_⟩
      have hy' : y ∈ ((A).contraction.tree.domain ((A).contraction.vertex e.succ)).surface := by
        rw [T.fibreSurface_eq_positiveSurface hT p hp e.succ]
        exact hy
      have hD := T.affineContract_neckCoordinate_on_fibre hT p hN e (hp e) y hy'
      change distance e y = _ at hD
      change distance e y ≤ T.edgeDilation hT p.1 e * (R e.succ).output
      rw [hD]
      exact mul_le_mul_of_nonneg_left (le_of_lt hnear) (edgeDilation_pos T hT p.1 hN e (hp e)).le

/-- Every surviving finite mark has a punctured neighborhood in its exclusive centered cut. -/
theorem affineCenteredCutFamily_exclusiveInputGerms : (C).ExclusiveInputGerms := by
  rintro ⟨⟨v,i⟩,hx⟩
  let z := ((A).gauge v).toFun ((T.domain v).puncture i.succ)
  change (C).exclusiveImage v ∈ 𝓝[((A).contraction.tree.domain ((A).contraction.vertex v)).surface] z
  rw [T.fibreSurface_eq_positiveSurface hT p hp v]
  have hOut (e : Fin T.edges) : ∀ᶠ y in 𝓝[S] z, T.parent e = v → y ∉ Outer e := by
    by_cases he : T.parent e = v
    · subst v
      have hne : i ≠ T.slot e := by
        intro hi
        apply hx e (hp e).ne'
        subst i
        rfl
      let d := T.domain (T.parent e)
      let c : ℂ := (finiteCoordinate d (T.slot e) : ℂ)
      have hDist : T.affineEdgeOuterRadius hT R e < ‖(finiteCoordinate d i : ℂ) - c‖ := by
        have hsep := (R (T.parent e)).input_separated i (T.slot e) hne
        change (R (T.parent e)).input (T.slot e) < _
        dsimp only [d,c]
        linarith only [hsep, (R (T.parent e)).input_pos i, (R (T.parent e)).input_pos (T.slot e)]
      have ht := ((T.outputCoordinate_tendsto_at_inheritedInput hT p hp (T.parent e) i).sub
        (tendsto_const_nhds (x := c))).norm
      exact (ht.eventually (lt_mem_nhds hDist)).mono (fun _ hy _ h ↦ (not_lt_of_ge (le_of_lt hy)) h.2)
    · exact Filter.Eventually.of_forall (fun _ he' ↦ (he he').elim)
  filter_upwards [self_mem_nhdsWithin, T.incomingInner_eventually_at_inheritedInput hT R p hp v i,
    eventually_all.2 hOut] with y hy hIn hOut
  exact T.mem_affineCenteredExclusiveImage hT R p hp hBound v hy hIn hOut

/-- The root output has a punctured neighborhood outside all outgoing centered collars. -/
theorem affineCenteredCutFamily_exclusiveOutputGerms : (C).ExclusiveOutputGerms := by
  intro w
  have hw : w = 0 := affinePositiveVertex_eq_zero T hT p hp w
  subst w
  change (C).exclusiveImage ((A).contraction.origin 0) ∈
    𝓝[((A).contraction.tree.domain 0).surface] (((A).contraction.tree.domain 0).puncture 0)
  have hmark := (A).outputPoint_eq 0
  rw [(A).contraction.vertex_zero] at hmark
  rw [(A).contraction.origin_zero, ← hmark, ← affineParentDomain_surface T hT p hp]
  have hOut (e : Fin T.edges) : ∀ᶠ y in 𝓝[S] (((A).gauge 0).toFun ((T.domain 0).puncture 0)),
      T.parent e = 0 → y ∉ Outer e := by
    by_cases he : T.parent e = 0
    · have ht := T.outputCoordinate_eventually_large_at_inheritedOutput hT p hp (T.parent e)
        (finiteCoordinate (T.domain (T.parent e)) (T.slot e)) (T.affineEdgeOuterRadius hT R e)
      change (∀ᶠ y in 𝓝[S] (((A).gauge (T.parent e)).toFun ((T.domain (T.parent e)).puncture 0)),
        T.affineEdgeOuterRadius hT R e < distance e y) at ht
      have ht' : ∀ᶠ y in 𝓝[S] (((A).gauge 0).toFun ((T.domain 0).puncture 0)),
          T.affineEdgeOuterRadius hT R e < distance e y := by rwa [← he]
      exact ht'.mono (fun _ hy _ h ↦ (not_lt_of_ge hy.le) h.2)
    · exact Filter.Eventually.of_forall (fun _ he' ↦ (he he').elim)
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 hOut] with y hy hOut
  exact T.mem_affineCenteredExclusiveImage hT R p hp hBound 0 hy (by simp only [incomingCollar_zero, mem_univ]) hOut

end JainFirst.NativeInterface.V2.DomainTree

