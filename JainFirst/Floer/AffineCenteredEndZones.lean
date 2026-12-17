module

public import JainFirst.Floer.AffineCenteredExclusiveGerms
public import JainFirst.Floer.AffineNeckFiniteMarks
import all JainFirst.Floer.AffineCenteredExclusiveGerms
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Exclusive centered neighborhoods of the actual inherited ends, before removing the finite marks. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "D" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "S" => PolygonDomain.surface (DomainTree.domain (D) 0)
local notation "pole" => PolygonDomain.puncture (DomainTree.domain (D) 0) 0
local notation "distNode" => T.affineCenteredNodeDistance hT p hn

private def outerBeforePunctures (e : Fin T.edges) : Set ℂ :=
  {y | (y ∈ closedDisc ∧ y ≠ pole) ∧ distNode e y < T.affineEdgeOuterRadius hT R e}

private def innerBeforePunctures (e : Fin T.edges) : Set ℂ :=
  {y | (y ∈ closedDisc ∧ y ≠ pole) ∧ distNode e y ≤ T.edgeDilation hT p.1 e * (R e.succ).output}

local notation "Outer" => T.outerBeforePunctures hT R p hp
local notation "Inner" => T.innerBeforePunctures hT R p hp

private theorem centeredDistance_eq_of_ne_output (e : Fin T.edges) {y : ℂ} (hy : y ∈ closedDisc) (h0 : y ≠ pole) :
    distNode e y = T.edgeDilation hT p.1 e *
      ‖outputHalfPlaneCoordinate (T.domain e.succ) (((A).gauge e.succ).invFun y) -
        (finiteCoordinate (T.domain e.succ) (T.affineFirstInput hT e.succ) : ℂ)‖ := by
  have hv := affinePositiveVertex_eq_zero T hT p hp ((A).contraction.vertex e.succ)
  exact T.affineContract_neckDistance_of_ne_output hT p hn e (hp e) y hy (hv.symm ▸ h0)

private theorem inner_subset_outer_before (hB : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (e : Fin T.edges) : Inner e ⊆ Outer e := fun _ h ↦ ⟨h.1,h.2.trans_lt (hB e)⟩

private theorem nested_before (e f : Fin T.edges) (hef : T.parent f = e.succ) : Outer f ⊆ Inner e := by
  intro y hY
  have hV : ‖outputHalfPlaneCoordinate (T.domain e.succ) (((A).gauge e.succ).invFun y) -
      (finiteCoordinate (T.domain e.succ) (T.affineFirstInput hT e.succ) : ℂ)‖ < (R e.succ).output := by
    have hCap : ‖outputHalfPlaneCoordinate (T.domain (T.parent f)) (((A).gauge (T.parent f)).invFun y) -
        (finiteCoordinate (T.domain (T.parent f)) (T.slot f) : ℂ)‖ ≤ (R (T.parent f)).input (T.slot f) := hY.2.le
    have h := (R (T.parent f)).inputCap_within_outputRadius (T.slot f) hCap
    rwa [hef] at h
  refine ⟨hY.1,?_⟩
  rw [T.centeredDistance_eq_of_ne_output hT p hp e hY.1.1 hY.1.2]
  exact (mul_lt_mul_of_pos_left hV (edgeDilation_pos T hT p.1 hn e (hp e))).le

private theorem siblings_disjoint_before (e f : Fin T.edges) (hef : T.parent e = T.parent f) (hne : e ≠ f) :
    Disjoint (Outer e) (Outer f) := by
  rw [Set.disjoint_left]
  intro y he hf
  exact T.inputFlags_caps_disjoint hT R
    (fun v ↦ outputHalfPlaneCoordinate (T.domain v) (((A).gauge v).invFun y))
    (i := T.nodalInput e) (j := T.nodalInput f) hef (fun h ↦ hne (nodalInput_injective hT h)) he.2.le hf.2.le

private def ownBeforePunctures (v : Fin (T.edges + 1)) : Set ℂ :=
  {y | (y ∈ closedDisc ∧ y ≠ pole) ∧ y ∈ T.incomingCollar Inner v ∧ ∀ e, T.parent e = v → y ∉ Outer e}

local notation "Own" => T.ownBeforePunctures hT R p hp

private theorem ownBeforePunctures_disjoint
    (hB : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    {v w : Fin (T.edges + 1)} (hvw : v ≠ w) {y : ℂ} (hv : y ∈ Own v) (hw : y ∈ Own w) : False := by
  have hI := T.inner_subset_outer_before hT R p hp hB
  have hLoc (i : Fin (T.edges + 1)) (hi : y ∈ Own i) : y ∈ T.rootedCollarRegion Outer Inner i := by
    refine ⟨?_,fun e he h ↦ hi.2.2 e he (hI e h)⟩
    cases i using Fin.cases with
    | zero => simp only [incomingCollar_zero, mem_univ]
    | succ e =>
      rw [incomingCollar_succ]
      exact hI e (by simpa only [incomingCollar_succ] using hi.2.1)
  rcases T.rootedCollarRegion_overlap_adjacent Outer Inner hI (T.nested_before hT R p hp) hT
    (T.siblings_disjoint_before hT R p hp) hvw (hLoc v hv) (hLoc w hw) with ⟨e,he,he'⟩ | ⟨e,he,he'⟩
  · have h := (hLoc w hw).1
    rw [← he',incomingCollar_succ] at h
    exact hv.2.2 e he h
  · have h := (hLoc v hv).1
    rw [← he',incomingCollar_succ] at h
    exact hw.2.2 e he h

private theorem ownBeforePunctures_at_input (x : T.KeptInput {e | p.1 e = 0}) {z : ℂ}
    (hz : z ∈ closedDisc) (hz₀ : z ≠ (T.domain x.val.1).puncture 0)
    (hCap : ‖outputHalfPlaneCoordinate (T.domain x.val.1) z - (finiteCoordinate (T.domain x.val.1) x.val.2 : ℂ)‖ ≤
      (R x.val.1).input x.val.2) : ((A).gauge x.val.1).toFun z ∈ Own x.val.1 := by
  rcases x with ⟨⟨v,i⟩,hx⟩
  change z ≠ (T.domain v).puncture 0 at hz₀
  change ‖outputHalfPlaneCoordinate (T.domain v) z - (finiteCoordinate (T.domain v) i : ℂ)‖ ≤ (R v).input i at hCap
  change ((A).gauge v).toFun z ∈ Own v
  let g := (A).gauge v
  let y := g.toFun z
  have ht : g.toFun ((T.domain v).puncture 0) = pole := by
    have h := (A).outputPoint_eq v
    rwa [affinePositiveVertex_eq_zero T hT p hp ((A).contraction.vertex v)] at h
  have hY : y ∈ closedDisc := g.mapsTo_closed hz
  have h₀ : y ≠ pole := fun h ↦ hz₀ (g.inverse.1.injOn hz
    (sphere_subset_closedBall ((T.domain v).puncture_mem_discBoundary 0)) (h.trans ht.symm))
  refine ⟨⟨hY,h₀⟩,?_,?_⟩
  · cases v using Fin.cases with
    | zero => simp only [incomingCollar_zero, mem_univ]
    | succ e =>
      rw [incomingCollar_succ]
      refine ⟨⟨hY,h₀⟩,?_⟩
      change distNode e y ≤ T.edgeDilation hT p.1 e * (R e.succ).output
      rw [T.centeredDistance_eq_of_ne_output hT p hp e hY h₀, g.inverse.1 hz]
      exact mul_le_mul_of_nonneg_left ((R e.succ).inputCap_within_outputRadius i hCap).le
        (edgeDilation_pos T hT p.1 hn e (hp e)).le
  · intro e he hout
    subst v
    have hn' : i ≠ T.slot e := fun h ↦ hx e (hp e).ne' (by subst i; rfl)
    have h := hout.2.le
    change ‖outputHalfPlaneCoordinate (T.domain (T.parent e)) (g.invFun (g.toFun z)) -
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e) : ℂ)‖ ≤ (R (T.parent e)).input (T.slot e) at h
    rw [g.inverse.1 hz] at h
    exact (R (T.parent e)).inputCaps_disjoint hn' hCap h

private theorem ownBeforePunctures_at_output {z : ℂ} (hz : z ∈ (T.domain 0).surface)
    (hEx : (R 0).output ≤ ‖outputHalfPlaneCoordinate (T.domain 0) z -
      (finiteCoordinate (T.domain 0) (T.affineFirstInput hT 0) : ℂ)‖) : ((A).gauge 0).toFun z ∈ Own 0 := by
  let g := (A).gauge 0
  have ht := (A).outputPoint_eq 0
  rw [(A).contraction.vertex_zero] at ht
  have h₀ : g.toFun z ≠ pole := by
    intro he
    exact hz.2 ⟨0,g.inverse.1.injOn (sphere_subset_closedBall ((T.domain 0).puncture_mem_discBoundary 0))
      hz.1 (ht.trans he.symm)⟩
  refine ⟨⟨g.mapsTo_closed hz.1,h₀⟩,by simp only [incomingCollar_zero, mem_univ],?_⟩
  intro e he hout
  have hEx' : (R (T.parent e)).output ≤ ‖outputHalfPlaneCoordinate (T.domain (T.parent e))
      (((A).gauge (T.parent e)).invFun (g.toFun z)) -
      (finiteCoordinate (T.domain (T.parent e)) (T.affineFirstInput hT (T.parent e)) : ℂ)‖ := by
    rw [he]
    change (R 0).output ≤ ‖outputHalfPlaneCoordinate (T.domain 0) (g.invFun (g.toFun z)) - _‖
    rwa [g.inverse.1 hz.1]
  have hsep := (R (T.parent e)).outputExterior_away_inputCaps (T.slot e) hEx'
  have hOut : distNode e (g.toFun z) < (R (T.parent e)).input (T.slot e) := hout.2
  change 2 * (R (T.parent e)).input (T.slot e) < distNode e (g.toFun z) at hsep
  linarith only [hOut,hsep,(R (T.parent e)).input_pos (T.slot e)]

private theorem finitePuncture_coordinate {n : ℕ} (d : Domain n) (i : Fin n) :
    outputHalfPlaneCoordinate d (d.puncture i.succ) = (finiteCoordinate d i : ℂ) := by
  unfold outputHalfPlaneCoordinate
  rw [outputFrame_input]
  change inverseCayley (cayley (finiteCoordinate d i : ℂ)) = _
  exact inverseCayley_cayley (by simp)

private theorem ownBeforePunctures_maps_surface
    (hB : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (T.domain v).surface)
    (hV : ((A).gauge v).toFun z ∈ Own v) : ((A).gauge v).toFun z ∈ S := by
  refine ⟨hV.1.1,?_⟩
  rintro ⟨k,hk⟩
  cases k using Fin.cases with
  | zero => exact hV.1.2 hk.symm
  | succ k =>
    let y : (D).InputFlag := ⟨0,k⟩
    generalize hx : (A).contraction.inputs.symm y = x
    have hy : (A).contraction.inputs x = y := by
      rw [← hx,Equiv.apply_symm_apply]
    rcases x with ⟨⟨w,i⟩,hKeep⟩
    have h := (A).inputPoint_eq (⟨⟨w,i⟩,hKeep⟩ : T.KeptInput {e | p.1 e = 0})
    rw [hy] at h
    have hY : ((A).gauge w).toFun ((T.domain w).puncture i.succ) = ((A).gauge v).toFun z := h.trans hk
    by_cases hv : w = v
    · subst w
      have ht := ((A).gauge v).inverse.1.injOn
        (sphere_subset_closedBall ((T.domain v).puncture_mem_discBoundary i.succ)) hz.1 hY
      exact hz.2 ⟨i.succ,ht⟩
    · have hne : (T.domain w).puncture i.succ ≠ (T.domain w).puncture 0 := by
        intro hP
        have ht := outputFrame_input (T.domain w) i
        rw [hP,outputFrame_output] at ht
        exact realBoundaryPoint_ne_one _ ht.symm
      have hg := T.ownBeforePunctures_at_input hT R p hp ⟨⟨w,i⟩,hKeep⟩
        (sphere_subset_closedBall ((T.domain w).puncture_mem_discBoundary i.succ)) hne
        (by rw [finitePuncture_coordinate,sub_self,norm_zero]; exact ((R w).input_pos i).le)
      rw [hY] at hg
      exact T.ownBeforePunctures_disjoint hT R p hp hB (fun he ↦ hv he.symm) hV hg

variable (hB : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)

local notation "C" => T.affineCenteredCutFamily hT R p hp hB

private theorem ownBeforePunctures_exclusiveImage (v : Fin (T.edges + 1)) {z : ℂ}
    (hz : z ∈ (T.domain v).surface) (hV : ((A).gauge v).toFun z ∈ Own v) :
    ((A).gauge v).toFun z ∈ (C).exclusiveImage v := by
  let y := ((A).gauge v).toFun z
  have hy := T.ownBeforePunctures_maps_surface hT R p hp hB v hz hV
  rw [← affineParentDomain_surface T hT p hp] at hy
  refine T.mem_affineCenteredExclusiveImage hT R p hp hB v hy ?_ (fun e he hO ↦ hV.2.2 e he ⟨hV.1,hO.2⟩)
  cases v using Fin.cases with
  | zero => simp only [incomingCollar_zero,mem_univ]
  | succ e =>
    have h := hV.2.1
    rw [incomingCollar_succ] at h ⊢
    exact ⟨hy,h.2⟩

/-- The whole prepared input cap of a surviving flag maps to its true exclusive region. -/
theorem centeredOriginalInputCap_exclusive (x : T.KeptInput {e | p.1 e = 0}) {z : ℂ}
    (hz : z ∈ (T.domain x.val.1).surface)
    (hCap : ‖outputHalfPlaneCoordinate (T.domain x.val.1) z - (finiteCoordinate (T.domain x.val.1) x.val.2 : ℂ)‖ ≤
      (R x.val.1).input x.val.2) : ((A).gauge x.val.1).toFun z ∈ (C).exclusiveImage x.val.1 :=
  T.ownBeforePunctures_exclusiveImage hT R p hp hB x.val.1 hz
    (T.ownBeforePunctures_at_input hT R p hp x hz.1 (fun he ↦ hz.2 ⟨0,he.symm⟩) hCap)

/-- The whole prepared output exterior maps to the root's exclusive region. -/
theorem centeredOriginalOutputExterior_exclusive {z : ℂ} (hz : z ∈ (T.domain 0).surface)
    (hEx : (R 0).output ≤ ‖outputHalfPlaneCoordinate (T.domain 0) z -
      (finiteCoordinate (T.domain 0) (T.affineFirstInput hT 0) : ℂ)‖) :
    ((A).gauge 0).toFun z ∈ (C).exclusiveImage 0 :=
  T.ownBeforePunctures_exclusiveImage hT R p hp hB 0 hz (T.ownBeforePunctures_at_output hT R p hp hz hEx)

/-- The selected input half-strip fits its exclusive cut with its original cutoff. -/
theorem centeredPreparedInputChart_exclusive (x : T.KeptInput {e | p.1 e = 0}) :
    MapsTo (((A).gauge x.val.1).toFun ∘ ((R x.val.1).chart x.val.2.succ).toFun)
      (endHalfStrip false) ((C).exclusiveImage x.val.1) := by
  intro u hu
  have hu' : u ∈ endHalfStrip (decide (x.val.2.succ = 0)) := by
    simpa only [Fin.succ_ne_zero, decide_false] using hu
  refine T.centeredOriginalInputCap_exclusive hT R p hp hB x (((R x.val.1).chart x.val.2.succ).mapsTo_surface hu') ?_
  rw [(R x.val.1).chart_apply x.val.2.succ hu.2]
  exact (R x.val.1).input_displacement x.val.2 hu

/-- The selected output half-strip fits its exclusive cut with its original cutoff. -/
theorem centeredPreparedOutputChart_exclusive :
    MapsTo (((A).gauge 0).toFun ∘ ((R 0).chart 0).toFun) (endHalfStrip true) ((C).exclusiveImage 0) := by
  intro u hu
  have hu' : u ∈ endHalfStrip (decide ((0 : Fin (T.arity 0 + 1)) = 0)) := by
    simpa only [decide_true] using hu
  refine T.centeredOriginalOutputExterior_exclusive hT R p hp hB (((R 0).chart 0).mapsTo_surface hu') ?_
  rw [(R 0).chart_apply 0 hu.2]
  exact (R 0).output_displacement hu

end JainFirst.NativeInterface.V2.DomainTree

