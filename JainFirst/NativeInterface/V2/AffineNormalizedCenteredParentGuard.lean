module

public import JainFirst.NativeInterface.V2.AffineNormalizedPathEmbed
public import JainFirst.NativeInterface.V2.AffineNormalizedInteriorChart
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedInteriorChart
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineNormalizedPathEmbed
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-! A signed open source for the normalized affine map, including every
deepest-corner point and exactly the positive points landing on the
punctured parent. Additional open collar tests may be intersected with it. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "bodies" => (T.bodyDomains hT ∘ Prod.snd)

abbrev affineBodySource (v : Fin (T.edges+1)) :=
  {w : Param × ℂ // w.2 ∈ (T.bodyDomains hT w.1.2 v).surface}

def normalizedPathSmoothSet (v : Fin (T.edges+1)) : Set (T.affineBodySource hT v) :=
  {w | (∀ a, 0 < T.movingAssembledWidth hT bodies Prod.fst a w.val.1) ∧
    T.rawNormalizedPathCoordinate hT bodies Prod.fst v w.val.1 w.val.2 + I ≠ 0}

private theorem normalizedPathSmoothSet_nonneg (v : Fin (T.edges+1)) (w : T.affineBodySource hT v)
    (hw : ∀ e, 0 ≤ w.val.1.1 e) :
    w ∈ T.normalizedPathSmoothSet hT v :=
  ⟨fun a ↦ T.movingAssembledWidth_pos hT bodies Prod.fst a w.val.1 hw,
    add_I_ne_zero_of_im_nonneg
      (T.rawNormalizedPathCoordinate_im_nonneg hT bodies Prod.fst v w.val.1 hw w.property)⟩

theorem isOpen_normalizedPathSmoothSet (v : Fin (T.edges+1)) :
    IsOpen (T.normalizedPathSmoothSet hT v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hd := normalizedSewingBodies_contDiff T hT
  have hq (e : Fin T.edges) : ContDiff ℝ ∞ (fun u : Param ↦ u.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst
  have hWidth := isOpen_movingAssembledWidth_positive T hT bodies Prod.fst hd hq
  have hFw := ((continuous_fst.comp continuous_subtype_val).continuousAt (x := w)).tendsto
  have hPole := eventually_ne_zero
    ((T.contDiffAt_rawNormalizedPathCoordinate hT bodies Prod.fst v hd hq w.property hw.1).add
      contDiffAt_const).continuousAt hw.2
  have hVal := (continuous_subtype_val.continuousAt (x := w)).tendsto
  filter_upwards [hFw.eventually (hWidth.mem_nhds hw.1), hVal.eventually hPole] with w' hW hP
  exact ⟨hW,hP⟩

def normalizedPositiveParentGuard (v : Fin (T.edges+1)) : Set (T.affineBodySource hT v) :=
  {w | SewingPositive w.val.1 →
    T.rawNormalizedPathEmbed hT bodies Prod.fst v w.val.1 w.val.2 ∈
      (T.affineNormalizedBodyParent hT w.val.1).val.surface}

private theorem parent_guard_nodal (v : Fin (T.edges+1)) (w : T.affineBodySource hT v)
    (hw : SewingNodal w.val.1) :
    w ∈ interior (T.normalizedPositiveParentGuard hT v) := by
  let C := T.affineNormalizedBodySewingPatch hT v
  have hOpen : IsOpen {u : T.affineBodySource hT v | u.val ∈ C.region} :=
    T.affineNormalizedBodySewingPatch_region_open hT v
  have hC : w.val ∈ C.region := by
    have h := w.property
    change w.val.2 ∈ {z | (w.val.1,z) ∈ C.region}
    rw [T.affineNormalizedBodySewingPatch_nodal_region hT v w.val.1 hw]
    exact h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hOpen.mem_nhds hC] with u hu hp
  have hMaps := (T.affineNormalizedBodySewingPatch_positive_geometry hT v u.val.1 hp).2.2.2
  have hY := hMaps hu
  have hEq := T.affineNormalizedBodySewingPatch_eq_actual hT v u.val.1 hp hu
  change C.embed u.val.1 u.val.2 ∈ (T.affineNormalizedBodyParent hT u.val.1).val.surface at hY
  rw [hEq] at hY
  have hR : T.rawNormalizedPathEmbed hT bodies Prod.fst v u.val.1 u.val.2 =
      (T.affineNormalizedBodyGauge hT v u.val.1 hp).toFun u.val.2 :=
    T.rawNormalizedPathEmbed_positive hT v u.val.1 hp u.property
  rwa [hR]

private theorem parent_guard_positive (v : Fin (T.edges+1)) (w : T.affineBodySource hT v)
    (hw : SewingPositive w.val.1)
    (hMem : T.rawNormalizedPathEmbed hT bodies Prod.fst v w.val.1 w.val.2 ∈
      (T.affineNormalizedBodyParent hT w.val.1).val.surface) :
    w ∈ interior (T.normalizedPositiveParentGuard hT v) := by
  let e := T.affineNormalizedInteriorChart hT
  let d (u : Param) := (T.affineNormalizedBodyParent hT u).val
  let G (u : Param × ℂ) := T.rawNormalizedPathEmbed hT bodies Prod.fst v u.1 u.2
  have hSource : w.val.1 ∈ e.source := by
    rw [T.affineNormalizedInteriorChart_source hT]
    exact hw
  have hD : ContinuousAt d w.val.1 := by
    have he := e.continuousOn.continuousAt (e.open_source.mem_nhds hSource)
    have hdc := continuous_subtype_val.continuousAt (x := e w.val.1)
    have hEq : d = fun u : Param ↦ (e u).val := by
      funext u
      exact (congrArg Subtype.val (T.affineNormalizedInteriorChart_apply hT u)).symm
    rw [hEq]
    exact hdc.comp he
  have hθ : ContinuousAt (fun u : Param ↦ (d u).angle) w.val.1 :=
    (show Continuous (fun d : Domain T.sewnArity ↦ d.angle) from continuous_induced_dom).continuousAt.comp hD
  have hMark (i : Fin (T.sewnArity+1)) : ContinuousAt (fun u : Param ↦ (d u).puncture i) w.val.1 := by
    change ContinuousAt (fun u : Param ↦ exp ((((d u).angle i : ℝ) : ℂ) * I)) w.val.1
    have hI := (continuous_apply i).continuousAt.comp hθ
    exact continuous_exp.continuousAt.comp ((continuous_ofReal.continuousAt.comp hI).mul continuousAt_const)
  have hS := T.normalizedPathSmoothSet_nonneg hT v w (fun e ↦ (hw e).le)
  have hq (e : Fin T.edges) : ContDiff ℝ ∞ (fun u : Param ↦ u.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst
  have hG : ContinuousAt G w.val :=
    (T.contDiffAt_rawNormalizedPathEmbed hT bodies Prod.fst v (normalizedSewingBodies_contDiff T hT)
      hq w.property hS.1 hS.2).continuousAt
  have hVal := continuous_subtype_val.continuousAt (x := w)
  have hFst := continuous_fst.continuousAt.comp hVal
  have hAway (i : Fin (T.sewnArity+1)) : ∀ᶠ u : T.affineBodySource hT v in 𝓝 w,
      G u.val ≠ (d u.val.1).puncture i := by
    have hNe : G w.val ≠ (d w.val.1).puncture i := fun h ↦ hMem.2 ⟨i,h.symm⟩
    have hG' : ContinuousAt (fun u : T.affineBodySource hT v ↦ G u.val) w :=
      hG.comp' hVal
    have hM' : ContinuousAt (fun u : T.affineBodySource hT v ↦ (d u.val.1).puncture i) w :=
      Tendsto.comp (f := fun u : T.affineBodySource hT v ↦ u.val.1) (hMark i) hFst
    have hDist := (Tendsto.dist hG' hM').eventually (Ioi_mem_nhds (dist_pos.mpr hNe))
    exact hDist.mono fun _ hu ↦ dist_pos.mp hu
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_all.2 hAway] with u hu hp
  refine ⟨?_, ?_⟩
  · have hEq : T.rawNormalizedPathEmbed hT bodies Prod.fst v u.val.1 u.val.2 =
        (T.affineNormalizedBodyGauge hT v u.val.1 hp).toFun u.val.2 :=
      T.rawNormalizedPathEmbed_positive hT v u.val.1 hp u.property
    rw [hEq]
    exact (T.affineNormalizedBodyGauge hT v u.val.1 hp).mapsTo_closed u.property.1
  · rintro ⟨i,hi⟩
    exact hu i hi.symm

/-- The path embedding's signed open region before choosing local neck
cut inequalities. The restriction to the parent is a neighborhood condition
only at parameters where the parent is a smooth sewn domain. -/
def normalizedCenteredBaseRegion (v : Fin (T.edges+1)) : Set (Param × ℂ) :=
  {w | ∃ hw : w.2 ∈ (T.bodyDomains hT w.1.2 v).surface,
    (⟨w,hw⟩ : T.affineBodySource hT v) ∈
      T.normalizedPathSmoothSet hT v ∩ interior (T.normalizedPositiveParentGuard hT v)}

theorem normalizedCenteredBaseRegion_open (v : Fin (T.edges+1)) :
    IsOpen {w : T.affineBodySource hT v | w.val ∈ T.normalizedCenteredBaseRegion hT v} := by
  have hEq : {w : T.affineBodySource hT v | w.val ∈ T.normalizedCenteredBaseRegion hT v} =
      T.normalizedPathSmoothSet hT v ∩ interior (T.normalizedPositiveParentGuard hT v) := by
    ext w
    exact ⟨fun ⟨_,h⟩ ↦ h, fun h ↦ ⟨w.property,h⟩⟩
  rw [hEq]
  exact (T.isOpen_normalizedPathSmoothSet hT v).inter isOpen_interior

theorem normalizedCenteredBaseRegion_nodal (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingNodal p) {z : ℂ} (hz : z ∈ (T.bodyDomains hT p.2 v).surface) :
    (p,z) ∈ T.normalizedCenteredBaseRegion hT v :=
  ⟨hz,T.normalizedPathSmoothSet_nonneg hT v ⟨(p,z),hz⟩ (fun e ↦ (hp e).ge),
    T.parent_guard_nodal hT v ⟨(p,z),hz⟩ hp⟩

theorem normalizedCenteredBaseRegion_positive (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingPositive p) (z : ℂ) :
    (p,z) ∈ T.normalizedCenteredBaseRegion hT v ↔
      z ∈ (T.bodyDomains hT p.2 v).surface ∧
        T.rawNormalizedPathEmbed hT bodies Prod.fst v p z ∈ (T.affineNormalizedBodyParent hT p).val.surface := by
  constructor
  · rintro ⟨hz,_,hG⟩
    exact ⟨hz,(show (⟨(p,z),hz⟩ : T.affineBodySource hT v) ∈
      T.normalizedPositiveParentGuard hT v from interior_subset hG) hp⟩
  · rintro ⟨hz,hy⟩
    exact ⟨hz,T.normalizedPathSmoothSet_nonneg hT v ⟨(p,z),hz⟩ (fun e ↦ (hp e).le),
      T.parent_guard_positive hT v ⟨(p,z),hz⟩ hp hy⟩

theorem contDiffOn_normalizedCenteredBaseRegion_embed (v : Fin (T.edges+1)) :
    ContDiffOn ℝ ∞ (fun w : Param × ℂ ↦ T.rawNormalizedPathEmbed hT bodies Prod.fst v w.1 w.2)
      (T.normalizedCenteredBaseRegion hT v) := by
  intro w hw
  obtain ⟨hw,hS,_⟩ := hw
  have hq (e : Fin T.edges) : ContDiff ℝ ∞ (fun u : Param ↦ u.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst
  exact (T.contDiffAt_rawNormalizedPathEmbed hT bodies Prod.fst v
    (normalizedSewingBodies_contDiff T hT) hq hw hS.1 hS.2).contDiffWithinAt

end JainFirst.NativeInterface.V2.DomainTree
