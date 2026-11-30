module

public import JainFirst.Floer.AffineCenteredEndZones
public import JainFirst.NativeInterface.V2.AffineFibreExclusiveEnds
import all JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.NativeInterface.V2.AffineFibreExclusiveEnds
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import JainFirst.Floer.V4.RelativeRescaling

/-! The inherited charts with their original longitudinal cutoffs on every positive centred fibre. -/

public noncomputable section

open Filter Function Set

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)
  (hB : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "C" => T.affineCenteredCutFamily hT R p hp hB
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0

private theorem preparedEndChart_of_exclusive (j : Fin ((Fibre).arity 0 + 1))
    (v : Fin (T.edges + 1)) (i : Fin (T.arity v + 1))
    (hmark : ((A).gauge v).toFun ((T.domain v).puncture i) = (DP).puncture j)
    (hout : (i = 0) ↔ (j = 0))
    (hOwn : MapsTo (((A).gauge v).toFun ∘ ((R v).chart i).toFun) (endHalfStrip (decide (i = 0)))
      ((C).exclusiveImage v)) :
    ∃ G : StripLikeEnd DP j, G.toFun = ((A).gauge v).toFun ∘ ((R v).chart i).toFun ∧
      G.toFun '' endHalfStrip (decide (j = 0)) ⊆ (C).exclusiveImage v := by
  let g := (A).gauge v
  let E := (R v).chart i
  have hS : MapsTo (g.toFun ∘ E.toFun) (endHalfStrip (decide (i = 0))) (DP).surface := by
    intro u hu
    have h := (C).image_subset_surface v ((C).exclusiveImage_subset_image v (hOwn hu))
    rwa [affinePositiveVertex_eq_zero T hT p hp ((A).contraction.vertex v)] at h
  let G := E.transportMarked g hmark hout hS
  have hE : G.toFun = g.toFun ∘ E.toFun := funext fun u ↦ StripLikeEnd.transportMarked_apply ..
  refine ⟨G,hE,?_⟩
  rw [hE,← decide_eq_decide.mpr hout]
  exact mapsTo_iff_image_subset.mp hOwn

/-- Every external mark inherits the actual prepared chart with cut beginning at the
original strip parameter zero. The complete transported charts are pairwise disjoint. -/
theorem exists_affineCenteredFullEndCharts :
    ∃ G : ∀ j : Fin ((Fibre).arity 0 + 1), StripLikeEnd DP j,
      (Pairwise fun i j ↦ Disjoint ((G i).toFun '' endHalfStrip (decide (i = 0)))
        ((G j).toFun '' endHalfStrip (decide (j = 0)))) ∧
      ∀ j, let x := (A).originalPuncture 0 j
        ((A).gauge x.1).toFun ((T.domain x.1).puncture x.2) = (DP).puncture j ∧
        ((x.2 = 0) ↔ (j = 0)) ∧
        T.punctureLabels x.1 x.2 = (Fibre).punctureLabels 0 j ∧
        (G j).toFun = ((A).gauge x.1).toFun ∘ ((R x.1).chart x.2).toFun ∧
        (G j).toFun '' endHalfStrip (decide (j = 0)) ⊆ (C).exclusiveImage x.1 := by
  have hSelect (j : Fin ((Fibre).arity 0 + 1)) :
      let x := (A).originalPuncture 0 j
      ∃ G : StripLikeEnd DP j,
        ((A).gauge x.1).toFun ((T.domain x.1).puncture x.2) = (DP).puncture j ∧
        ((x.2 = 0) ↔ (j = 0)) ∧
        T.punctureLabels x.1 x.2 = (Fibre).punctureLabels 0 j ∧
        G.toFun = ((A).gauge x.1).toFun ∘ ((R x.1).chart x.2).toFun ∧
        G.toFun '' endHalfStrip (decide (j = 0)) ⊆ (C).exclusiveImage x.1 := by
    cases j using Fin.cases with
    | zero =>
      dsimp only
      rw [originalPuncture_zero, (A).contraction.origin_zero]
      have hm := (A).outputPoint_eq 0
      rw [(A).contraction.vertex_zero] at hm
      have ho : ((0 : Fin (T.arity 0 + 1)) = 0) ↔ ((0 : Fin ((Fibre).arity 0 + 1)) = 0) := by simp
      have hl := ((A).contraction.output_labels 0).symm
      rw [(A).contraction.origin_zero] at hl
      have hOwn := T.centeredPreparedOutputChart_exclusive hT R p hp hB
      obtain ⟨G,hG,hImg⟩ := T.preparedEndChart_of_exclusive hT R p hp hB 0 0 0 hm ho (by simpa using hOwn)
      exact ⟨G,hm,ho,hl,hG,hImg⟩
    | succ j =>
      simp only [originalPuncture_succ]
      let y : (Fibre).InputFlag := ⟨0,j⟩
      let x := (A).contraction.inputs.symm y
      have hy : (A).contraction.inputs x = y := (A).contraction.inputs.apply_symm_apply y
      have hm := (A).inputPoint_eq x
      rw [hy] at hm
      have ho : (x.val.2.succ = 0) ↔ (j.succ = 0) := by simp
      have hl := ((A).contraction.input_labels x).symm
      rw [hy] at hl
      have hOwn := T.centeredPreparedInputChart_exclusive hT R p hp hB x
      obtain ⟨G,hG,hImg⟩ := T.preparedEndChart_of_exclusive hT R p hp hB j.succ x.val.1 x.val.2.succ hm ho
        (by simpa only [Fin.succ_ne_zero,decide_false] using hOwn)
      exact ⟨G,hm,ho,hl,hG,hImg⟩
  choose G hG using hSelect
  refine ⟨G,?_,hG⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨s,hs,hsY⟩ ⟨t,ht,htY⟩
  have hiY := (hG i).2.2.2.2 ⟨s,hs,hsY⟩
  have hjY := (hG j).2.2.2.2 ⟨t,ht,htY⟩
  have hi := hG i
  have hj := hG j
  generalize hx : (A).originalPuncture 0 i = x at hi hiY
  generalize hz : (A).originalPuncture 0 j = z at hj hjY
  rcases x with ⟨v,i₀⟩
  rcases z with ⟨w,j₀⟩
  by_cases hv : w = v
  · subst w
    have hNe : i₀ ≠ j₀ := by
      intro he
      apply hij
      exact polygonDomain_puncture_injective DP (hi.1.symm.trans (he ▸ hj.1))
    rw [hi.2.2.2.1,Function.comp_apply] at hsY
    rw [hj.2.2.2.1,Function.comp_apply] at htY
    have hs' : s ∈ endHalfStrip (decide (i₀ = 0)) := (decide_eq_decide.mpr hi.2.1).symm ▸ hs
    have ht' : t ∈ endHalfStrip (decide (j₀ = 0)) := (decide_eq_decide.mpr hj.2.1).symm ▸ ht
    have he := ((A).gauge v).inverse.1.injOn (((R v).chart i₀).mapsTo_surface hs').1
      (((R v).chart j₀).mapsTo_surface ht').1 (hsY.trans htY.symm)
    exact Set.disjoint_left.mp ((R v).chart_separated hNe) ⟨s,hs',rfl⟩ ⟨t,ht',he.symm⟩
  · have hf : (A).contraction.vertex w = (A).contraction.vertex v :=
      (affinePositiveVertex_eq_zero T hT p hp _).trans (affinePositiveVertex_eq_zero T hT p hp _).symm
    exact (C).exclusiveImage_avoids hv hf hiY ((C).exclusiveImage_subset_image w hjY)

end JainFirst.NativeInterface.V2.DomainTree

