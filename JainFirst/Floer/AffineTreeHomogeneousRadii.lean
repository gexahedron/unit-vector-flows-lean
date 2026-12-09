module

public import JainFirst.Floer.AffineHomogeneousRadiusMonotonicity
public import JainFirst.Floer.AffinePositivePathInverse
public import JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.NativeInterface.V2.AffineTreePatches
import JainFirst.Floer.V4.RelativeRescaling

/-! Actual embedded finite marks give the plateau radius inequalities in every positive affine fibre. -/

public noncomputable section

open Function Metric Set

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0

/-- Each original finite mark maps to a finite mark of the actual positive parent.
The one-child replacement at a used input accounts for its surviving marked value. -/
theorem affineContract_embeds_finiteMarks (v : Fin (T.edges + 1)) :
    ∃ f : Fin (T.arity v) ↪ Fin ((Fibre).arity 0),
      (∀ i, ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture (f i).succ) ∧
      ∀ i, finiteCoordinate DP (f i) =
        (T.affinePathCoefficients hT p.1 v).1 * finiteCoordinate (T.domain v) i + (T.affinePathCoefficients hT p.1 v).2 := by
  let g := (A).gauge v
  let d := T.domain v
  have hv : (A).contraction.vertex v = 0 := affinePositiveVertex_eq_zero T hT p hp ((A).contraction.vertex v)
  have hmarkOut := (A).outputPoint_eq v
  rw [hv] at hmarkOut
  have hFind (i : Fin (T.arity v)) : ∃ j : Fin ((Fibre).arity 0), g.toFun (d.puncture i.succ) = (DP).puncture j.succ := by
    let z := d.puncture i.succ
    have hz : z ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i.succ)
    have hMem : g.toFun z ∈ range (DP).puncture := by
      by_contra h
      have hs : g.toFun z ∈ ((Fibre).domain ((A).contraction.vertex v)).surface := by
        rw [hv]
        exact ⟨g.mapsTo_closed hz,h⟩
      have hf := T.affineContract_inverse_maps_surface hT p hn v hs
      change g.invFun (g.toFun z) ∈ d.surface at hf
      rw [g.inverse.1 hz] at hf
      exact hf.2 ⟨i.succ,rfl⟩
    obtain ⟨k,hk⟩ := hMem
    rcases Fin.eq_zero_or_eq_succ k with hzero | ⟨j,hj⟩
    · subst k
      have hinv := g.inverse.1.injOn hz (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))
        (hk.symm.trans hmarkOut.symm)
      exact (i.succ_ne_zero (polygonDomain_puncture_injective d hinv)).elim
    · exact ⟨j,hj ▸ hk.symm⟩
  choose f hf using hFind
  have hinj : Injective f := by
    intro i j hij
    have H := (hf i).trans (hij.symm ▸ (hf j).symm)
    have he := g.inverse.1.injOn (sphere_subset_closedBall (d.puncture_mem_discBoundary i.succ))
      (sphere_subset_closedBall (d.puncture_mem_discBoundary j.succ)) H
    exact Fin.succ_injective _ (polygonDomain_puncture_injective d he)
  refine ⟨⟨f,hinj⟩,hf,?_⟩
  intro i
  have hinv : (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d i)) = d.puncture i.succ := by
    rw [← outputFrame_input d i]
    exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i.succ))
  have h := T.affinePath_framedGauge_real hT p hp v (finiteCoordinate d i)
  dsimp only at h
  rw [hinv,hf i,outputFrame_input] at h
  exact realBoundaryPoint_injective h

/-- At a marked input, the actual transformed original cap contains the new homogeneous
cap. The new output cutoff dominates the original cutoff after its actual scale change. -/
theorem affineContract_homogeneousRadius_bounds (v : Fin (T.edges + 1)) :
    ∃ f : Fin (T.arity v) ↪ Fin ((Fibre).arity 0),
      (∀ i, ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture (f i).succ) ∧
      (∀ i, finiteCoordinate DP (f i) =
        (T.affinePathCoefficients hT p.1 v).1 * finiteCoordinate (T.domain v) i + (T.affinePathCoefficients hT p.1 v).2) ∧
      (∀ i, (homogeneousAffineEndRadii DP ((A).contraction.valid.1 0)).input (f i) ≤
        (T.affinePathCoefficients hT p.1 v).1 * (homogeneousAffineEndRadii (T.domain v) (hT.1 v)).input i) ∧
      (T.affinePathCoefficients hT p.1 v).1 * (homogeneousAffineEndRadii (T.domain v) (hT.1 v)).output ≤
        (homogeneousAffineEndRadii DP ((A).contraction.valid.1 0)).output := by
  obtain ⟨f,hmark,hcoords⟩ := T.affineContract_embeds_finiteMarks hT p hp v
  refine ⟨f,hmark,hcoords,?_,?_⟩
  · intro i
    exact homogeneousAffineEndRadii_input_le_of_affine _ _ _ _ f (T.affinePathScale_pos hT p hp v) hcoords i
  · exact homogeneousAffineEndRadii_output_ge_of_affine _ _ _ _ f hcoords

end JainFirst.NativeInterface.V2.DomainTree

