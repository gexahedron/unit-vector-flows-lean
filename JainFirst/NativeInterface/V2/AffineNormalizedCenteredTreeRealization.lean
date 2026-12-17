module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
public import JainFirst.NativeInterface.V2.AffineNormalizedTreeRealization
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineBackwardCoverage
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-! The exact old affine corner data transport along the moving signed
compression. The selected centered atlas uses those same parents and gauges. -/

open Filter Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

private theorem affineBodyCompressedParametersWith_eq_of_nodal {O : Type} (T : DomainTree O) (hT : T.Valid)
    (R : T.AffineBodyRadii hT) (p : SewingParameters T.edges T.bodyCount) (hp : SewingNodal p) :
    T.affineBodyCompressedParametersWith hT R p = p := by
  apply Prod.ext
  · funext e
    exact ((T.affineBodyCompressedParametersWith_zero_iff hT R p e).mpr (hp e)).trans (hp e).symm
  · exact T.affineBodyCompressedParametersWith_body hT R p

/-- Full-tree realization for the prepared centered atlas. The compact
limits and corner trees are the actual affine ones at the compressed
physical coordinates, with the same zero edges. -/
theorem affineNormalizedCenteredAtlasWith_treeRealization {O : Type} (A : AffineCenteredRadiiProfile O) :
    TreePlumbingRealization (affineNormalizedCenteredAtlasWith A) := by
  classical
  intro T hT
  let R := A.radii T hT
  let hR := A.regular T hT
  let C := T.affineNormalizedCenteredSewingPatchWith hT R
  let q := T.affineBodyCompressedParametersWith hT R
  let f := T.affineBodyCompressionChartWith hT R hR.input hR.output
  let p₀ : SewingParameters T.edges T.bodyCount := (fun _ ↦ 0, T.bodyCenter hT)
  have h₀ : SewingNodal p₀ := fun _ ↦ rfl
  have hq₀ : q p₀ = p₀ := affineBodyCompressedParametersWith_eq_of_nodal T hT R p₀ h₀
  have hqC := (T.affineBodyCompressedParametersWith_contDiff hT R hR.input hR.output).continuous
  let φ (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) : DiscAutomorphism :=
    if hp : SewingPositive p then T.affineNormalizedBodyGauge hT v (q p)
      (T.affineBodyCompressedParametersWith_positive hT R p hp) else DiscAutomorphism.refl
  refine ⟨T.bodyCount,T.sewnArity,C,p₀,φ,h₀,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro v
    refine ⟨⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩,?_,rfl⟩
    exact congrFun (T.bodyDomains_center hT) v
  · intro v w p
    exact ⟨rfl,rfl⟩
  · intro v p hp
    simp only [φ,dite_eq_left hp]
    exact T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp
  · intro seq hseq hlim
    have hPhys (k : ℕ) : SewingPositive (q (seq k)) :=
      T.affineBodyCompressedParametersWith_positive hT R (seq k) (hseq k)
    have hP : Tendsto (fun k ↦ q (seq k)) atTop (𝓝 p₀) := by
      have H : Tendsto (fun k ↦ q (seq k)) atTop (𝓝 (q p₀)) := (hqC.tendsto p₀).comp hlim
      rw [hq₀] at H
      exact H
    have hφ : (fun v k ↦ φ v (seq k)) =
        (fun v k ↦ T.affineNormalizedBodyGauge hT v (q (seq k)) (hPhys k)) := by
      funext v k
      simp only [φ,dite_eq_left (hseq k)]
    rw [hφ]
    exact T.affineNormalizedBody_center_nodal_conformalLimit hT p₀ h₀ rfl
      (fun k ↦ q (seq k)) hPhys hP
  · intro ds hds h
    obtain ⟨seq,hseq,hlim⟩ := T.affineNormalizedBodySewingPatch_recovers hT ds hds h
    have hS : p₀ ∈ f.source := by
      have hUniv : f.source = univ := by
        change (T.affineBodyCompressionChartWith hT R hR.input hR.output).source = univ
        unfold affineBodyCompressionChartWith movingAffineCompressionPartialHomeomorph
        rfl
      rw [hUniv]
      exact mem_univ _
    have hTarget : p₀ ∈ f.target := by
      have hEq : f p₀ = p₀ := (T.affineBodyCompressionChartWith_apply hT R hR.input hR.output p₀).trans hq₀
      rw [← hEq]
      exact f.map_source hS
    let seq' (k : ℕ) := f.symm (seq k)
    have hF := f.symm.continuousOn.continuousAt (f.open_target.mem_nhds hTarget)
    have hInv : f.symm p₀ = p₀ := by
      have hEq : f p₀ = p₀ := (T.affineBodyCompressionChartWith_apply hT R hR.input hR.output p₀).trans hq₀
      exact (congrArg (fun y ↦ f.symm y) hEq.symm).trans (f.left_inv hS)
    have hlim' : Tendsto seq' atTop (𝓝 p₀) := by
      have H := hF.tendsto.comp hlim
      rwa [hInv] at H
    refine ⟨seq',?_,hlim'⟩
    filter_upwards [hseq,hlim.eventually (f.open_target.mem_nhds hTarget)] with k hk ht
    have hPhys : q (seq' k) = seq k :=
      (T.affineBodyCompressionChartWith_apply hT R hR.input hR.output (seq' k)).symm.trans (f.right_inv ht)
    have hPositive : SewingPositive (seq' k) := by
      intro e
      apply (T.affineBodyCompressedParametersWith_pos_iff hT R (seq' k) e).mp
      change 0 < (q (seq' k)).1 e
      rw [hPhys]
      exact hk.1 e
    refine ⟨hPositive,?_⟩
    rw [T.affineNormalizedCenteredSewingPatchWith_parent hT R 0]
    change (T.affineNormalizedBodyParent hT (q (seq' k))).val = ds k
    rw [hPhys]
    exact hk.2
  · intro p hp
    have hP : ∀ e, 0 ≤ (q p).1 e :=
      fun e ↦ (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e).mpr (hp e)
    have hZero : {e | (q p).1 e = 0} = {e | p.1 e = 0} := by
      ext e
      exact T.affineBodyCompressedParametersWith_zero_iff hT R p e
    obtain ⟨T',hT',hEdges,hLimit⟩ := (T.affineNormalizedBodyTrackedCornerLimit hT (q p) hP).toCounted
    refine ⟨T',hT',?_,?_⟩
    · exact hEdges.trans (congrArg (fun S : Set (Fin T.edges) ↦ Nat.card S) hZero)
    · intro seq hseq hlim
      have H := hLimit (fun k ↦ q (seq k))
        (fun k ↦ T.affineBodyCompressedParametersWith_positive hT R (seq k) (hseq k))
        ((hqC.tendsto p).comp hlim)
      exact H

end JainFirst.NativeInterface.V2
