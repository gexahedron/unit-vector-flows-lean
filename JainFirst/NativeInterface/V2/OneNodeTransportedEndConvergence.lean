module

public import JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
public import JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence

/-! Smooth comparison of the selected inherited ends in arbitrary rescalings. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable (A : Fin 2 → ∀ i : Fin 3, StripLikeEnd normalizedTriangle i)
  (hA : ∀ v i, MapsTo (A v i).toFun (endHalfStrip (decide (i = 0))) (oneNodeOuterCollar i))

include hA in
/-- The original normalized parent domains recover the chosen half-strips
on the tail furnished by the actual sewing coordinates. -/
theorem oneNodeSewing_recoversTransportedEnds {O : Type} (X Y : Fin 3 → O)
    (ds : ℕ → Domain 3) (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (hlim : ∃ φ, TreeConformalLimit (oneNodeParentLabels X Y) ds (oneNodeTree X Y) φ) :
    ∃ seq : ℕ → SewingParameters 1 0, Tendsto seq atTop (𝓝 (oneNodeParameter 0)) ∧
      ∀ᶠ k in atTop, SewingPositive (seq k) ∧ oneNodeParentDomain (seq k) = ds k ∧
        ∃ ends : ∀ i : Fin 4, StripLikeEnd (ds k) i,
          (∀ i q, (ends i).toFun q = (oneNodeSewingGauge (oneNodeEndVertex i) (seq k)).toFun
            ((A (oneNodeEndVertex i) (oneNodeEndMark i)).toFun q)) ∧
          Pairwise fun i j : Fin 4 ↦
            Disjoint ((ends i).toFun '' endHalfStrip (decide (i = 0)))
              ((ends j).toFun '' endHalfStrip (decide (j = 0))) := by
  obtain ⟨seq, hrecover, hzero⟩ := oneNodeSewing_recoversTree X Y ds hds hlim
  refine ⟨seq, hzero, ?_⟩
  filter_upwards [hrecover] with k hk
  obtain ⟨hp, heq⟩ := hk
  refine ⟨hp, heq, ?_⟩
  rw [← heq]
  exact ⟨oneNodeTransportedEndChart A hA (seq k) hp,
    oneNodeTransportedEndChart_apply A hA (seq k) hp,
    oneNodeTransportedEndChart_separated A hA (seq k) hp⟩

/-- At every surviving end, any rescaling with the same cluster limit
recovers all jets of the fixed component chart with zero length shift. -/
theorem oneNodeTransportedEndChart_tendsto {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (v : Fin 2)
    (φ : ℕ → DiscAutomorphism)
    (hφ : Floer.V4.ComponentLimit (oneNodeParentLabels X Y) (![X, Y] v)
      (fun k ↦ oneNodeParentDomain (seq k)) normalizedTriangle φ (oneNodeCluster v))
    (i : Fin 4) (hi : ∀ j, oneNodeCluster v j = oneNodeCluster v i → j = i)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0)))
    (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        ((φ k).invFun ∘ (oneNodeTransportedEndChart A hA (seq k) (hseq k) i).toFun)
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r (A v (oneNodeCluster v i)).toFun
        (endHalfStrip (decide (i = 0)))) atTop K := by
  have hv := (oneNodeCluster_singleton_iff v i).1 hi
  subst v
  rw [oneNodeCluster_endMark]
  let v := oneNodeEndVertex i
  let ψ (k : ℕ) := oneNodeSewingGauge v (seq k)
  let f (k : ℕ) := (ψ k).trans (φ k).symm
  let ds (k : ℕ) := oneNodeParentDomain (seq k)
  let endChart := A v (oneNodeEndMark i)
  have hb : decide (oneNodeEndMark i = 0) = decide (i = 0) := decide_eq_decide.mpr (endMark_output i)
  have hψ := oneNodeSewingGauge_componentLimit X Y hleft hright seq hseq hzero v
  choose j hj using hφ.1
  let x (k : ℕ) (l : Fin 3) := (ψ k).invFun ((ds k).puncture (j l))
  let y (k : ℕ) (l : Fin 3) := (φ k).invFun ((ds k).puncture (j l))
  have hclosed (k : ℕ) (l : Fin 3) : (ds k).puncture (j l) ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary (j l))
  have hmatch (k : ℕ) (l : Fin 3) : (f k).toFun (x k l) = y k l := by
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture (j l)))) = _
    rw [(ψ k).inverse.2 (hclosed k l)]
  have hx (l : Fin 3) : Tendsto (fun k ↦ x k l) atTop (𝓝 (normalizedTriangle.puncture l)) := by
    simpa only [x, ψ, ds, v, hj l] using hψ.2.2.1 (j l)
  have hy (l : Fin 3) : Tendsto (fun k ↦ y k l) atTop (𝓝 (normalizedTriangle.puncture l)) := by
    simpa only [y, ds, hj l] using hφ.2.2.1 (j l)
  have H := Floer.V4.discAutomorphism_tendsto_end_jets_of_three_matches f x y
    normalizedTriangle.puncture (Floer.V4.polygonDomain_puncture_injective normalizedTriangle)
    hx hy (fun k l ↦ (ψ k).mapsTo_closed_inv (hclosed k l)) hmatch endChart K hK (hb.symm ▸ hKS) r
  simpa only [oneNodeTransportedEndChart_apply, hb, endChart, f, ψ, v, DiscAutomorphism.trans,
    DiscAutomorphism.symm, Function.comp_def] using H

end JainFirst.NativeInterface.V2
