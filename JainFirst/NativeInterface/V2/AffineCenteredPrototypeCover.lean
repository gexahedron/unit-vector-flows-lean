module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerReduction
public import JainFirst.NativeInterface.V2.AffineCenteredCountableCodes
public import JainFirst.NativeInterface.V2.AffineCenteredCornerTopology
public import JainFirst.NativeInterface.V2.AffineBodyRecenter
import all JainFirst.NativeInterface.V2.AffineCenteredCornerReduction
import all JainFirst.NativeInterface.V2.AffineCenteredCountableCodes
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Compactness.SigmaCompact

/-! The countable prototype charts cover every point in the genuine
fixed-label harmonic corner quotient, including its partial faces. -/

open Filter Function Set TopologicalSpace Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {O : Type} {n : ℕ} {X : Fin (n+1) → O}

private def recastSewingParameters {q b q' b' : ℕ} (hq : q = q') (hb : b = b') :
    SewingParameters q b ≃ₜ SewingParameters q' b' := by
  cases hq
  cases hb
  exact Homeomorph.refl _

private theorem recastSewingParameters_heq {q b q' b' : ℕ} (hq : q = q') (hb : b = b')
    (p : SewingParameters q b) : HEq (recastSewingParameters hq hb p) p := by
  cases hq
  cases hb
  rfl

private theorem recastSewingParameters_positive {q b q' b' : ℕ} (hq : q = q') (hb : b = b')
    (p : SewingParameters q b) (hp : SewingPositive p) : SewingPositive (recastSewingParameters hq hb p) := by
  cases hq
  cases hb
  exact hp

/- The two actual harmonic charts have literally the same positive
parents after recentering their joint body coordinates. -/
private theorem AffineCenteredChart.zeroSeam_eq_recenter (A B : AffineCenteredChart X)
    (u : Fin B.tree.bodyCount → ℝ) (hT : A.tree = B.tree.bodyTree B.valid u)
    (hAv : A.vertex = 0) (hBv : B.vertex = 0) :
    A.intoCornerSpace (A.zeroSeam (A.tree.bodyCenter A.valid)) = B.intoCornerSpace (B.zeroSeam u) := by
  have hq : A.tree.edges = B.tree.edges := by
    rw [hT]
    unfold bodyTree
    rfl
  have hb : A.tree.bodyCount = B.tree.bodyCount := by rw [hT]; unfold bodyCount bodyTree; rfl
  let f := recastSewingParameters hq hb
  let p := A.zeroSeam (A.tree.bodyCenter A.valid)
  let r := B.zeroSeam u
  have hP : f p.val = r.val := eq_of_heq ((recastSewingParameters_heq hq hb p.val).trans
    (B.tree.centeredParameter_heq_of_recenter B.valid u A.tree A.valid hT))
  obtain ⟨ps,hps,ht⟩ := mem_closure_iff_seq_limit.1 (sewingNonnegative_mem_closure_positive p.val p.property)
  have hlim : Tendsto (f ∘ ps) atTop (𝓝 r.val) := by
    have H := (f.continuous.tendsto p.val).comp ht
    rwa [hP] at H
  apply (affineCenteredCornerProj_eq_iff X ⟨A,p⟩ ⟨B,r⟩).mpr
  refine ⟨ps,f ∘ ps,?_,ht,hlim⟩
  intro k
  have hp := recastSewingParameters_positive hq hb (ps k) (hps k)
  refine ⟨hps k,hp,?_⟩
  change HEq ((A.tree.affineNormalizedCenteredSewingPatch A.valid A.vertex).parentDomain (ps k))
    ((B.tree.affineNormalizedCenteredSewingPatch B.valid B.vertex).parentDomain (f (ps k)))
  rw [hAv,hBv]
  exact B.tree.centeredParent_heq_of_recenter B.valid u A.tree A.valid hT (f (ps k)) hp (ps k)
    (recastSewingParameters_heq hq hb (ps k)).symm

private theorem DomainTree.normalized_is_moved_prototype (T : DomainTree O) (hT : T.Valid)
    (hn : ∀ v, T.domain v ∈ NormalizedDomain (T.arity v)) :
    ∃ t : Fin T.centeredPrototypeTree.bodyCount → ℝ,
      T = T.centeredPrototypeTree.bodyTree (T.centeredPrototypeTree_valid hT) t := by
  let U := T.centeredPrototypeTree
  let hU := T.centeredPrototypeTree_valid hT
  let d : ∀ v, Domain (U.arity v) := T.domain
  let t := U.bodyCoordinates hU d
  refine ⟨t,?_⟩
  have hProto (v : Fin (U.edges+1)) : U.domain v ∈ NormalizedDomain (U.arity v) :=
    centeredPrototypeDomain_normalized _ (hU.1 v)
  unfold bodyTree
  change T = U.withComponentDomains (U.bodyDomains hU (U.bodyCoordinates hU d))
  rw [U.bodyDomains_recovers_normalized hU d hProto hn]
  cases T
  rfl

private theorem recast_bodyTree_exists {T U V : DomainTree O} (h : U = V) (hU : U.Valid) (hV : V.Valid)
    (e : ∃ t : Fin V.bodyCount → ℝ, T = V.bodyTree hV t) :
    ∃ t : Fin U.bodyCount → ℝ, T = U.bodyTree hU t := by
  subst V
  exact e

/-- The coordinate images indexed by the countable admissible codes cover
the actual corner quotient at the specified ordered labels. -/
theorem affineCenteredCornerSpace_prototypes_cover (X : Fin (n+1) → O)
    (x : AffineCenteredCornerSpace X) :
    ∃ c : {c : AffineCenteredChartCode X // c.Admissible}, x ∈ range (AffineCenteredChartCode.chart c).intoCornerSpace := by
  have hQ : IsQuotientMap (affineCenteredCornerProj X) := isQuotientMap_quotient_mk'
  obtain ⟨⟨A,p⟩,rfl⟩ := hQ.surjective x
  obtain ⟨B,hBv,hNorm,hRange,hEq⟩ := A.exists_centerChart_normalized p
  let c := AffineCenteredChartCode.ofChart B hRange
  let C := AffineCenteredChartCode.chart c
  obtain ⟨u,hU⟩ := recast_bodyTree_exists (AffineCenteredChartCode.ofChart_chart_tree B hRange)
    C.valid (B.tree.centeredPrototypeTree_valid B.valid)
    (B.tree.normalized_is_moved_prototype B.valid hNorm)
  have hRel := B.zeroSeam_eq_recenter C u hU hBv rfl
  exact ⟨c,C.zeroSeam u,(hEq.trans hRel).symm⟩

theorem affineCenteredCornerSpace_secondCountable (X : Fin (n+1) → O) :
    SecondCountableTopology (AffineCenteredCornerSpace X) :=
  affineCenteredCornerSpace_secondCountable_of_cover X AffineCenteredChartCode.chart
    (affineCenteredCornerSpace_prototypes_cover X)

theorem affineCenteredCornerSpace_sigmaCompact (X : Fin (n+1) → O) :
    SigmaCompactSpace (AffineCenteredCornerSpace X) := by
  let := affineCenteredCornerSpace_locallyCompact X
  let := affineCenteredCornerSpace_secondCountable X
  infer_instance

theorem affineCenteredCornerSpace_paracompact (X : Fin (n+1) → O) :
    ParacompactSpace (AffineCenteredCornerSpace X) := by
  let := affineCenteredCornerSpace_locallyCompact X
  let := affineCenteredCornerSpace_sigmaCompact X
  let := affineCenteredCornerSpace_t2 X
  infer_instance

end JainFirst.NativeInterface.V2
