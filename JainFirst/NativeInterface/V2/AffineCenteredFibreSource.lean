module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
public import JainFirst.NativeInterface.V2.AffineBodyCornerConformalLimit
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCuts
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
import all JainFirst.NativeInterface.V2.AffineFibreRelativeLimits
import all JainFirst.NativeInterface.V2.AffineBodyCornerNodes
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The actual centered region lands in the actual punctured component of
every nonnegative contraction. Pulled parent marks detect any forbidden
limit mark using the same positive guard as the signed patch. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "bodies" => (T.bodyDomains hT ∘ Prod.snd)
local notation "U" => (T.withComponentDomains ∘ bodies)
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (bodies p))

private theorem puncture_cast {n m : ℕ} (h : n = m) (d : Domain n) (i : Fin (m+1)) :
    (h ▸ d : Domain m).puncture i = d.puncture (Fin.cast (congrArg (·+1) h.symm) i) := by
  subst m
  rfl

/-- Each actual fibre puncture pulls back to a limit of positive parent marks
in every original component gauge of that same fibre. -/
theorem affineBody_fibrePuncture_preimage_limit (p : Param) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → Param) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin (T.edges+1)) :
    let A := (U p).affineContract (hU p) p hp
    let w := A.contraction.vertex v
    ∀ j : Fin (A.contraction.tree.arity w+1), ∃ i : Fin (T.sewnArity+1),
      Tendsto (fun k ↦ (T.affineBodyPositiveGauge hT (seq k) (hseq k) v).invFun
        ((T.affineBodyPositiveDomain hT (seq k) (hseq k)).puncture i)) atTop
        (𝓝 ((A.gauge v).invFun ((A.contraction.tree.domain w).puncture j))) := by
  dsimp only
  let A := (U p).affineContract (hU p) p hp
  let W := A.contraction.tree
  let w := A.contraction.vertex v
  let a := A.contraction.origin w
  let ds (k : ℕ) := T.affineBodyPositiveDomain hT (seq k) (hseq k)
  let G (k : ℕ) := T.affineBodyPositiveGauge hT (seq k) (hseq k)
  let φ (k : ℕ) := T.affineBodyCornerGauge hT p (seq k) hp (hseq k) w
  intro j
  let y := (W.domain w).puncture j
  have hy : y ∈ closedDisc := sphere_subset_closedBall ((W.domain w).puncture_mem_discBoundary j)
  have hTree := T.affineBodyCorner_conformalLimit hT p hp seq hseq hlim
  obtain ⟨r,s,hn,hm,π,hπ⟩ := hTree.2.2.1 w
  let η := Fin.cast (congrArg (·+1) hm) j
  obtain ⟨ξ,hξ⟩ := hπ.1 η
  let i := Fin.cast (congrArg (·+1) hn.symm) ξ
  let m (k : ℕ) := (ds k).puncture i
  have hmClosed (k : ℕ) : m k ∈ closedDisc := sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)
  have hmLimit : Tendsto (fun k ↦ (φ k).invFun (m k)) atTop (𝓝 y) := by
    have H := hπ.2.2.1 ξ
    rw [hξ] at H
    simpa only [m,ds,i,y,η,φ,W,A,Function.comp_apply,puncture_cast,Fin.cast_cast,Fin.cast_eq_self] using H
  refine ⟨i,?_⟩
  let L (k : ℕ) := relativeGauge (T := T) (G k) v a
  let L₀ := relativeGauge (T := T) A.gauge v a
  let B (k : ℕ) := (A.gauge a).symm.trans (L k)
  have hL : TendstoUniformlyOn (fun k ↦ (L k).toFun) L₀.toFun atTop closedDisc :=
    T.affineBody_relativeGauge_fibre_uniform hT seq p hseq hp hlim v a
      (A.contraction.vertex_origin w).symm
  have hC : TendstoUniformlyOn (fun _ : ℕ ↦ (A.gauge a).symm.toFun)
      (A.gauge a).symm.toFun atTop closedDisc := uniform_const_map _
  have hB : TendstoUniformlyOn (fun k ↦ (B k).toFun) (A.gauge v).invFun atTop closedDisc :=
    (DiscAutomorphism.trans_toFun_uniform hC hL).congr_right (fun z hz ↦ by
      change (A.gauge v).invFun ((A.gauge a).toFun ((A.gauge a).invFun z)) = _
      rw [(A.gauge a).inverse.2 hz])
  have hmWithin : Tendsto (fun k ↦ (φ k).invFun (m k)) atTop (𝓝[closedDisc] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmLimit,Eventually.of_forall fun k ↦ (φ k).mapsTo_closed_inv (hmClosed k)⟩
  have hSmooth := (A.gauge v).symm.contDiffOn_closedDisc.continuousOn y hy
  refine (hB.tendsto_comp hSmooth hmWithin).congr (fun k ↦ ?_)
  change (G k v).invFun ((G k a).toFun ((A.gauge a).invFun
    ((A.gauge a).toFun ((G k a).invFun (m k))))) = (G k v).invFun (m k)
  rw [(A.gauge a).inverse.1 ((G k a).mapsTo_closed_inv (hmClosed k)), (G k a).inverse.2 (hmClosed k)]

/-- The signed smooth-path guard excludes every puncture of the actual
contracted component, including at partial corners. -/
theorem normalizedCenteredBaseRegion_mapsTo_fibreSurface (v : Fin (T.edges+1))
    (p : Param) (hp : ∀ e, 0 ≤ p.1 e) (z : ℂ)
    (hz : (p,z) ∈ T.normalizedCenteredBaseRegion hT v) :
    let A := (U p).affineContract (hU p) p hp
    (A.gauge v).toFun z ∈ (A.contraction.tree.domain (A.contraction.vertex v)).surface := by
  classical
  let A := (U p).affineContract (hU p) p hp
  obtain ⟨hSrc,_,hGuard⟩ := hz
  refine ⟨(A.gauge v).mapsTo_closed hSrc.1,?_⟩
  rintro ⟨j,hj⟩
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let seq (k : ℕ) : Param := (fun e ↦ p.1 e + t k, p.2)
  have hseq (k : ℕ) (e : Fin T.edges) : 0 < (seq k).1 e :=
    add_pos_of_nonneg_of_pos (hp e) (by dsimp [t]; positivity)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hFirst : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 p.1) := by
    refine tendsto_pi_nhds.2 (fun e ↦ ?_)
    simpa only [seq,add_zero] using (tendsto_const_nhds (x := p.1 e)).add ht
  have hlim : Tendsto seq atTop (𝓝 p) := hFirst.prodMk_nhds tendsto_const_nhds
  obtain ⟨i,hi⟩ := T.affineBody_fibrePuncture_preimage_limit hT p hp seq hseq hlim v j
  rw [hj, (A.gauge v).inverse.1 hSrc.1] at hi
  let ds (k : ℕ) := T.affineBodyPositiveDomain hT (seq k) (hseq k)
  let G (k : ℕ) := T.affineBodyPositiveGauge hT (seq k) (hseq k) v
  let marks (k : ℕ) := (ds k).puncture i
  let zs (k : ℕ) := (G k).invFun (marks k)
  have hMark (k : ℕ) : marks k ∈ closedDisc := sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)
  have hClose (k : ℕ) : zs k ∈ closedDisc := (G k).mapsTo_closed_inv (hMark k)
  have hAway (j : Fin (T.arity v+1)) : ∀ᶠ k in atTop,
      zs k ≠ (T.bodyDomains hT p.2 v).puncture j := by
    have hNe : z ≠ (T.bodyDomains hT p.2 v).puncture j := fun he ↦ hSrc.2 ⟨j,he.symm⟩
    exact hi.eventually (isClosed_singleton.isOpen_compl.mem_nhds hNe)
  have hS : ∀ᶠ k in atTop, zs k ∈ (T.bodyDomains hT (seq k).2 v).surface := by
    filter_upwards [eventually_all.2 hAway] with k hk
    exact ⟨hClose k,fun ⟨j,hj'⟩ ↦ hk j hj'.symm⟩
  let center : T.affineBodySource hT v := ⟨(p,z),hSrc⟩
  let ws (k : ℕ) : T.affineBodySource hT v :=
    if hk : zs k ∈ (T.bodyDomains hT (seq k).2 v).surface then ⟨(seq k,zs k),hk⟩ else center
  have hW : Tendsto ws atTop (𝓝 center) := by
    apply tendsto_subtype_rng.2
    refine (hlim.prodMk_nhds hi).congr' ?_
    filter_upwards [hS] with k hk
    change (seq k,zs k) = (ws k).val
    rw [show ws k = ⟨(seq k,zs k),hk⟩ from dite_eq_left hk]
  have hGuardN : T.normalizedPositiveParentGuard hT v ∈ 𝓝 center :=
    mem_interior_iff_mem_nhds.1 hGuard
  obtain ⟨k,hk,hGood⟩ := (hS.and (hW.eventually hGuardN)).exists
  have hE : ws k = ⟨(seq k,zs k),hk⟩ := dite_eq_left hk
  rw [hE] at hGood
  have hOn := hGood (hseq k)
  change T.rawNormalizedPathEmbed hT bodies Prod.fst v (seq k) (zs k) ∈
    (T.affineNormalizedBodyParent hT (seq k)).val.surface at hOn
  have hPath : T.rawNormalizedPathEmbed hT bodies Prod.fst v (seq k) (zs k) =
      (T.affineNormalizedBodyGauge hT v (seq k) (hseq k)).toFun (zs k) :=
    T.rawNormalizedPathEmbed_positive hT v (seq k) (hseq k) hk
  rw [hPath, T.affineNormalizedBodyParent_positive hT (seq k) (hseq k)] at hOn
  let N := stableNormalizer (T.sewnArity_stable hT) (ds k)
  change N.toFun ((G k).toFun ((G k).invFun (marks k))) ∈
    (stableNormalizedDomain (T.sewnArity_stable hT) (ds k)).val.surface at hOn
  rw [(G k).inverse.2 (hMark k)] at hOn
  exact hOn.2 ⟨i,(stableNormalizer_puncture (T.sewnArity_stable hT) (ds k) i).symm⟩

/-- Actual centered patches map their nonnegative source to the actual
mixed punctured fibre, using the same radii and physical parameters. -/
theorem affineNormalizedCenteredSewingPatchWith_mapsTo_fibreSurface
    (R : T.AffineBodyRadii hT) (v : Fin (T.edges+1)) (p : Param)
    (hp : ∀ e, 0 ≤ p.1 e) (z : ℂ)
    (hz : (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region) :
    let q := T.affineBodyCompressedParametersWith hT R p
    let hq (e : Fin T.edges) := (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e).2 (hp e)
    let A := (U q).affineContract (hU q) q hq
    (A.gauge v).toFun z ∈ (A.contraction.tree.domain (A.contraction.vertex v)).surface := by
  let q := T.affineBodyCompressedParametersWith hT R p
  have hq (e : Fin T.edges) : 0 ≤ q.1 e :=
    (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e).2 (hp e)
  have hz' : (q,z) ∈ T.normalizedCenteredPhysicalRegion hT R v := hz
  exact T.normalizedCenteredBaseRegion_mapsTo_fibreSurface hT v q hq z hz'.1

end JainFirst.NativeInterface.V2.DomainTree
