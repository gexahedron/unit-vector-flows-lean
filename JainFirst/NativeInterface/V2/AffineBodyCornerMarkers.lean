module

public import JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineCornerMarkerLimits
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.NestedChainPlumbing
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
# Moving-body parent marks at the mixed corner

Each moving mark and the mark at the same index with frozen bodies converge
to the same point in the exact corner component gauge. Both descendant
and other-branch limits use the convergent actual path coordinates.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineBodyCornerPulledCoordinate_pathEq (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (x : T.ExternalInput) {l : Fin (T.edges + 1)}
    (P : DownPath (T.withComponentDomains (T.bodyDomains hT p.2)) l
      (((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
        (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.origin v))
    (Q : DownPath (T.withComponentDomains (T.bodyDomains hT p.2)) l x.val.1) :
    let d := T.bodyDomains hT q.2
    let hU := withComponentDomains_valid hT d
    let u := T.affineBodyCornerPulledCoordinate hT p q hp hq v (T.affineBodyExternalIndex hT q hq x)
    (P.withDomains d).coordinate hU q.1 u = (Q.withDomains d).coordinate hU q.1 (finiteCoordinate (d x.val.1) x.val.2) := by
  dsimp only
  let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let A := U₀.affineContract hU₀ p hp
  let d := T.bodyDomains hT q.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let a := A.contraction.origin v
  let w := x.val.1
  let E := U.affinePathCoefficients hU q.1 a
  let j := T.affineBodyExternalIndex hT q hq x
  let u := T.affineBodyCornerPulledCoordinate hT p q hp hq v j
  let z := finiteCoordinate (d w) x.val.2
  have hS : E.1 ≠ 0 := (affinePathScale_pos U hU q.1 hq a).ne'
  have hAbs : U.absoluteCoordinate hU q.1 a u = U.absoluteCoordinate hU q.1 w z := by
    change E.1 * ((finiteCoordinate (T.affineBodyPositiveDomain hT q hq) j - E.2) / E.1) + E.2 =
      affineBodyExternalCoordinate T hT q x
    rw [affineBodyExternalCoordinate_eq T hT q hq x]
    field_simp [hS]
    ring
  have H := ((P.withDomains d).absolute_coordinate hU q.1 u).symm.trans
    (hAbs.trans ((Q.withDomains d).absolute_coordinate hU q.1 z))
  let F := U.affinePathCoefficients hU q.1 l
  change F.1 * ((P.withDomains d).coordinate hU q.1 u) + F.2 =
    F.1 * ((Q.withDomains d).coordinate hU q.1 z) + F.2 at H
  exact mul_left_cancel₀ (affinePathScale_pos U hU q.1 hq l).ne' (add_right_cancel H)

private def affineBodyPulledExternal (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (x : T.ExternalInput) : ℂ :=
  (T.affineBodyCornerGauge hT p q hp hq v).invFun
    ((T.affineBodyPositiveDomain hT q hq).puncture (T.affineBodyExternalIndex hT q hq x).succ)

private theorem bodyMarker_limit_descendantFlag (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (w : Fin (T.edges + 1)) (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput)
    (Q : DownPath (T.withComponentDomains (T.bodyDomains hT p.2))
      (((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
        (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.origin v) w) :
    let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let A := U₀.affineContract hU₀ p hp
    let U := A.contraction.tree
    let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    Tendsto (fun k ↦ affineBodyPulledExternal T hT p (seq k) hp (hseq k) v x) atTop
      (𝓝 (U.inputPoint (A.contraction.inputs (Q.limitFlag hU₀ p.1 j hj)))) := by
  dsimp only
  let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let A := U₀.affineContract hU₀ p hp
  let U := A.contraction.tree
  let R := outputFrame (U.domain v)
  let a := A.contraction.origin v
  let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
  let d (k : ℕ) := T.bodyDomains hT (seq k).2
  let c (k : ℕ) := finiteCoordinate (d k w) j
  let c₀ := finiteCoordinate (U₀.domain w) j
  let y := A.contraction.inputs (Q.limitFlag hU₀ p.1 j hj)
  have hPoint : R.invFun (realBoundaryPoint (Q.coordinate hU₀ p.1 c₀)) = U.inputPoint y := by
    have H := Q.limitFlag_puncture hU₀ p hp j hj
    exact (affineCornerOrigin_real U₀ hU₀ p hp v (Q.coordinate hU₀ p.1 c₀)).symm.trans H
  have hC := Q.withDomains_coordinate_tendsto hU₀ d (fun k ↦ (seq k).1) p.1
    (affineBody_finiteCoordinate_tendsto T hT seq p hlim)
    (affineBody_edgeDilation_tendsto T hT seq p hp hlim) c c₀
    (affineBody_finiteCoordinate_tendsto T hT seq p hlim w j)
  have H := (outputFrame_invFun_isometry (U.domain v)).continuous.continuousAt.tendsto.comp
    (NestedChainPlumbing.realBoundaryPoint_continuous.continuousAt.tendsto.comp hC)
  change Tendsto (fun k ↦ R.invFun (realBoundaryPoint
    ((Q.withDomains (d k)).coordinate (withComponentDomains_valid hT (d k)) (seq k).1 (c k))))
    atTop (𝓝 (R.invFun (realBoundaryPoint (Q.coordinate hU₀ p.1 c₀)))) at H
  rw [hPoint] at H
  refine H.congr (fun k ↦ ?_)
  let q := seq k
  let hq := hseq k
  let j' := T.affineBodyExternalIndex hT q hq x
  have hE := affineBodyCornerPulledCoordinate_pathEq T hT p q hp hq v x (.nil a) Q
  change T.affineBodyCornerPulledCoordinate hT p q hp hq v j' =
    (Q.withDomains (d k)).coordinate (withComponentDomains_valid hT (d k)) q.1 (c k) at hE
  exact (congrArg (R.invFun ∘ realBoundaryPoint) hE.symm).trans
    (T.affineBodyCornerPulledCoordinate_puncture hT p q hp hq v j').symm

private theorem bodyMarker_limit_from_other_branch (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (x : T.ExternalInput) {l : Fin (T.edges + 1)}
    (P : DownPath (T.withComponentDomains (T.bodyDomains hT p.2)) l
      (((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
        (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.origin v))
    (Q : DownPath (T.withComponentDomains (T.bodyDomains hT p.2)) l x.val.1)
    (hl : l ≠ ((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
        (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.origin v)
    (hDistinct :
      let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
      let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
      Q.coordinate hU₀ p.1 (finiteCoordinate (U₀.domain x.val.1) x.val.2) ≠
        P.coordinate hU₀ p.1 (U₀.firstFiniteCoordinate hU₀ ((U₀.affineContract hU₀ p hp).contraction.origin v))) :
    let A := (T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp
    Tendsto (fun k ↦ affineBodyPulledExternal T hT p (seq k) hp (hseq k) v x)
      atTop (𝓝 ((A.contraction.tree.domain v).puncture 0)) := by
  dsimp only
  let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let A := U₀.affineContract hU₀ p hp
  let m := A.contraction.tree.domain v
  let R := outputFrame m
  let a := A.contraction.origin v
  let c := U₀.firstFiniteCoordinate hU₀ a
  let d (k : ℕ) := T.bodyDomains hT (seq k).2
  let hU (k : ℕ) := withComponentDomains_valid hT (d k)
  let P' (k : ℕ) := P.withDomains (d k)
  let Q' (k : ℕ) := Q.withDomains (d k)
  let z (k : ℕ) := finiteCoordinate (d k x.val.1) x.val.2
  let z₀ := finiteCoordinate (U₀.domain x.val.1) x.val.2
  let s (k : ℕ) := (P' k).dilation (hU k) (seq k).1
  let n (k : ℕ) := (Q' k).coordinate (hU k) (seq k).1 (z k) - (P' k).coordinate (hU k) (seq k).1 c
  let δ := Q.coordinate hU₀ p.1 z₀ - P.coordinate hU₀ p.1 c
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hDistinct
  have hs (k : ℕ) : s k ≠ 0 :=
    ((P' k).dilation_pos (hU k) (seq k).1 (fun e ↦ (hseq k e).le) (fun e _ ↦ hseq k e)).ne'
  have hD := affineBody_finiteCoordinate_tendsto T hT seq p hlim
  have hS := affineBody_edgeDilation_tendsto T hT seq p hp hlim
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    have h := P.withDomains_dilation_tendsto hU₀ d (fun k ↦ (seq k).1) p.1 hS
    rw [origin_path_dilation_zero U₀ hU₀ p hp v P hl] at h
    exact h
  have hPt := P.withDomains_coordinate_tendsto hU₀ d (fun k ↦ (seq k).1) p.1 hD hS
    (fun _ ↦ c) c tendsto_const_nhds
  have hQt := Q.withDomains_coordinate_tendsto hU₀ d (fun k ↦ (seq k).1) p.1 hD hS z z₀ (hD x.val.1 x.val.2)
  have H := (outputFrame_invFun_isometry m).continuous.continuousAt.tendsto.comp
    (realBoundaryPoint_tendsto_of_ratio s n c δ hs hs₀ (hQt.sub hPt) hδ)
  change Tendsto (fun k ↦ R.invFun (realBoundaryPoint (c + n k / s k))) atTop (𝓝 (R.invFun 1)) at H
  have hOutput : R.invFun 1 = m.puncture 0 := by
    rw [← outputFrame_output m, R.inverse.1 (sphere_subset_closedBall (m.puncture_mem_discBoundary 0))]
  rw [hOutput] at H
  refine H.congr (fun k ↦ ?_)
  let q := seq k
  let hq := hseq k
  let j := T.affineBodyExternalIndex hT q hq x
  let u := T.affineBodyCornerPulledCoordinate hT p q hp hq v j
  have hE := affineBodyCornerPulledCoordinate_pathEq T hT p q hp hq v x P Q
  have h := (P' k).coordinate_sub (hU k) q.1 u c
  change (P' k).coordinate (hU k) q.1 u = (Q' k).coordinate (hU k) q.1 (z k) at hE
  rw [hE] at h
  have hu : c + n k / s k = u := by
    have hdiv : n k / s k = u - c := (div_eq_iff (hs k)).2 (by
      change n k = s k * (u - c) at h
      linarith only [h])
    rw [hdiv]
    ring
  rw [hu]
  exact (T.affineBodyCornerPulledCoordinate_puncture hT p q hp hq v j).symm

private theorem externalFlag_routes (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (a w : Fin (T.edges + 1)) (j : Fin (T.arity w))
    (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    Nonempty (DownPath T a w) ∨
      ∃ (l : Fin (T.edges + 1)) (P : DownPath T l a) (Q : DownPath T l w),
        l ≠ a ∧ Q.coordinate hT p (finiteCoordinate (T.domain w) j) ≠
          P.coordinate hT p (T.firstFiniteCoordinate hT a) := by
  obtain ⟨l,F⟩ := DownPath.fork (DownPath.fromRoot T hT a) (DownPath.fromRoot T hT w)
  cases F with
  | left Q => exact Or.inl ⟨Q⟩
  | right e he P =>
    let c := T.firstFiniteCoordinate hT a
    let z := finiteCoordinate (T.domain w) j
    have hlt : w < a := (he ▸ hT.2.1 e).trans_le (P.start_le_end hT)
    have hc : c ∈ T.subtreeInterval hT p a :=
      finiteCoordinate_mem_subtreeInterval T hT p hp a ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 a)⟩
    have hp' := P.coordinate_mem_subtreeInterval hT p hp hc
    let i := Fin.cast (congrArg T.arity he.symm) j
    have hNe : i ≠ T.slot e := fun heq ↦ hj ⟨e,
      dependentFin_ext T.arity he (congrArg Fin.val heq).symm⟩
    have hMark : finiteCoordinate (T.domain (T.parent e)) i = z :=
      finiteCoordinate_eq_of_heq (congrArg T.arity he) (dependent_apply_heq T.domain he) rfl
    have H := edgeCoordinate_ne_other_input T hT p hp e hp' i hNe
    rw [hMark] at H
    exact Or.inr ⟨w, .cons e he P, .nil w, hlt.ne, H.symm⟩
  | split e f he hf hne P Q =>
    let c := T.firstFiniteCoordinate hT a
    let z := finiteCoordinate (T.domain w) j
    have hlt : l < a := (he ▸ hT.2.1 e).trans_le (P.start_le_end hT)
    have hc : c ∈ T.subtreeInterval hT p a :=
      finiteCoordinate_mem_subtreeInterval T hT p hp a ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 a)⟩
    have hz : z ∈ T.subtreeInterval hT p w := finiteCoordinate_mem_subtreeInterval T hT p hp w j
    have hp' := P.coordinate_mem_subtreeInterval hT p hp hc
    have hq' := Q.coordinate_mem_subtreeInterval hT p hp hz
    have H := edgeCoordinate_ne_other_branch T hT p hp f e (hf.trans he.symm) hne.symm hq' hp'
    exact Or.inr ⟨l, .cons e he P, .cons f hf Q, hlt.ne, H⟩

private theorem affineBody_pulledExternal_commonLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (w : Fin (T.edges + 1)) (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
    ∃ z : ℂ,
      Tendsto (fun k ↦ affineBodyPulledExternal T hT p (seq k) hp (hseq k) v x) atTop (𝓝 z) ∧
      Tendsto (fun k ↦ (U₀.affineCornerGauge hU₀ p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
        ((U₀.affineParentDomain hU₀ (seq k) (hseq k)).puncture
          (U₀.affineParentExternalIndex hU₀ (seq k) (hseq k) x).succ)) atTop (𝓝 z) := by
  dsimp only
  let U₀ := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU₀ := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let x : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
  let a := (U₀.affineContract hU₀ p hp).contraction.origin v
  rcases externalFlag_routes U₀ hU₀ p.1 hp a w j hj with hQ | ⟨l,P,Q,hl,hD⟩
  · obtain ⟨Q⟩ := hQ
    exact ⟨_, bodyMarker_limit_descendantFlag T hT p hp seq hseq hlim v w j hj Q,
      marker_limit_descendantFlag U₀ hU₀ p hp seq hseq hlim v w j hj Q⟩
  · exact ⟨_, bodyMarker_limit_from_other_branch T hT p hp seq hseq hlim v x P Q hl hD,
      marker_limit_from_other_branch U₀ hU₀ p hp seq hseq hlim v x P Q hl hD⟩

private theorem affineBodyExternalIndex_frozen (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q) (x : T.ExternalInput) :
    let d := T.bodyDomains hT p.2
    let U₀ := T.withComponentDomains d
    let hU₀ := withComponentDomains_valid hT d
    T.affineBodyExternalIndex hT q hq x =
      Fin.cast (withComponentDomains_sewnArity T d) (U₀.affineParentExternalIndex hU₀ q hq x) := by
  dsimp only
  let d := T.bodyDomains hT p.2
  let U₀ := T.withComponentDomains d
  let hU₀ := withComponentDomains_valid hT d
  let r : SewingParameters T.edges T.bodyCount := (q.1,p.2)
  have hr : SewingPositive r := hq
  have H := congrFun (congrArg Equiv.toFun (T.affineBodyExternalIndex_eq hT q r hq hr)) x
  change T.affineBodyExternalIndex hT q hq x =
    Fin.cast (withComponentDomains_sewnArity T d) (U₀.affineParentExternalIndex hU₀ r hr x) at H
  rw [U₀.affineParentExternalIndex_eq hU₀ r q hr hq] at H
  exact H

/-- At each ordered index, moving and frozen parent marks have the same
limit in the exact corner component. -/
theorem affineBodyCorner_puncture_commonLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p))
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (i : Fin (T.sewnArity + 1)) :
    let d := T.bodyDomains hT p.2
    let U₀ := T.withComponentDomains d
    let hU₀ := withComponentDomains_valid hT d
    let j := Fin.cast (congrArg (· + 1) (withComponentDomains_sewnArity T d).symm) i
    ∃ z : ℂ,
      Tendsto (fun k ↦ (T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v).invFun
        ((T.affineBodyPositiveDomain hT (seq k) (hseq k)).puncture i)) atTop (𝓝 z) ∧
      Tendsto (fun k ↦ (U₀.affineCornerGauge hU₀ p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
        ((U₀.affineParentDomain hU₀ (seq k) (hseq k)).puncture j)) atTop (𝓝 z) := by
  dsimp only
  let d := T.bodyDomains hT p.2
  let U₀ := T.withComponentDomains d
  let hU₀ := withComponentDomains_valid hT d
  let A := U₀.affineContract hU₀ p hp
  let H := withComponentDomains_sewnArity T d
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h : Fin.cast (congrArg (· + 1) H.symm) 0 = 0 := Fin.ext rfl
    rw [h]
    exact ⟨(A.contraction.tree.domain v).puncture 0,
      tendsto_const_nhds.congr fun k ↦ (T.affineBodyCornerGauge_output hT p (seq k) hp (hseq k) v).symm,
      tendsto_const_nhds.congr fun k ↦ (U₀.affineCornerGauge_output hU₀ p (seq k) hp (hseq k) v).symm⟩
  · let q := U₀.unitSewingParameter T.bodyCount
    let hq := U₀.unitSewingParameter_positive T.bodyCount
    let J := U₀.affineParentExternalIndex hU₀ q hq
    let j₀ := Fin.cast H.symm j
    let x := J.symm j₀
    have hIndex (k : ℕ) : U₀.affineParentExternalIndex hU₀ (seq k) (hseq k) x = j₀ :=
      (congrFun (congrArg Equiv.toFun (U₀.affineParentExternalIndex_eq hU₀ (seq k) q (hseq k) hq)) x).trans
        (J.apply_symm_apply j₀)
    have hMoving (k : ℕ) : T.affineBodyExternalIndex hT (seq k) (hseq k) x = j := by
      have H₁ := affineBodyExternalIndex_frozen T hT p (seq k) (hseq k) x
      dsimp only at H₁
      rw [H₁, hIndex k]
      exact Fin.ext rfl
    obtain ⟨z,hM,hF⟩ := affineBody_pulledExternal_commonLimit T hT p hp seq hseq hlim v
      x.val.1 x.val.2 x.property
    refine ⟨z, hM.congr (fun k ↦ ?_), hF.congr (fun k ↦ ?_)⟩
    · change (T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v).invFun
        ((T.affineBodyPositiveDomain hT (seq k) (hseq k)).puncture (T.affineBodyExternalIndex hT (seq k) (hseq k) x).succ) = _
      rw [hMoving k]
    · have h : (U₀.affineParentExternalIndex hU₀ (seq k) (hseq k) x).succ =
          Fin.cast (congrArg (· + 1) H.symm) j.succ :=
        Fin.ext (congrArg (fun y : Fin U₀.sewnArity ↦ y.val + 1) (hIndex k))
      exact congrArg (fun i' ↦
        (U₀.affineCornerGauge hU₀ p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
          ((U₀.affineParentDomain hU₀ (seq k) (hseq k)).puncture i')) h

end JainFirst.NativeInterface.V2.DomainTree

