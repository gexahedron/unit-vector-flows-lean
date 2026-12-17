module

public import JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
import all JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineFibreRelativeLimits
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import Mathlib.Logic.Relation

/-!
# Retained node limits with varying bodies

On a limiting sewn fibre the relative moving gauges converge on the
closed disc. Across a retained edge the comparison with the frozen
corner maps tends to the identity in the parent fibre frame. This
transfers both compact-uniform node collapses.
-/

open Filter Function Metric Relation Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineBodyEdgeChange_apply (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q)
    (e : Fin T.edges) {z : ℂ} (hz : z ∈ closedDisc) :
    let U := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let G := (U.affineContract hU q (fun f ↦ (hq f).le)).gauge
    let M := T.affineBodyPositiveGauge hT q hq
    (T.affineBodyEdgeChange hT p q hq e).toFun
      ((relativeGauge (T := T) G (T.parent e) e.succ).toFun z) =
      (relativeGauge (T := T) M (T.parent e) e.succ).toFun z := by
  dsimp only
  let U := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let G := (U.affineContract hU q (fun f ↦ (hq f).le)).gauge
  let M := T.affineBodyPositiveGauge hT q hq
  let L := relativeGauge (T := T) G (T.parent e) e.succ
  let N := relativeGauge (T := T) M (T.parent e) e.succ
  change N.toFun (L.invFun (L.toFun z)) = N.toFun z
  rw [L.inverse.1 hz]

set_option maxHeartbeats 1500000 in
theorem affineBody_relativeGauge_fibre_uniform (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : ∀ e, 0 ≤ p.1 e) (hlim : Tendsto seq atTop (𝓝 p))
    (v w : Fin (T.edges + 1)) :
    let U := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let A := U.affineContract hU p hp
    A.contraction.vertex v = A.contraction.vertex w →
      TendstoUniformlyOn (fun k ↦ (relativeGauge (T := T) (T.affineBodyPositiveGauge hT (seq k) (hseq k)) v w).toFun)
        (relativeGauge (T := T) A.gauge v w).toFun atTop closedDisc := by
  dsimp only
  let U := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let A := U.affineContract hU p hp
  let M (k : ℕ) := T.affineBodyPositiveGauge hT (seq k) (hseq k)
  let G (k : ℕ) := (U.affineContract hU (seq k) (fun e ↦ (hseq k e).le)).gauge
  intro hF
  have hc := (A.contraction.fibre v w).1 hF
  clear hF
  induction hc with
  | rel u v h =>
    obtain ⟨e, hne, rfl, rfl⟩ := h
    have hpos := lt_of_le_of_ne (hp e) fun he ↦ hne he.symm
    have hG := affineContract_relativeGauge_positive_uniform U hU seq p hseq hp hlim e hpos
    have hChange := T.affineBodyEdgeChange_tendstoUniformly hT seq p hseq hp hlim e
    let L (k : ℕ) := relativeGauge (T := T) (G k) (T.parent e) e.succ
    let L₀ := relativeGauge (T := T) A.gauge (T.parent e) e.succ
    let D (k : ℕ) := T.affineBodyEdgeChange hT p (seq k) (hseq k) e
    have hL : TendstoUniformlyOn (fun k ↦ (L k).toFun) L₀.toFun atTop closedDisc := hG
    have hD : TendstoUniformlyOn (fun k ↦ (D k).toFun) DiscAutomorphism.refl.toFun atTop closedDisc := hChange
    have H := DiscAutomorphism.trans_toFun_uniform hL hD
    exact H.congr (Eventually.of_forall fun k z hz ↦ affineBodyEdgeChange_apply T hT p (seq k) (hseq k) e hz)
  | refl v =>
    have H := uniform_const_map (id : ℂ → ℂ)
    have H' := H.congr (Eventually.of_forall fun k _ hz ↦ (relativeGauge_self (M k) v hz).symm)
    exact H'.congr_right fun _ hz ↦ (relativeGauge_self A.gauge v hz).symm
  | symm u v _ h =>
    exact DiscAutomorphism.invFun_uniform_of_toFun_uniform _ (relativeGauge (T := T) A.gauge u v) h
  | trans u v w _ _ huv hvw =>
    have H := DiscAutomorphism.trans_toFun_uniform hvw huv
    exact (H.congr (Eventually.of_forall fun k ↦ relativeGauge_comp (M k) u v w)).congr_right
      (relativeGauge_comp A.gauge u v w)

private theorem uniformNodeCollapse_of_change {n m : ℕ}
    (dp : Domain n) (dc : Domain m) (a b : ℂ) (ha : a ∈ closedDisc)
    (L N H : ℕ → DiscAutomorphism)
    (hH : TendstoUniformlyOn (fun k ↦ (H k).toFun) id atTop closedDisc)
    (hEq : ∀ k, EqOn ((L k).trans (H k)).toFun (N k).toFun closedDisc)
    (hL : (∀ K : Set ℂ, IsCompact K → K ⊆ dc.surface →
      TendstoUniformlyOn (fun k ↦ (L k).toFun) (fun _ ↦ a) atTop K) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ dp.surface →
      TendstoUniformlyOn (fun k ↦ (L k).invFun) (fun _ ↦ b) atTop K) :
    (∀ K : Set ℂ, IsCompact K → K ⊆ dc.surface →
      TendstoUniformlyOn (fun k ↦ (N k).toFun) (fun _ ↦ a) atTop K) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ dp.surface →
      TendstoUniformlyOn (fun k ↦ (N k).invFun) (fun _ ↦ b) atTop K := by
  constructor
  · intro K hK hKS
    have h := closedDisc_comp_uniform H DiscAutomorphism.refl
      (fun k _ hz ↦ (L k).mapsTo_closed (hKS hz).1) (fun _ _ ↦ ha) (hL.1 K hK hKS) hH
    exact h.congr (Eventually.of_forall fun k _ hz ↦ hEq k (hKS hz).1)
  · intro K hK hKS
    have h := DiscAutomorphism.invFun_uniform_of_toFun_uniform H DiscAutomorphism.refl hH
    obtain ⟨S,hS,hSS,hMaps⟩ := pullback_compact dp hK (fun k ↦ (H k).symm)
      DiscAutomorphism.refl h (fun _ hz ↦ (hKS hz).1) hKS
    have H' := uniform_collapse_comp (hL.2 S hS hSS) (fun k ↦ (H k).invFun) hMaps
    exact H'.congr (Eventually.of_forall fun k _ hz ↦
      inverse_eqOn_of_forward_eqOn ((L k).trans (H k)) (N k) (hEq k) (hKS hz).1)

set_option maxHeartbeats 2000000 in
theorem affineBodyCorner_retainedNodeLimits (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p)) :
    let U := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let A := U.affineContract hU p hp
    let W := A.contraction.tree
    let φ (v : Fin (W.edges + 1)) (k : ℕ) := T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v
    ∀ e, (∀ K : Set ℂ, IsCompact K → K ⊆ (W.domain e.succ).surface →
      TendstoUniformlyOn (fun k z ↦ (φ (W.parent e) k).invFun ((φ e.succ k).toFun z))
        (fun _ ↦ (W.domain (W.parent e)).puncture (W.slot e).succ) atTop K) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ (W.domain (W.parent e)).surface →
        TendstoUniformlyOn (fun k z ↦ (φ e.succ k).invFun ((φ (W.parent e) k).toFun z))
          (fun _ ↦ (W.domain e.succ).puncture 0) atTop K) := by
  dsimp only
  let U := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let A := U.affineContract hU p hp
  let W := A.contraction.tree
  let φ (v : Fin (W.edges + 1)) (k : ℕ) :=
    T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v
  let ψ (v : Fin (W.edges + 1)) (k : ℕ) :=
    U.affineCornerGauge hU p (seq k) hp (fun e ↦ (hseq k e).le) v
  let G (k : ℕ) := (U.affineContract hU (seq k) (fun e ↦ (hseq k e).le)).gauge
  let M (k : ℕ) := T.affineBodyPositiveGauge hT (seq k) (hseq k)
  intro e
  let f := (A.contraction.retained e).val
  let v := T.parent f
  let u := A.contraction.origin (W.parent e)
  let w := A.contraction.origin e.succ
  have hw : w = f.succ := A.contraction.origin_succ e
  have hF : A.contraction.vertex u = A.contraction.vertex v :=
    (A.contraction.vertex_origin (W.parent e)).trans (A.contraction.parent e).symm
  let R₀ := relativeGauge (T := T) A.gauge u v
  let R (k : ℕ) := relativeGauge (T := T) (G k) u v
  let S (k : ℕ) := relativeGauge (T := T) (M k) u v
  let L (k : ℕ) := relativeGauge (T := T) (G k) v w
  let N (k : ℕ) := relativeGauge (T := T) (M k) v w
  let D (k : ℕ) := T.affineBodyEdgeChange hT p (seq k) (hseq k) f
  let J (k : ℕ) := (ψ e.succ k).trans (ψ (W.parent e) k).symm
  let B (k : ℕ) := (φ e.succ k).trans (φ (W.parent e) k).symm
  let P := A.gauge u
  let C := A.gauge w
  let H (k : ℕ) := (((P.symm.trans (R k).symm).trans (D k)).trans (S k)).trans P
  have hR : TendstoUniformlyOn (fun k ↦ (R k).toFun) R₀.toFun atTop closedDisc :=
    U.affineContract_relativeGauge_fibre_uniform hU seq p hseq hp hlim u v hF
  have hS : TendstoUniformlyOn (fun k ↦ (S k).toFun) R₀.toFun atTop closedDisc :=
    T.affineBody_relativeGauge_fibre_uniform hT seq p hseq hp hlim u v hF
  have hD : TendstoUniformlyOn (fun k ↦ (D k).toFun) DiscAutomorphism.refl.toFun atTop closedDisc :=
    T.affineBodyEdgeChange_tendstoUniformly hT seq p hseq hp hlim f
  have hInv : TendstoUniformlyOn (fun k ↦ (R k).symm.toFun) R₀.symm.toFun atTop closedDisc :=
    DiscAutomorphism.invFun_uniform_of_toFun_uniform R R₀ hR
  have hP : TendstoUniformlyOn (fun _ : ℕ ↦ P.symm.toFun) P.symm.toFun atTop closedDisc :=
    uniform_const_map _
  have hPost : TendstoUniformlyOn (fun _ : ℕ ↦ P.toFun) P.toFun atTop closedDisc :=
    uniform_const_map _
  have HH := DiscAutomorphism.trans_toFun_uniform
    (DiscAutomorphism.trans_toFun_uniform
      (DiscAutomorphism.trans_toFun_uniform
        (DiscAutomorphism.trans_toFun_uniform hP hInv) hD) hS) hPost
  have hH : TendstoUniformlyOn (fun k ↦ (H k).toFun) id atTop closedDisc := by
    refine HH.congr_right (fun z hz ↦ ?_)
    change P.toFun (R₀.toFun (R₀.invFun (P.invFun z))) = z
    rw [R₀.inverse.2 (P.mapsTo_closed_inv hz), P.inverse.2 hz]
  have hJD (k : ℕ) (z : ℂ) (hz : z ∈ closedDisc) :
      (J k).toFun z = P.toFun ((R k).toFun ((L k).toFun (C.invFun z))) := by
    exact congrArg P.toFun ((relativeGauge_comp (G k) u v w (C.mapsTo_closed_inv hz)).symm)
  have hBM (k : ℕ) (z : ℂ) (hz : z ∈ closedDisc) :
      (B k).toFun z = P.toFun ((S k).toFun ((N k).toFun (C.invFun z))) := by
    exact congrArg P.toFun ((relativeGauge_comp (M k) u v w (C.mapsTo_closed_inv hz)).symm)
  have hEq (k : ℕ) : EqOn ((J k).trans (H k)).toFun (B k).toFun closedDisc := by
    intro z hz
    let x := C.invFun z
    have hx : x ∈ closedDisc := C.mapsTo_closed_inv hz
    have hDN : (D k).toFun ((L k).toFun x) = (N k).toFun x := by
      change (D k).toFun ((relativeGauge (T := T) (G k) v w).toFun x) =
        (relativeGauge (T := T) (M k) v w).toFun x
      rw [hw]
      exact affineBodyEdgeChange_apply T hT p (seq k) (hseq k) f hx
    change P.toFun ((S k).toFun ((D k).toFun ((R k).invFun (P.invFun ((J k).toFun z))))) = _
    rw [hJD k z hz, P.inverse.1 ((R k).mapsTo_closed ((L k).mapsTo_closed hx)),
      (R k).inverse.1 ((L k).mapsTo_closed hx), hDN, ← hBM k z hz]
  let a := (W.domain (W.parent e)).puncture (W.slot e).succ
  let b := (W.domain e.succ).puncture 0
  have ha : a ∈ closedDisc := sphere_subset_closedBall ((W.domain (W.parent e)).puncture_mem_discBoundary _)
  exact uniformNodeCollapse_of_change (W.domain (W.parent e)) (W.domain e.succ) a b ha J B H hH hEq
    (U.affineContract_retainedNodeLimits hU p hp seq hseq hlim e)

end JainFirst.NativeInterface.V2.DomainTree

