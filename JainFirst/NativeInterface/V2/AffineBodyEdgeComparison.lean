module

public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
public import JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
public import JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineFibreRelativeLimits
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Exact comparison of moving and frozen affine edge gauges

Compare the two actual edge maps in the parent frame. Their comparison
has dilation equal to the ratio of the original dilations. This is a
nondegenerate comparison even across a retained node.
-/

open Complex Filter Function Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

namespace BoundaryAffine

private theorem eq_of_scale_offset {f g : BoundaryAffine}
    (hs : f.scale = g.scale) (ho : f.offset = g.offset) : f = g := by
  cases f with
  | mk sf _ of' =>
    cases g with
    | mk sg _ og =>
      change sf = sg at hs
      change of' = og at ho
      cases hs
      cases ho
      rfl

theorem between_trans_ratio (s t a b c : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (between s a b hs).trans (between (t/s) b c (div_pos ht hs)) = between t a c ht := by
  refine eq_of_scale_offset ?_ ?_
  · change t / s * s = t
    exact div_mul_cancel₀ t hs.ne'
  · change t / s * (b - s*a) + (c - t / s * b) = c - t*a
    field_simp [hs.ne']
    ring

theorem between_one_self_toFun (a : ℝ) : EqOn (between 1 a a one_pos).gauge.toFun id closedDisc := by
  intro z hz
  by_cases h : z = 1
  · subst z
    exact gauge_one _
  · have H := between_gauge_cayley 1 a a one_pos (inverseCayley_im_nonneg hz h)
    rw [cayley_inverseCayley h] at H
    rw [show (a : ℂ) + ((1 : ℝ) : ℂ) * (inverseCayley z - (a : ℂ)) = inverseCayley z by
      push_cast
      ring, cayley_inverseCayley h] at H
    exact H

end BoundaryAffine

namespace DomainTree

open MarkedAffineSplice

variable {O : Type}

/-- The actual fully sewn component gauge of the body installed at this parameter. -/
@[expose] def affineBodyPositiveGauge (T : DomainTree O) (hT : T.Valid)
    (q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q)
    (v : Fin (T.edges + 1)) : DiscAutomorphism :=
  ((T.withComponentDomains (T.bodyDomains hT q.2)).affineContract
    (withComponentDomains_valid hT (T.bodyDomains hT q.2)) q (fun e ↦ (hq e).le)).gauge v

/-- The actual gauge from a component of the limiting body contraction
to the fully sewn moving parent. -/
@[expose] def affineBodyCornerGauge (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1)) :
    DiscAutomorphism :=
  let A := (T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
    (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp
  let w := A.contraction.origin v
  (A.gauge w).symm.trans (T.affineBodyPositiveGauge hT q hq w)

/-- Compare a frozen edge gauge with the moving one, in the same original
parent component frame. -/
@[expose] def affineBodyEdgeChange (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q) (e : Fin T.edges) :
    DiscAutomorphism :=
  let U := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let G := (U.affineContract hU q (fun f ↦ (hq f).le)).gauge
  let M := T.affineBodyPositiveGauge hT q hq
  (relativeGauge (T := T) G (T.parent e) e.succ).symm.trans
    (relativeGauge (T := T) M (T.parent e) e.succ)

private theorem affineBodyEdgeChange_eq (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q) (e : Fin T.edges) :
    let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
    let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
    let s := (U p).edgeDilation (hU p) q.1 e
    let t := (U q).edgeDilation (hU q) q.1 e
    let b := (U p).edgeAnchor e
    let c := (U q).edgeAnchor e
    let P := outputFrame (T.domain (T.parent e))
    let D := (BoundaryAffine.between (t/s) b c
      (div_pos (edgeDilation_pos (U q) (hU q) q.1 (fun f ↦ (hq f).le) e (hq e))
        (edgeDilation_pos (U p) (hU p) q.1 (fun f ↦ (hq f).le) e (hq e)))).gauge
    EqOn (T.affineBodyEdgeChange hT p q hq e).toFun (P.invFun ∘ D.toFun ∘ P.toFun) closedDisc := by
  dsimp only
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
  let hq₀ (f : Fin T.edges) : 0 ≤ q.1 f := (hq f).le
  let G := ((U p).affineContract (hU p) q hq₀).gauge
  let M := T.affineBodyPositiveGauge hT q hq
  let L := relativeGauge (T := T) G (T.parent e) e.succ
  let N := relativeGauge (T := T) M (T.parent e) e.succ
  let a := T.firstFiniteCoordinate hT e.succ
  let b := (U p).edgeAnchor e
  let c := (U q).edgeAnchor e
  let s := (U p).edgeDilation (hU p) q.1 e
  let t := (U q).edgeDilation (hU q) q.1 e
  have hs : 0 < s := edgeDilation_pos (U p) (hU p) q.1 hq₀ e (hq e)
  have ht : 0 < t := edgeDilation_pos (U q) (hU q) q.1 hq₀ e (hq e)
  let B := BoundaryAffine.between s a b hs
  let C := BoundaryAffine.between t a c ht
  let D := BoundaryAffine.between (t/s) b c (div_pos ht hs)
  let P := outputFrame (T.domain (T.parent e))
  let Q := outputFrame (T.domain e.succ)
  have hA (r : SewingParameters T.edges T.bodyCount) : (U r).firstFiniteCoordinate (hU r) e.succ = a :=
    T.bodyDomains_finiteCoordinate_anchor hT r.2 e.succ _ (Or.inl rfl)
  have hRelative (r : SewingParameters T.edges T.bodyCount) :
      let K := ((U r).affineContract (hU r) q hq₀).gauge
      let F := BoundaryAffine.between ((U r).edgeDilation (hU r) q.1 e) a ((U r).edgeAnchor e)
        (edgeDilation_pos (U r) (hU r) q.1 hq₀ e (hq e))
      EqOn (relativeGauge (T := T) K (T.parent e) e.succ).toFun
        (P.invFun ∘ F.gauge.toFun ∘ Q.toFun) closedDisc := by
    have H := affineContract_relative_dilation (U r) (hU r) q hq₀ e (hq e)
    dsimp only at H
    change EqOn _ ((outputFrame (T.bodyDomains hT r.2 (T.parent e))).invFun ∘
      (BoundaryAffine.between ((U r).edgeDilation (hU r) q.1 e)
        ((U r).firstFiniteCoordinate (hU r) e.succ) ((U r).edgeAnchor e)
        (edgeDilation_pos (U r) (hU r) q.1 hq₀ e (hq e))).gauge.toFun ∘
      (outputFrame (T.bodyDomains hT r.2 e.succ)).toFun) closedDisc at H
    rw [T.bodyDomains_outputFrame hT r.2, T.bodyDomains_outputFrame hT r.2, hA r] at H
    exact H
  have hL : EqOn L.toFun (P.invFun ∘ B.gauge.toFun ∘ Q.toFun) closedDisc := hRelative p
  have hN : EqOn N.toFun (P.invFun ∘ C.gauge.toFun ∘ Q.toFun) closedDisc := hRelative q
  have hComp : B.trans D = C := BoundaryAffine.between_trans_ratio s t a b c hs ht
  have hMap (z : ℂ) (hz : z ∈ closedDisc) :
      P.invFun (D.gauge.toFun (P.toFun (L.toFun z))) = N.toFun z := by
    have hw := Q.mapsTo_closed hz
    rw [hL hz, Function.comp_apply, Function.comp_apply, P.inverse.2 (B.gauge.mapsTo_closed hw),
      ← B.gauge_trans D hw, hComp]
    exact (hN hz).symm
  intro z hz
  have hz' := L.mapsTo_closed_inv hz
  have h := hMap _ hz'
  rw [L.inverse.2 hz] at h
  exact h.symm

theorem affineBodyEdgeChange_tendstoUniformly (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : ∀ e, 0 ≤ p.1 e)
    (hlim : Tendsto seq atTop (𝓝 p)) (e : Fin T.edges) :
    TendstoUniformlyOn (fun k ↦ (T.affineBodyEdgeChange hT p (seq k) (hseq k) e).toFun)
      id atTop closedDisc := by
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
  let b := (U p).edgeAnchor e
  let c (k : ℕ) := (U (seq k)).edgeAnchor e
  let s (k : ℕ) := (U p).edgeDilation (hU p) (seq k).1 e
  let t (k : ℕ) := (U (seq k)).edgeDilation (hU (seq k)) (seq k).1 e
  have hs (k : ℕ) : 0 < s k := edgeDilation_pos (U p) (hU p) (seq k).1 (fun f ↦ (hseq k f).le) e (hseq k e)
  have ht (k : ℕ) : 0 < t k := edgeDilation_pos (U (seq k)) (hU (seq k)) (seq k).1 (fun f ↦ (hseq k f).le) e (hseq k e)
  have hAnchor := (continuous_finiteCoordinate (T.slot e)).comp
    ((T.bodyDomains_continuous hT (T.parent e)).comp (continuous_snd :
      Continuous (Prod.snd : SewingParameters T.edges T.bodyCount → Fin T.bodyCount → ℝ)))
  have hc : Tendsto c atTop (𝓝 b) := hAnchor.continuousAt.tendsto.comp hlim
  have h1 := T.affineBody_edgeDilation_ratio_tendsto hT seq p hseq hp hlim e
  have hB := BoundaryAffine.between_forward_positive_uniform (fun k ↦ t k / s k) (fun _ ↦ b) c
    (fun k ↦ div_pos (ht k) (hs k)) one_pos h1 tendsto_const_nhds hc
  let P := outputFrame (T.domain (T.parent e))
  have hX := (hB.comp P.toFun).mono P.mapsTo_closed
  have H := (outputFrame_invFun_isometry (T.domain (T.parent e))).uniformContinuous.comp_tendstoUniformlyOn hX
  refine (H.congr (Eventually.of_forall fun k z hz ↦ ?_)).congr_right ?_
  · exact (affineBodyEdgeChange_eq T hT p (seq k) (hseq k) e hz).symm
  · intro z hz
    change P.invFun ((BoundaryAffine.between 1 b b one_pos).gauge.toFun (P.toFun z)) = z
    rw [BoundaryAffine.between_one_self_toFun b (P.mapsTo_closed hz)]
    exact P.inverse.1 hz

end DomainTree

end JainFirst.NativeInterface.V2

