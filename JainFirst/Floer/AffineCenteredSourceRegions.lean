module

public import JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineTreeNeckCoordinate
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.NativeInterface.Coherence

/-! The same actual centered cuts written in the original component frame. -/

public noncomputable section

open Complex Function Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) (R : T.AffineTreeEndRadii hT)

/-- The incoming collar inequality in the child frame. The root has no incoming cut. -/
def affineCenteredSourceIncoming (r : Fin T.edges → ℝ) (v : Fin (T.edges + 1)) (z : ℂ) : Prop :=
  Fin.cases True (fun e ↦ T.edgeDilation hT r e *
    ‖outputHalfPlaneCoordinate (T.domain e.succ) z -
      (finiteCoordinate (T.domain e.succ) (T.affineFirstInput hT e.succ) : ℂ)‖ <
    T.affineEdgeOuterRadius hT R e) v

/-- All exclusions for outgoing collars in the original source frame. -/
def affineCenteredSourceOutgoing (r : Fin T.edges → ℝ) (v : Fin (T.edges + 1)) (z : ℂ) : Prop :=
  ∀ e : Fin T.edges, T.parent e = v →
    T.edgeDilation hT r e * (R e.succ).output <
      ‖outputHalfPlaneCoordinate (T.domain (T.parent e)) z -
        (finiteCoordinate (T.domain (T.parent e)) (T.slot e) : ℂ)‖

variable {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)
  (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)

local notation "A₀" => T.affineContract hT p (fun e ↦ le_of_lt (hp e))
local notation "S" => PolygonDomain.surface (T.affineParentDomain hT p hp)

private theorem affineCenteredIncoming_iff (v : Fin (T.edges + 1)) {z : ℂ}
    (hz : z ∈ (T.domain v).surface) (hy : ((A₀).gauge v).toFun z ∈ S) :
    ((A₀).gauge v).toFun z ∈ T.incomingCollar (T.affineCenteredOuterCollar hT R p hp) v ↔
    T.affineCenteredSourceIncoming hT R p.1 v z := by
  cases v using Fin.cases with
  | zero => simp [affineCenteredSourceIncoming]
  | succ e =>
    let g := (A₀).gauge e.succ
    let y := g.toFun z
    have hD := T.affineContract_neckCoordinate_on_fibre hT p (fun f ↦ (hp f).le)
      e (hp e) y (by rwa [T.fibreSurface_eq_positiveSurface hT p hp e.succ])
    change T.affineCenteredNodeDistance hT p (fun f ↦ (hp f).le) e y = _ at hD
    have hInv : ((A₀).gauge e.succ).invFun y = z := g.inverse.1 hz.1
    rw [hInv] at hD
    simp only [incomingCollar_succ, affineCenteredOuterCollar, mem_ofPred_eq, affineCenteredSourceIncoming, Fin.cases_succ]
    change (y ∈ S ∧ T.affineCenteredNodeDistance hT p (fun f ↦ (hp f).le) e y < _) ↔ _
    rw [hD]
    exact and_iff_right hy

private theorem affineCenteredOutgoing_iff (v : Fin (T.edges + 1)) {z : ℂ}
    (hz : z ∈ (T.domain v).surface) (hy : ((A₀).gauge v).toFun z ∈ S) :
    (∀ e : Fin T.edges, T.parent e = v → ((A₀).gauge v).toFun z ∉ T.affineCenteredInnerCollar hT R p hp e) ↔
    T.affineCenteredSourceOutgoing hT R p.1 v z := by
  unfold affineCenteredSourceOutgoing
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  subst v
  simp only [affineCenteredInnerCollar, mem_ofPred_eq, hy, true_and, not_le,
    affineCenteredNodeDistance, ((A₀).gauge (T.parent e)).inverse.1 hz.1]

/-- Exact criterion for membership of the selected source cut before applying its actual gauge. -/
theorem affineCenteredCutFamily_centeredSource_iff (v : Fin (T.edges + 1)) (z : ℂ) :
    z ∈ (T.affineCenteredCutFamily hT R p hp hBound).region v ↔
      z ∈ (T.domain v).surface ∧ ((A₀).gauge v).toFun z ∈ S ∧
      T.affineCenteredSourceIncoming hT R p.1 v z ∧ T.affineCenteredSourceOutgoing hT R p.1 v z := by
  change (z ∈ (T.domain v).surface ∧ ((A₀).gauge v).toFun z ∈ S ∧
    (((A₀).gauge v).toFun z ∈ T.incomingCollar (T.affineCenteredOuterCollar hT R p hp) v ∧
      ∀ e : Fin T.edges, T.parent e = v → ((A₀).gauge v).toFun z ∉ T.affineCenteredInnerCollar hT R p hp e)) ↔ _
  exact and_congr_right fun hz ↦ and_congr_right fun hy ↦
    (T.affineCenteredIncoming_iff hT R p hp v hz hy).and (T.affineCenteredOutgoing_iff hT R p hp v hz hy)

end JainFirst.NativeInterface.V2.DomainTree
