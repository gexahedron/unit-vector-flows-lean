module

public import JainFirst.NativeInterface.V2.AffineTreeDilation
public import JainFirst.NativeInterface.V2.AffineDiscPositiveLimit
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
# Relative gauge convergence within contracted fibres

Each sewn edge has a positive limiting affine dilation. These one-edge
limits compose along the connected fibre, so relative coordinates converge
on the closed disc to the exact coordinates of the limiting contraction.
-/

open Filter Function Metric Set Relation
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

/-- The gauge from the (w)-component to the (v)-component of one family. -/
@[expose] def relativeGauge (G : Fin (T.edges + 1) → DiscAutomorphism) (v w : Fin (T.edges + 1)) :
    DiscAutomorphism := (G w).trans (G v).symm

private theorem relativeGauge_self (G : Fin (T.edges + 1) → DiscAutomorphism) (v : Fin (T.edges + 1)) :
    EqOn (relativeGauge (T := T) G v v).toFun id closedDisc := by
  intro z hz
  exact (G v).inverse.1 hz

private theorem relativeGauge_comp (G : Fin (T.edges + 1) → DiscAutomorphism) (u v w : Fin (T.edges + 1)) :
    EqOn ((relativeGauge (T := T) G v w).trans (relativeGauge (T := T) G u v)).toFun
      (relativeGauge (T := T) G u w).toFun closedDisc := by
  intro z hz
  change (G u).invFun ((G v).toFun ((G v).invFun ((G w).toFun z))) = (G u).invFun ((G w).toFun z)
  rw [(G v).inverse.2 ((G w).mapsTo_closed hz)]

/-- Positive limiting edges converge in their exact original relative gauges. -/
theorem affineContract_relativeGauge_positive_uniform (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (seq : ℕ → SewingParameters T.edges b) (p : SewingParameters T.edges b)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : ∀ e, 0 ≤ p.1 e) (hlim : Tendsto seq atTop (𝓝 p))
    (e : Fin T.edges) (he : 0 < p.1 e) :
    let G (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge
    let G₀ := (T.affineContract hT p hp).gauge
    TendstoUniformlyOn (fun k ↦ (relativeGauge (T := T) (G k) (T.parent e) e.succ).toFun)
      (relativeGauge (T := T) G₀ (T.parent e) e.succ).toFun atTop closedDisc := by
  let s (k : ℕ) := T.edgeDilation hT (seq k).1 e
  let s₀ := T.edgeDilation hT p.1 e
  let a := T.firstFiniteCoordinate hT e.succ
  let c := finiteCoordinate (T.domain (T.parent e)) (T.slot e)
  have hs (k : ℕ) : 0 < s k := edgeDilation_pos T hT (seq k).1 (fun f ↦ (hseq k f).le) e (hseq k e)
  have hs₀ : 0 < s₀ := edgeDilation_pos T hT p.1 hp e he
  have hl (f : Fin T.edges) : Tendsto (fun k ↦ (seq k).1 f) atTop (𝓝 (p.1 f)) := by
    have hc : Continuous (fun u : SewingParameters T.edges b ↦ u.1 f) :=
      (continuous_apply f).comp continuous_fst
    exact hc.continuousAt.tendsto.comp hlim
  have h : Tendsto s atTop (𝓝 s₀) := edgeDilation_tendsto T hT (fun k ↦ (seq k).1) p.1 hp hl e
  have hB := BoundaryAffine.between_forward_positive_uniform s (fun _ ↦ a) (fun _ ↦ c) hs hs₀ h
      tendsto_const_nhds tendsto_const_nhds
  let L := outputFrame (T.domain e.succ)
  let R := outputFrame (T.domain (T.parent e))
  have h₁ := (hB.comp L.toFun).mono L.mapsTo_closed
  have H := (outputFrame_invFun_isometry (T.domain (T.parent e))).uniformContinuous.comp_tendstoUniformlyOn h₁
  refine (H.congr (Eventually.of_forall fun k ↦ ?_)).congr_right ?_
  · intro z hz
    exact (affineContract_relative_dilation T hT (seq k) (fun f ↦ (hseq k f).le) e (hseq k e) hz).symm
  · intro z hz
    exact (affineContract_relative_dilation T hT p hp e he hz).symm

/-- In any connected limiting fibre, exact relative maps converge on the closed disc. -/
theorem affineContract_relativeGauge_fibre_uniform (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (seq : ℕ → SewingParameters T.edges b) (p : SewingParameters T.edges b)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : ∀ e, 0 ≤ p.1 e) (hlim : Tendsto seq atTop (𝓝 p))
    (v w : Fin (T.edges + 1))
    (hF : (T.affineContract hT p hp).contraction.vertex v =
      (T.affineContract hT p hp).contraction.vertex w) :
    let G (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge
    let G₀ := (T.affineContract hT p hp).gauge
    TendstoUniformlyOn (fun k ↦ (relativeGauge (T := T) (G k) v w).toFun)
      (relativeGauge (T := T) G₀ v w).toFun atTop closedDisc := by
  let G (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge
  let G₀ := (T.affineContract hT p hp).gauge
  change TendstoUniformlyOn (fun k ↦ (relativeGauge (T := T) (G k) v w).toFun)
    (relativeGauge (T := T) G₀ v w).toFun atTop closedDisc
  have hc := ((T.affineContract hT p hp).contraction.fibre v w).1 hF
  clear hF
  induction hc with
  | rel u v h =>
    obtain ⟨e, hne, rfl, rfl⟩ := h
    exact affineContract_relativeGauge_positive_uniform T hT seq p hseq hp hlim e
      (lt_of_le_of_ne (hp e) fun he ↦ hne he.symm)
  | refl v =>
    have H : TendstoUniformlyOn (fun _ : ℕ ↦ (id : ℂ → ℂ)) id atTop closedDisc := by
      rw [Metric.tendstoUniformlyOn_iff]
      exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
    have H' := H.congr (Eventually.of_forall fun k _ hz ↦ (relativeGauge_self (G k) v hz).symm)
    exact H'.congr_right (fun _ hz ↦ (relativeGauge_self G₀ v hz).symm)
  | symm u v _ h =>
    exact DiscAutomorphism.invFun_uniform_of_toFun_uniform _
      (relativeGauge (T := T) G₀ u v) h
  | trans u v w _ _ huv hvw =>
    exact (DiscAutomorphism.trans_toFun_uniform hvw huv).congr
      (Eventually.of_forall fun k ↦ relativeGauge_comp (G k) u v w)
      |>.congr_right (relativeGauge_comp G₀ u v w)

end JainFirst.NativeInterface.V2.DomainTree

