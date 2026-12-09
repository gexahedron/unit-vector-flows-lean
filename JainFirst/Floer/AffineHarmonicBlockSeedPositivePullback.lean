module

public import JainFirst.Floer.ConsecutiveBlockSeedCovectorPullback
public import JainFirst.Floer.AffineHarmonicBlockPositivePullback
import all JainFirst.Floer.AffineHarmonicBlockPositivePullback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry

/-! Exact positive sewing of the interior Hamiltonian variation on the harmonic cuts. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O M : Type} (T : DomainTree O) (hT : T.Valid)
  (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "Source" => SewingParameters T.edges T.bodyCount × ℂ
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "positiveQ" => T.affineBodyCompressedParametersWith_positive hT R
local notation "pPhys" => Q p
local notation "hPhys" => (fun e ↦ Iff.mpr (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e) (hp e))
local notation "U" => T.withComponentDomains (T.bodyDomains hT (Prod.snd pPhys))
local notation "hU" => withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd pPhys))
local notation "A" => affineContract U hU pPhys hPhys
local notation "W" => EdgeSetContraction.tree (AffineContraction.contraction A)

set_option maxHeartbeats 2400000 in
/-- The source derivative on the actual retained component cut pulls back the interior model exactly. -/
theorem affineHarmonicBlockSeedCovector_positive_readback {m : ℕ} (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock T.sewnArity)
    (v : Fin (T.edges+1)) (w : Fin ((W).edges+1)) (r : Param) (hr : SewingPositive r) {z : ℂ}
    (hz : (r,z) ∈ (C v).region) {F : Source → ℂ} {u : Param → Fin T.sewnArity → ℂ}
    (hF : ContDiffAt ℝ ∞ F (r,z))
    (hSigned : ∀ t, (r,t) ∈ (C v).region → F (r,t) = outputHalfPlaneCoordinate ((W).domain w)
      ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun ((C v).embed r t)))
    (hMark : ∀ i, u r i = (outputFrame ((W).domain w)).toFun
      ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun
        (((C (0 : Fin (T.edges+1))).parentDomain r).puncture i.succ)))
    (hAngular : ∀ B ∉ range e,
      F (r,z) ≠ (T.affineHarmonicCornerPulledCoordinate hT p hp w r hr B.first : ℂ) →
        blockMask (T.affineHarmonicCornerPulledCoordinate hT p hp w r hr) B (F (r,z)) = 0)
    (hBody : ∀ B ∉ (Finset.univ.filter (fun D : ConsecutiveMarkBlock m ↦ D.first ≠ D.last)).map e,
      blockBodyWeight (T.affineHarmonicCornerPulledCoordinate hT p hp w r hr) B (F (r,z)) = 0) (x : M) :
    (blockSeedHamiltonian seed η ((C v).parentDomain r) ((C v).embed r z) x).comp
      (fderivWithin ℝ ((C v).embed r) ((C v).componentDomain r).surface z) =
        projectiveBlockSeedCovector seed η e u F (r,z) x := by
  let G := T.affineHarmonicNormalizedCornerGauge hT p hp w r hr
  let g := T.affineNormalizedBodyGauge hT v (Q r) (positiveQ r hr)
  let a := T.affineHarmonicCornerForwardAffine hT p hp w r hr
  let coords := T.affineHarmonicCornerPulledCoordinate hT p hp w r hr
  let parent := (C v).parentDomain r
  let body := (C v).componentDomain r
  have hGeom := T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v r hr
  have hzS := hGeom.2.2.1 hz
  have hpY := hGeom.2.2.2 hz
  have hEmbed := T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v r hr
  have hloc : ∀ᶠ t in 𝓝[body.surface] z, (r,t) ∈ (C v).region :=
    T.centeredRegion_eventually_mem hT hzS hz
  have hW : (outputHalfPlaneCoordinate parent ∘ g.toFun) =ᶠ[𝓝[body.surface] z]
      fun t ↦ (a.scale : ℂ) * F (r,t) + (a.offset : ℂ) := by
    filter_upwards [hloc] with t ht
    have hb : (C v).embed r t ∈ parent.surface := hGeom.2.2.2 ht
    have hCoord := T.affineHarmonicNormalizedCornerGauge_inverse_coordinate hT p hp w r hr hb
    change outputHalfPlaneCoordinate parent ((C v).embed r t) =
      (a.scale : ℂ) * outputHalfPlaneCoordinate ((W).domain w) (G.invFun ((C v).embed r t)) + (a.offset : ℂ) at hCoord
    rw [← hSigned t ht,hEmbed ht] at hCoord
    exact hCoord
  have hReal (i : Fin T.sewnArity) : u r i = realBoundaryPoint (coords i) :=
    (hMark i).trans (T.affineHarmonicNormalizedCornerGauge_framed_parentMark hT p hp w r hr i)
  have hCenter (i : Fin T.sewnArity) : finiteCoordinate parent i = a.scale * coords i + a.offset :=
    T.affineHarmonicCornerForwardAffine_coordinate hT p hp w r hr i
  have hOrd : StrictMono coords := T.affineHarmonicCornerPulledCoordinate_strictMono hT p hp w r hr
  have hgP : g.toFun z ∈ parent.surface := hEmbed hz ▸ hpY
  have hOmit (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ range e) : blockMask coords B (F (r,z)) = 0 := by
    apply hAngular B hB
    intro hnz
    have hEq : outputHalfPlaneCoordinate parent (g.toFun z) =
        (a.scale : ℂ) * F (r,z) + (a.offset : ℂ) := hW.self_of_nhdsWithin hzS
    rw [hnz] at hEq
    apply outputHalfPlaneCoordinate_ne_mark parent hgP B.first
    rw [hEq,hCenter B.first,ofReal_add,ofReal_mul]
  have hExact := projectiveBlockSeedCovector_eq_pullback seed η e body parent g hzS hgP hF coords hOrd hReal
    a.scale_pos hW hCenter hOmit hBody x
  have hopen := T.affineNormalizedCenteredSewingPatchWith_region_open hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v
  have hDeriv := (C v).embed_fderivWithin_eq_of_gauge hopen r hzS hz g hEmbed
  rw [hEmbed hz,hDeriv]
  exact hExact

end JainFirst.NativeInterface.V2.DomainTree
