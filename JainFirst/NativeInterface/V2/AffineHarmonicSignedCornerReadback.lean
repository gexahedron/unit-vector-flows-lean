module

public import JainFirst.NativeInterface.V2.AffineSignedCornerMarkVectors
public import JainFirst.NativeInterface.V2.AffineSignedFibreSourceCoordinate
public import JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
public import JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
public import JainFirst.Floer.AffineHarmonicCornerPositiveCoordinates
import all JainFirst.Floer.AffineHarmonicCornerPositiveCoordinates
import all JainFirst.NativeInterface.V2.AffineSignedCornerMarkVectors
import all JainFirst.NativeInterface.V2.AffineSignedFibreSourceCoordinate
import all JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCuts
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineHarmonicBodyParameters

/-! The signed projective name of every moving mark and source point
uses the literal normalized gauges and the chosen harmonic compression. -/

open Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "d" => (fun p : Param ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : Param ↦ T.withComponentDomains (d p))
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (d p))
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "positiveQ" => T.affineBodyCompressedParametersWith_positive hT R

private theorem harmonicCompression_contDiff : ContDiff ℝ ∞ Q :=
  T.affineBodyCompressedParametersWith_contDiff hT R
    (T.affineHarmonicBodyEndRadii_input_contDiff hT) (T.affineHarmonicBodyEndRadii_output_contDiff hT)

variable (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)

local notation "q" => Q p
local notation "hn" => (fun e ↦ Iff.mpr (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e) (hp e))
local notation "A" => affineContract (U q) (hU q) q hn
local notation "W" => EdgeSetContraction.tree (AffineContraction.contraction A)

set_option maxHeartbeats 2700000 in
/-- The signed source-coordinate model agrees with the actual harmonic
plumbing embedding viewed in the actual corner gauge. -/
theorem affineHarmonicCornerSourceCoordinate_exists_signedSmoothOn (v : Fin (T.edges+1))
    {z : ℂ} (hz : (p,z) ∈ (C v).region) :
    let w := (A).contraction.vertex v
    let D := (W).domain w
    ∃ (V : Set (Param × ℂ)) (F : Param × ℂ → ℂ), IsOpen V ∧ (p,z) ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ y ∈ ((C v).componentDomain p).surface,
        F (p,y) = outputHalfPlaneCoordinate D (((A).gauge v).toFun y)) ∧
      ∀ (r : Param) (hr : SewingPositive r) (y : ℂ), (r,y) ∈ (C v).region →
        F (r,y) = outputHalfPlaneCoordinate D
          ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun ((C v).embed r y)) := by
  let w := (A).contraction.vertex v
  let D := (W).domain w
  have hs (r : Param) (y : ℂ) (hy : (r,y) ∈ (C v).region) : y ∈ (d (Q r) v).surface := by
    have hPhys : (Q r,y) ∈ T.normalizedCenteredPhysicalRegion hT R v := hy
    obtain ⟨hS,_⟩ := hPhys.1
    exact hS
  obtain ⟨V,F,hV,hMem,hF,hBase,hEq⟩ := T.affineBodyCornerSourceCoordinate_exists_signedSmoothOn hT q hn v (hs p z hz)
  let f (s : Param × ℂ) := (Q s.1,s.2)
  have hf : ContDiff ℝ ∞ f :=
    ((T.harmonicCompression_contDiff hT).comp contDiff_fst).prodMk contDiff_snd
  refine ⟨f ⁻¹' V,F ∘ f,hV.preimage hf.continuous,hMem,
    hF.comp hf.contDiffOn (fun _ h ↦ h),?_,?_⟩
  · intro y hy
    apply hBase
    change y ∈ (T.bodyDomains hT (Q p).2 v).surface
    rw [show (Q p).2 = p.2 from T.affineBodyCompressedParametersWith_body hT R p]
    exact hy
  intro r hr y hy
  have h := hEq (Q r) (positiveQ r hr) y (hs r y hy)
  change F (Q r,y) = outputHalfPlaneCoordinate D
    ((T.affineBodyCornerGauge hT q (Q r) hn (positiveQ r hr) w).invFun
      ((stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT (Q r) (positiveQ r hr))).invFun
        ((C v).embed r y)))
  rw [T.affineNormalizedCenteredSewingPatch_raw_inverse hT r hr v hy]
  exact h

set_option maxHeartbeats 2400000 in
/-- The finite parent mark vector extends jointly smoothly in the signed
actual harmonic chart, with the literal normalized marks at positive points. -/
theorem affineHarmonicCornerMarkVector_exists_signedSmoothOn (w : Fin ((W).edges+1)) :
    let D := (W).domain w
    ∃ (V : Set Param) (F : Param → Fin T.sewnArity → ℂ), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      ∀ (r : Param) (hr : SewingPositive r) (j : Fin T.sewnArity),
        F r j = (outputFrame D).toFun
          ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun
            (((C (0 : Fin (T.edges+1))).parentDomain r).puncture j.succ)) := by
  let D := (W).domain w
  obtain ⟨V,F,hV,hMem,hF,hEq⟩ := T.affineBodyCornerMarkVector_exists_signedSmoothOn hT q hn w
  have hQ := T.harmonicCompression_contDiff hT
  refine ⟨Q ⁻¹' V,F ∘ Q,hV.preimage hQ.continuous,hMem,hF.comp hQ.contDiffOn (fun _ h ↦ h),?_⟩
  intro r hr j
  change F (Q r) j = (outputFrame D).toFun
    ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun
      (((C (0 : Fin (T.edges+1))).parentDomain r).puncture j.succ))
  rw [hEq (Q r) (positiveQ r hr) j]
  simpa only [affineHarmonicCornerPulledCoordinate] using
    (T.affineHarmonicNormalizedCornerGauge_framed_parentMark hT p hp w r hr j).symm

/-- The gauge used by the exact signed model is the same one in the
actual normalized conformal limit of a positive parameter sequence. -/
theorem affineHarmonicNormalizedCornerGauge_conformalLimit
    (seq : ℕ → Param) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p)) :
    TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
      (fun k ↦ (C (0 : Fin (T.edges+1))).parentDomain (seq k)) (W)
      (fun w k ↦ T.affineHarmonicNormalizedCornerGauge hT p hp w (seq k) (hseq k)) := by
  have hQ := (T.harmonicCompression_contDiff hT).continuous.continuousAt.tendsto.comp hlim
  exact T.affineNormalizedBody_corner_conformalLimit hT q hn (Q ∘ seq)
    (fun k ↦ positiveQ (seq k) (hseq k)) hQ

/-- Any continuous extension of the exact positive marks takes the
actual framed cluster values at the limiting parameter. -/
theorem affineHarmonicCornerMarkVector_value_of_clusters (w : Fin ((W).edges+1))
    (F : Param → Fin T.sewnArity → ℂ) (hF : ContinuousAt F p)
    (hEq : ∀ (r : Param) (hr : SewingPositive r) (j : Fin T.sewnArity),
      F r j = (outputFrame ((W).domain w)).toFun
        ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun
          (((C (0 : Fin (T.edges+1))).parentDomain r).puncture j.succ)))
    (seq : ℕ → Param) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (π : Fin (T.sewnArity+1) → Fin (((W).arity w)+1))
    (hMark : ∀ i, Tendsto (fun k ↦ (T.affineHarmonicNormalizedCornerGauge hT p hp w (seq k) (hseq k)).invFun
      (((C (0 : Fin (T.edges+1))).parentDomain (seq k)).puncture i)) atTop
      (𝓝 (((W).domain w).puncture (π i)))) (j : Fin T.sewnArity) :
    F p j = (outputFrame ((W).domain w)).toFun (((W).domain w).puncture (π j.succ)) := by
  have ht := ((continuous_apply j).continuousAt.comp hF).tendsto.comp hlim
  have hFramed := (outputFrame_toFun_continuous ((W).domain w)).continuousAt.tendsto.comp (hMark j.succ)
  exact tendsto_nhds_unique ht (hFramed.congr fun k ↦ (hEq (seq k) (hseq k) j).symm)

end JainFirst.NativeInterface.V2.DomainTree
