module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientNativeDomain
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryFinitePhysicalCoefficients

/-! Compact original ordinary feature support and literal native
coefficient domain, independent of the separately checked Q readback. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Tag" => RetainedOrdinaryDiscTag P
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Bkg" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "Input" => NativeDiscScaledSpatialInput E
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "A[" j "]" => retainedNativeDiscAxes G φ axes εL j.1
local notation "b₀[" j "]" => ordinaryDiscFaceCore j.2.2.2 0 (one_pos : (0:ℝ)<1)

/-- True Gram-open physical domain at the fixed original midpoint. -/
def ordinaryFixedPhysicalDomain (j : Tag) : Set Input :=
  nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (b₀[j])

/-- A true smooth physical coefficient window for the original
ordinary feature stream of this tag, with one stated Γ inclusion. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_finite_physical_coefficient_window
    (W : RetainedJointOriginalDiscW P δ) (A : RetainedOrdinaryUniformFramePacket W)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ A.radius) (j : Tag) :
    ∃ R : ActualFiniteFaceCoefficientWindow r (ordinaryFixedPhysicalPrincipal j)
        (ordinaryFixedPhysicalZeroth j),
      R.openBackground ×ˢ ball (0:Fibre) r ⊆ ordinaryFixedPhysicalDomain j ∧
      ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        MapsTo (ordinaryActualScaledBackground W j node ε hε) Floer.closedStrip R.compactBackground := by
  let Ω' : Set Input := nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (b₀[j])
  have hΩ : IsOpen Ω' := by
    change IsOpen ((fun q : Input ↦ (q.1.1.1,q.2)) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (b₀[j]))
    exact (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (b₀[j])).preimage
      (continuous_fst.fst.fst.prodMk continuous_snd)
  let K : Set Input := (@Sigma.mk Tag (fun _ : Tag ↦ Input) j) ⁻¹' A.support
  have hK : IsCompact K := isCompact_constantSigma_feature_fibre A.support_compact j
  have hKΩ : K ⊆ Ω' := (A.support_readback j 0 1 one_pos le_rfl).1
  let S : Set Bkg := {b | ∀ v ∈ closedBall (0:Fibre) r, (b,v) ∈ K}
  have hS : S ×ˢ closedBall (0:Fibre) r ⊆ K :=
    fun p hp ↦ hp.1 p.2 hp.2
  have hUses (node ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      MapsTo (ordinaryActualScaledBackground W j node ε hε) Floer.closedStrip S := by
    intro z hz v hv
    exact (A.support_readback j node ε hε hε₁).2 z hz v ((mem_closedBall_zero_iff.1 hv).trans hle)
  have hG : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalPrincipal j) Ω' :=
    contDiffOn_nativeDiscScaledSpatialPrincipal G φ (A[j]) (b₀[j]) (P.data j.1).complexStructure
  have hZ : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalZeroth j) Ω' :=
    contDiffOn_nativeDiscScaledSpatialZeroth G φ (A[j]) (b₀[j]) (P.data j.1).complexStructure
  obtain ⟨R,hR,hDom⟩ := exists_actualFiniteFaceCoefficientWindow_in_native_domain
    (S := S) (K := K) (Ω := Ω') hr.le hK hΩ hKΩ hS
    (ordinaryFixedPhysicalPrincipal j) (ordinaryFixedPhysicalZeroth j) hG hZ
  exact ⟨R,hDom,fun node ε hε hε₁ z hz ↦ hR (hUses node ε hε hε₁ hz)⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_finite_physical_coefficient_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_finite_physical_coefficient_window

end JainFirst.Unconditional.DiscNonlinear
