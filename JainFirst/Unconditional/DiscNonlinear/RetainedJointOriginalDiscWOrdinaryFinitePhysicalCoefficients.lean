module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientWindow
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformFramePacket
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredFinite
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficients
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryMidpointCoefficients

/-! The actual ordinary coefficient row on the compact support of the
same selected W. Coefficient functions are held fixed at the same
physical midpoint, not functions of a replacement solution family. -/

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

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- Fixed principal coefficient for the original ordinary face. -/
def ordinaryFixedPhysicalPrincipal (j : Tag) : Input → Fibre →L[ℝ] Fibre :=
  nativeDiscScaledSpatialPrincipal G φ (A[j]) (b₀[j]) (P.data j.1).complexStructure

/-- The same fixed coefficient includes the original scaled Hamiltonian. -/
def ordinaryFixedPhysicalZeroth (j : Tag) : Input → Fibre :=
  nativeDiscScaledSpatialZeroth G φ (A[j]) (b₀[j]) (P.data j.1).complexStructure

def ordinaryActualScaledBackground (W : RetainedJointOriginalDiscW P δ) (j : Tag)
    (node ε : ℝ) (hε : 0 < ε) (z : Point) : Bkg :=
  let m := ordinaryDiscFaceCore j.2.2.2 node hε
  let T := ((W.ordinary j.1).frames j.2).transport node ε hε
  let p := mixedStageCompatibleCoreSpatialJetAt G (A[j]) m T z
  let a := faceSourceFactor j.2.2.1 node ε z
  ((p.1,(a • p.2.1,a • p.2.2)),a)

/-- Smooth fixed physical coefficients and their literal identity on
the entire measured region of every original node and small scale. -/
structure OrdinaryFinitePhysicalCoefficientRow (W : RetainedJointOriginalDiscW P δ)
    (j : Tag) (r : ℝ) where
  window : ActualFiniteFaceCoefficientWindow r (ordinaryFixedPhysicalPrincipal j)
    (ordinaryFixedPhysicalZeroth j)
  readback : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    let β := ordinaryActualScaledBackground W j node ε hε
    MapsTo β Floer.closedStrip window.compactBackground ∧
    ∀ b ∈ Q.region, (Q.equation b : Point → Fibre) =ᵐ[faceConformalMeasure j.2.2.1 node ε] fun z ↦
      (Q.measuredJets b z).2.1 +
        ordinaryFixedPhysicalPrincipal j (β z,Q.readValue b z) (Q.measuredJets b z).2.2 +
        Real.exp (δ * |z.1|) • ordinaryFixedPhysicalZeroth j (β z,Q.readValue b z)

theorem RetainedJointOriginalDiscW.exists_ordinary_finite_physical_coefficient_row
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hW : W.PhysicalDomains) (A : RetainedOrdinaryUniformFramePacket W)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ A.radius) (j : Tag) :
    Nonempty (OrdinaryFinitePhysicalCoefficientRow W j r) := by
  let Ω' : Set Input := nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (b₀[j])
  have hΩ : IsOpen Ω' := by
    apply (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (b₀[j])).preimage
    unfold nativeDiscScaledSpatialPrimary
    fun_prop
  let K : Set Input := (@Sigma.mk Tag (fun _ : Tag ↦ Input) j) ⁻¹' A.support
  have hK : IsCompact K := isCompact_constantSigma_feature_fibre A.support_compact j
  have hKΩ : K ⊆ Ω' := (A.support_readback j 0 1 one_pos le_rfl).1
  let S : Set Bkg := {p | ∃ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 ∧
    ∃ z ∈ Floer.closedStrip, p = ordinaryActualScaledBackground W j node ε hε z}
  have hS : S ×ˢ closedBall (0:Fibre) r ⊆ K := by
    rintro ⟨p,v⟩ ⟨⟨node,ε,hε,hε₁,z,hz,rfl⟩,hv⟩
    exact (A.support_readback j node ε hε hε₁).2 z hz v ((mem_closedBall_zero_iff.1 hv).trans hle)
  have hG : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalPrincipal j) Ω' :=
    contDiffOn_nativeDiscScaledSpatialPrincipal G φ (A[j]) (b₀[j]) (P.data j.1).complexStructure
  have hZ : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalZeroth j) Ω' :=
    contDiffOn_nativeDiscScaledSpatialZeroth G φ (A[j]) (b₀[j]) (P.data j.1).complexStructure
  obtain ⟨R,hR⟩ := exists_actualFiniteFaceCoefficientWindow_of_compact_input hr.le hK hΩ hKΩ hS
    (ordinaryFixedPhysicalPrincipal j) (ordinaryFixedPhysicalZeroth j) hG hZ
  refine ⟨⟨R,?_⟩⟩
  intro node ε hε hε₁
  dsimp only
  refine ⟨fun z hz ↦ hR ⟨node,ε,hε,hε₁,z,hz,rfl⟩,?_⟩
  intro b hb
  let m := ordinaryDiscFaceCore j.2.2.2 node hε
  have hH := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hm : m.straightened (A[j]) o = (b₀[j]).straightened (A[j]) o :=
    (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hH node hε).trans
      (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hH 0 one_pos).symm
  obtain ⟨heG,heZ⟩ := nativeDiscScaledSpatialCoefficients_eq_of_midpoint
    G φ (A[j]) m (b₀[j]) (P.data j.1).complexStructure hm
  have hEq := ordinaryMeasured_equation_ae_scaled_finiteCoefficients W j.1 j.2 node ε hε hw hW hb
  filter_upwards [hEq] with z hz
  rw [heG,heZ] at hz
  exact hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_finite_physical_coefficient_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_finite_physical_coefficient_row

end JainFirst.Unconditional.DiscNonlinear
