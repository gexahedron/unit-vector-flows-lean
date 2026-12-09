module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeightedWeakCR
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeZeroGeometry
import all JainFirst.Pairwise.TrineArcLabels

/-! Bootstrap an arbitrary completed local-S zero on its literal off-shell
native tube. The real Hamiltonian correction, actual paired frame, and
both actual branes are retained. No Newton inverse is used here. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.NativePairedCompletedZero JainFirst.Pairwise.NativeRestoredGluing
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Pt).restrict Floer.openStrip)

local instance (side : Bool) :
    IsManifold (trineArcBrane side).model ∞ (trineArcBrane side).carrier :=
  trineArcBrane_isManifold side
local instance (side : Bool) : (trineArcBrane side).model.Boundaryless :=
  trineArcBrane_boundaryless side

variable {D : StripData trineProductForm} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E₃}

/-- A property of the literal tube, quantified over its genuine weak
solutions with the two physical boundary conditions. Stating it this
way makes dependent transport across identical plane fields lossless. -/
def NativeTrineTubeZeroRegularity
    (D : StripData trineProductForm)
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) : Prop :=
  ∀ u : StripW1p δ planes 4, u ∈ S.region →
    (∀ᵐ z ∂ν, (u.val z).2.1 +
      S.pairPrincipalInFrame D z (S.fullBoundedValue u z) (u.val z).2.2 +
      Real.exp (δ*|z.1|) • S.pairZerothResidualInFrame D z (S.fullBoundedValue u z) = 0) →
    (∀ side s, stripMap (S.map u) (s,if side then 1 else 0) ∈ (trineArcBrane side).support) →
    ContDiffOn ℝ ∞ (S.fullBoundedValue u : Pt → E₃) Floer.closedStrip ∧
    ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap (S.map u)) Floer.closedStrip ∧
    (u.val : Pt → E₃ × E₃ × E₃) =ᵐ[ν] stripJet δ (S.fullBoundedValue u : Pt → E₃) ∧
    u ∈ S.core ∧ (∀ z ∈ Floer.openStrip, stripResidual D (S.map u) z = 0)

theorem NativeTrineTubeZeroRegularity.of_heq
    {planes' : Bool → ℝ → Submodule ℝ E₃}
    {S : SpatialStripTube I₃ (M := TrineProduct) δ planes}
    {R : SpatialStripTube I₃ (M := TrineProduct) δ planes'}
    (hPlanes : planes = planes') (h : HEq S R) (hR : NativeTrineTubeZeroRegularity D R) :
    NativeTrineTubeZeroRegularity D S := by
  subst planes'
  rw [eq_of_heq h]
  exact hR

/-- Apply the existing physical paired-zero regularity theorem to
the same native off-shell preglue, not to a stationary replacement. -/
theorem trine_face_native_tube_zero_regular
    (f : C(ChordInterval × ChordInterval,TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (hf : ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap f) Floer.closedStrip)
    {edge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes f T edge))
    (hTube : S.compactTube = trineSpatialCompactTube f T)
    (hδ : 0 ≤ δ) :
    NativeTrineTubeZeroRegularity D S := by
  intro u hu hPairZero hTrace
  let β := trineSpatialResidualJetAt f T
  let J (z : Pt) (v : E₃) := trineSpatialResidualPrincipal f D (β z,v)
  let Z (z : Pt) (v : E₃) := trineSpatialResidualZeroth f D (β z,v)
  obtain ⟨hJ,hZ,hCoe⟩ := trine_face_native_pair_geometry (D := D) f T S hTube hf
  have hsmall : ‖S.fullBoundedValue u‖ < S.radius := by
    have h := hu
    rw [S.region_eq_fullBoundedValue_preimage, mem_preimage, mem_ball_zero_iff] at h
    exact h
  have hZero : ∀ᵐ z ∂ν, (u.val z).2.1 +
      J z (S.fullBoundedValue u z) (u.val z).2.2 +
      Real.exp (δ*|z.1|) • Z z (S.fullBoundedValue u z) = 0 := by
    filter_upwards [hPairZero,Floer.openStrip_ae] with z hz hzOpen
    have hv : S.fullBoundedValue u z ∈ ball 0 S.radius := by
      rw [S.fullBoundedValue_apply]
      exact S.value_ball hu _
    obtain ⟨h₁,h₂⟩ := hCoe z hzOpen (S.fullBoundedValue u z) hv
    change J z (S.fullBoundedValue u z) = _ at h₁
    change Z z (S.fullBoundedValue u z) = _ at h₂
    rwa [h₁,h₂]
  have hWeak := S.isWeakCauchyRiemannOn_of_weighted_pair_zero hδ J Z u hZero
  have hσ := SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm
  have hTrace' (side : Bool) (s : ℝ) :
      stripMap (S.map u) (s,if side then 1 else 0) ∈ range (boundaryEmbedding side) := by
    rw [boundaryEmbedding_range, ← trineArcBrane_support side]
    exact hTrace side s
  exact completedWeakZero_regular
    (I₀ := (trineArcBrane false).model) (N₀ := (trineArcBrane false).carrier)
    (I₁ := (trineArcBrane true).model) (N₁ := (trineArcBrane true).carrier)
    (ambientGeometry D) S hσ (boundaryEmbedding false) (boundaryEmbedding true)
    (boundaryEmbedding_lagrangian false) (boundaryEmbedding_lagrangian true)
    (boundary_half_dimension false) (boundary_half_dimension true)
    J Z S.radius S.radius_pos le_rfl hJ hZ hCoe hδ u hu hsmall hWeak
    (hTrace' false) (hTrace' true) (trine_face_native_physicalReadout (D := D) f T S hTube hf u hu)

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_tube_zero_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_tube_zero_regular
