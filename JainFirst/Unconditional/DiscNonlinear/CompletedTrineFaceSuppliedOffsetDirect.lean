module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSuppliedSpatialOffset

/-! Direct weighted centre target on the actual supplied local-S
tube. Its physical residual is zero outside the true insertion band;
indeed the original map is the full stationary chord there. -/
@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface NativeInterface.V2 Pairwise.TrineAmbient
open NativeDiscFacePreglue Pairwise.NativeBaseStage
open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Y" => StripLp (E := E₃) 4

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (NativeDiscFacePreglue.sideBrane globalTrine globalEquators upper) → ℤ}

variable (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
local notation "f" => preglue b node hε
local notation "Dₚ" => F.data a
local notation "Fₚ" => trineSpatialResidualZeroth f Dₚ

variable {b node hε} {δ : ℝ}

variable (b node hε) in
/-- The actual supplied S admits a weighted original centre value, with
no other section being constructed or used. -/
theorem exists_trine_supplied_face_weighted_offset
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes f T (preglue_edges b node hε)))
    (hMap : S.map 0 = f)
    (background : Point →ᵇ Jets) (U : Set Jets)
    (hBg : background ∈ boundedCompositionDomain U)
    (hF : ContDiffOn ℝ ∞ Fₚ (U ×ˢ ball 0 S.radius))
    (hCoe : ∀ z ∈ Floer.openStrip, Fₚ (background z,0) = S.pairZerothResidualInFrame Dₚ z 0) :
    ∃ e : Y, (e : Point → E₃) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • Fₚ (background z,0) := by
  let K : Set Point := Icc (node - 1 / 4) (node + 1 / 4) ×ˢ Icc 0 1
  refine exists_supplied_spatial_weighted_centre_offset Dₚ S background U hBg Fₚ hF hCoe K
    (isCompact_Icc.prod isCompact_Icc) ?_
  intro z hz hzK
  rw [hMap]
  have hFar : 1 / 4 < |z.1-node| := by
    by_contra! hn
    have hA := abs_le.1 hn
    exact hzK ⟨⟨by linarith [hA.1], by linarith [hA.2]⟩, Ioo_subset_Icc_self hz⟩
  apply disc_face_stripResidual_eq_zero_of_stationary_germ Dₚ x f hz
  have hOpen : openStrip ∈ 𝓝 z :=
    (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Point → ℝ))).mem_nhds hz
  have hc : Continuous (fun w : Point ↦ |w.1 - node|) :=
    (continuous_fst.sub continuous_const).abs
  filter_upwards [hOpen, continuousAt_const.eventually_lt hc.continuousAt hFar] with w hw hW
  change stripMap f w = x.val (chordParameter w.2)
  unfold preglue
  exact fibrePreglue_eq_chord_of_far (A := F.data a) (x := x) (upper := upper)
    isSymplectic_trineProductForm.isNondegenerate b node hε (Ioo_subset_Icc_self hw) hW.le

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_trine_supplied_face_weighted_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_trine_supplied_face_weighted_offset
