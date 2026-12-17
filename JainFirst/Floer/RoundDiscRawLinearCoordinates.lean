module

public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.NativeInterface.V2.Decorated

/-!
# Transport of the actual compact-disc completion through real coordinates

A constant real-linear equivalence acts on the value and the two Cartesian
raw derivative slots, preserves the literal smooth boundary core, and
extends to the exact completed spaces. This is the coordinate transport
needed to pass from the affine complex disc proof to the physical
Euclidean tangent model of the round ambient manifold.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2450000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "Raw(" X ")" => Lp (X × X × X) p μ
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

/-- The actual native compact-disc completion for any real tangent model. -/
abbrev RealCompactDiscW1p (planes : ℂ → Submodule ℝ E) :=
  SurfaceW1p compactDiscNorm Floer.closedDisc Floer.openDisc
    (fun _ : Unit ↦ Floer.discBoundary) (fun _ ↦ planes) p

/-- Apply the exact real coordinate change to each of the three raw slots. -/
def compactDiscRawSlotMap (L : E →L[ℝ] F) : (E × E × E) →L[ℝ] F × F × F :=
  L.prodMap (L.prodMap L)

/-- Apply the three-slot linear change in the original Lp jet norm. -/
def compactDiscRawSlotMapLp (L : E →L[ℝ] F) : Raw(E) →L[ℝ] Raw(F) :=
  (compactDiscRawSlotMap L).compLpL p μ

theorem compactDiscRawSlotMapLp_ae (L : E →L[ℝ] F) (x : Raw(E)) :
    compactDiscRawSlotMapLp L x =ᵐ[μ] fun z ↦ compactDiscRawSlotMap L (x z) :=
  (compactDiscRawSlotMap L).coeFn_compLpL x

private theorem roundDiscClosed_uniqueDiffOn : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

/-- The literal classical raw jet commutes with the constant coordinate change. -/
theorem compactDiscRawSlotMap_jet (L : E →L[ℝ] F) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) {z : ℂ} (hz : z ∈ closedDisc) :
    compactDiscRawSlotMap L (jet ξ z) = jet (L ∘ ξ) z := by
  have hd : fderivWithin ℝ (L ∘ ξ) closedDisc z =
      L.comp (fderivWithin ℝ ξ closedDisc z) :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hξ.differentiableOn (by simp)) z hz).hasFDerivWithinAt).fderivWithin
        (roundDiscClosed_uniqueDiffOn z hz)
  simp only [surfaceJet, compactDiscNorm, one_smul, compactDiscRawSlotMap, hd]
  rfl

/-- Constant coordinates carry the represented literal raw jets to the same
classical representatives in the changed model. -/
theorem compactDiscRawSlotMapLp_represented (L : E →L[ℝ] F) (x : Raw(E)) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hx : (x : ℂ → E × E × E) =ᵐ[μ] jet ξ) :
    compactDiscRawSlotMapLp L x =ᵐ[μ] jet (L ∘ ξ) := by
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [compactDiscRawSlotMapLp_ae L x, hx, hz] with z h₁ h₂ hzd
  rw [h₁, h₂]
  exact compactDiscRawSlotMap_jet L hξ (ball_subset_closedBall hzd)

/-- Linear coordinate transport preserves the whole literal completed
boundary carrier, not only its formal generating smooth fields. -/
def realCompactDiscJetMapL (L : E →L[ℝ] F) {planes : ℂ → Submodule ℝ E} {planes' : ℂ → Submodule ℝ F}
    (hL : ∀ z ∈ discBoundary, ∀ v ∈ planes z, L v ∈ planes' z) :
    RealCompactDiscW1p (p := p) planes →L[ℝ] RealCompactDiscW1p (p := p) planes' := by
  let A := compactDiscRawSlotMapLp (p := p) L
  let B := (RealCompactDiscW1p (p := p) planes').comap A.toLinearMap
  have hB : IsClosed (B : Set (Raw(E))) := (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  have hle : RealCompactDiscW1p (p := p) planes ≤ B := by
    unfold RealCompactDiscW1p SurfaceW1p
    apply Submodule.topologicalClosure_minimal _ _ hB
    apply Submodule.span_le.2
    rintro x ⟨ξ, hξ, hSupp, hBoundary, hx⟩
    change A x ∈ RealCompactDiscW1p (p := p) planes'
    apply subset_closure
    apply Submodule.subset_span
    exact ⟨L ∘ ξ, L.contDiff.comp_contDiffOn hξ, hSupp.comp_left L.map_zero,
      (fun a z hz ↦ hL z hz (ξ z) (hBoundary a z hz)), compactDiscRawSlotMapLp_represented L x hξ hx⟩
  exact (A.comp (RealCompactDiscW1p (p := p) planes).subtypeL).codRestrict _ (fun x ↦ hle x.property)

theorem realCompactDiscJetMapL_val (L : E →L[ℝ] F)
    {planes : ℂ → Submodule ℝ E} {planes' : ℂ → Submodule ℝ F}
    (hL : ∀ z ∈ discBoundary, ∀ v ∈ planes z, L v ∈ planes' z)
    (x : RealCompactDiscW1p (p := p) planes) :
    (realCompactDiscJetMapL L hL x).val = compactDiscRawSlotMapLp L x.val := by
  rfl

private theorem compactDiscRawSlotMapLp_symm_left (L : E ≃L[ℝ] F) (x : Raw(E)) :
    compactDiscRawSlotMapLp L.symm.toContinuousLinearMap
      (compactDiscRawSlotMapLp L.toContinuousLinearMap x) = x := by
  apply Lp.ext
  filter_upwards [compactDiscRawSlotMapLp_ae L.symm.toContinuousLinearMap
      (compactDiscRawSlotMapLp L.toContinuousLinearMap x),
      compactDiscRawSlotMapLp_ae L.toContinuousLinearMap x] with z h₁ h₂
  rw [h₁, h₂]
  rcases x z with ⟨a, b, c⟩
  simp [compactDiscRawSlotMap]

/-- The actual raw coordinate equivalence of the two literal native disc
completions with corresponding boundary conditions. -/
def realCompactDiscJetEquiv (L : E ≃L[ℝ] F)
    {planes : ℂ → Submodule ℝ E} {planes' : ℂ → Submodule ℝ F}
    (hL : ∀ z ∈ discBoundary, ∀ v, L v ∈ planes' z ↔ v ∈ planes z) :
    RealCompactDiscW1p (p := p) planes ≃L[ℝ] RealCompactDiscW1p (p := p) planes' :=
  ContinuousLinearEquiv.equivOfInverse
    (realCompactDiscJetMapL L.toContinuousLinearMap fun z hz v hv ↦ (hL z hz v).2 hv)
    (realCompactDiscJetMapL L.symm.toContinuousLinearMap fun z hz v hv ↦
      (hL z hz (L.symm v)).1 (by rwa [L.apply_symm_apply]))
    (fun x ↦ Subtype.ext (compactDiscRawSlotMapLp_symm_left L x.val))
    (fun x ↦ Subtype.ext (compactDiscRawSlotMapLp_symm_left L.symm x.val))

theorem realCompactDiscJetEquiv_val (L : E ≃L[ℝ] F)
    {planes : ℂ → Submodule ℝ E} {planes' : ℂ → Submodule ℝ F}
    (hL : ∀ z ∈ discBoundary, ∀ v, L v ∈ planes' z ↔ v ∈ planes z)
    (x : RealCompactDiscW1p (p := p) planes) :
    (realCompactDiscJetEquiv L hL x).val = compactDiscRawSlotMapLp L.toContinuousLinearMap x.val := by
  rfl

end JainFirst.NativeInterface.V2
