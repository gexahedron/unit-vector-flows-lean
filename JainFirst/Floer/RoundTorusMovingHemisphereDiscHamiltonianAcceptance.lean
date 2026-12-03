module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscHamiltonianBounds
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionAcceptance
public import JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
public import JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscPotential
import all JainFirst.Native.BlockF2Branes

/-! The exact lower hemisphere endpoint charts on one prescribed image.
Postcompose the physical tube and the embedded brane, reverse the real
physical differential in the frame, and keep the original normalized
Sobolev state, source jets, and the literal intrinsic marked readout. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 165000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "X" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Lₚ" => cliffordTorus (Fin 3)
local notation "Br" => lowerBrane (0 : ℝ)
local notation "J" => potentialProductStructure (Fin 3)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- The actual map on integral relative homology, not a renaming of a basis. -/
@[expose] def roundTorusMovingHemisphereDiscHamiltonianClass
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (α : DiscClass Lₚ) : DiscClass ((φ : X → X) '' Lₚ) :=
  roundDiscHamiltonianTransportClass φ (roundDiscHamiltonianTransport_image_mem φ Lₚ) α

private theorem openDisc_ae : ∀ᵐ z ∂μ, z ∈ openDisc := by
  unfold surfaceMeasure
  exact ae_restrict_mem isOpen_ball.measurableSet

private theorem contMDiff_lowerEmbedding : ContMDiff (Br).model Iπ ∞ (Br).embedding :=
  contMDiff_lowerParam 0

/-- Move a checked lower classwise chart to the very prescribed image and
compute all its geometric clauses there. Only the already established original
classwise predicate is read as input; no target data or estimates are assumed. -/
theorem roundTorusMovingHemisphereDiscHamiltonianTransport_classwiseAtImage
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (p : Lₚ) {α : DiscClass Lₚ}
    (hSource₀ : DiscEndpointClasswiseAcceptance (L := Lₚ) Br J α p (q : ℝ≥0∞)) :
    DiscEndpointClasswiseAcceptance (L := (φ : X → X) '' Lₚ)
      (roundDiscHamiltonianTransportBrane φ Br) (roundDiscHamiltonianPushACS φ J)
      (roundTorusMovingHemisphereDiscHamiltonianClass φ α)
      (roundDiscHamiltonianTransportPoint φ p) (q : ℝ≥0∞) := by
  let L' := (φ : X → X) '' Lₚ
  let J' := roundDiscHamiltonianPushACS φ J
  let Br' := roundDiscHamiltonianTransportBrane φ Br
  let p' := roundDiscHamiltonianTransportPoint φ p
  let hmem : ∀ x : X, x ∈ Lₚ ↔ φ x ∈ L' := roundDiscHamiltonianTransport_image_mem φ Lₚ
  let β := α
  let β' : DiscClass L' := roundTorusMovingHemisphereDiscHamiltonianClass φ β
  have hβ : roundDiscHamiltonianTransportClass φ hmem β = β' := rfl
  have hJ : J = SmoothAlmostComplexStructure.pullback φ J' := roundDiscHamiltonianPushACS_pullback φ J
  let H : DiscModuli J 1 β ≃ₜ DiscModuli J' 1 β' :=
    roundDiscHamiltonianTransportMarkedHomeomorph φ hmem hJ hβ
  obtain ⟨hSupport, hExponent, hSource⟩ := hSource₀
  have hSupport' : Br'.support = L' :=
    (roundDiscHamiltonianTransportBrane_support φ Br).trans (congrArg (Set.image (φ : X → X)) hSupport)
  refine ⟨hSupport', hExponent, ?_⟩
  intro v
  let w := H.symm v.val
  have hw : DiscModuli.eval 0 w = p := by
    apply Subtype.ext
    apply φ.injective
    have he := roundDiscHamiltonianTransportMarkedHomeomorph_eval φ hmem hJ hβ (0 : Fin 1) w
    change (DiscModuli.eval 0 (H w)).val = φ (DiscModuli.eval 0 w).val at he
    rw [show H w = v.val from H.apply_symm_apply v.val] at he
    exact he.symm.trans (congrArg Subtype.val v.property)
  obtain ⟨u, hClass, hMark, P, U, core, m, b, f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap, hSmooth, hFZero, hTube, hPhys, hPlane, hVar, hBounds, hOrbit₀, hOrbit₁, hSlice₀,
    hSlice₁, hQ, hE⟩ := hSource ⟨w, hw⟩
  let u' : MarkedDisc J' 1 β' := roundDiscHamiltonianTransportMarked φ hmem hJ hβ u
  let m' := fun x z ↦ φ (m x z)
  let b' := fun x z ↦ roundDiscHamiltonianTransport_frame φ (b x z)
  have hClass' : (Quotient.mk _ u' : DiscModuli J' 1 β') = v.val :=
    (roundDiscHamiltonianTransportMarkedHomeomorph_mk φ hmem hJ hβ u).symm.trans
      ((congrArg H hClass).trans (H.apply_symm_apply v.val))
  have hMap' : m' 0 = u'.map.val.toFun := funext fun z ↦ congrArg φ (congrFun hMap z)
  have hClosed : ∀ᵐ z ∂μ, z ∈ closedDisc := openDisc_ae.mono fun _ hz ↦ ball_subset_closedBall hz
  have hTube' := roundDiscHamiltonianTransport_tube φ hTube
  refine ⟨u', hClass', hMark, P, U, core, m', b', f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap', hSmooth, hFZero, hTube', ?_, ?_, ?_, ?_, ?_, ?_, hSlice₀, hSlice₁, ?_, ?_⟩
  · intro x hx
    refine ⟨φ.contMDiff.comp_contMDiffOn (hPhys x hx).1, ?_⟩
    filter_upwards [(hPhys x hx).2, openDisc_ae] with z hz hzo
    exact hz.trans (roundDiscHamiltonianTransport_physicalResidual φ J (hPhys x hx).1 hzo (b x z)).symm
  · intro x hx z hz v'
    let R := φ.mfderivToContinuousLinearEquiv (by simp) (m x z)
    let w₀ := R.symm v'
    have hV : mfderiv Iπ Iπ φ (m x z) w₀ = v' := by
      rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact R.apply_symm_apply v'
    change roundDiscHamiltonianTransport_frame φ (b x z) v' ∈ P z ↔
      BraneData.TangentAt Br' (φ (m x z)) v'
    rw [← hV, roundDiscHamiltonianTransport_frame_read,
      roundDiscHamiltonianTransportBrane_tangentAt φ Br contMDiff_lowerEmbedding]
    exact hPlane x hx z hz w₀
  · intro x hx ξ v' hξ hv' z hz
    let ℓ (t : ℝ) := m (x + t • v') z
    have hℓ : ℓ 0 = m x z := by simp [ℓ]
    exact roundDiscHamiltonianTransport_variation_at_base (f := ℓ) φ hℓ (b x z) (ξ z)
      (hVar x hx ξ v' hξ hv' z hz)
  · obtain ⟨C, hC, hB⟩ := hBounds
    obtain ⟨K, hK, hKbind⟩ := exists_roundTorusMovingHemisphereDiscHamiltonianFrame_bounds φ
    exact ⟨C * K, mul_pos hC hK, fun x hx z hz ↦ hKbind (m x z) (b x z) C hC (hB x hx z hz)⟩
  · have hJ₀ := roundDiscHamiltonianTransport_sourceJet φ (hPhys 0 hZero).1 (b 0)
      (fun z ↦ (tangentSpaceCastModel Iℂ z).symm (1 - z ^ 2))
    filter_upwards [hOrbit₀, hClosed] with z h hz
    exact h.trans (hJ₀ hz).symm
  · have hJ₁ := roundDiscHamiltonianTransport_sourceJet φ (hPhys 0 hZero).1 (b 0)
      (fun z ↦ (tangentSpaceCastModel Iℂ z).symm (Complex.I * (1 - z) ^ 2))
    filter_upwards [hOrbit₁, hClosed] with z h hz
    exact h.trans (hJ₁ hz).symm
  · obtain ⟨Q, hQsrc, huQ, hQread⟩ := hQ
    let Q' := roundDiscHamiltonianTransportMarkedChart φ hmem hJ hβ Q
    have hs : Q'.source = Q.source := roundDiscHamiltonianTransportMarkedChart_source φ hmem hJ hβ Q
    let x := Q.symm (Quotient.mk _ u)
    have hx : x ∈ Q'.source := (Set.ext_iff.1 hs x).2 (Q.map_target huQ)
    have ht := Q'.map_source hx
    have hx' : Q' x = Quotient.mk _ u' := by
      change H (Q x) = _
      rw [Q.right_inv huQ, roundDiscHamiltonianTransportMarkedHomeomorph_mk]
    rw [hx'] at ht
    refine ⟨Q', hs.trans hQsrc, ht, ?_⟩
    intro x' hx' hzero
    obtain ⟨v₀, hm₀, he₀, hc₀⟩ := hQread x' hx' hzero
    obtain ⟨v₁, hm₁, hc₁, he₁⟩ := roundDiscHamiltonianTransportMarkedChart_apply
      φ hmem hJ hβ Q v₀ (congrArg Subtype.val hm₀) hc₀ he₀
    exact ⟨v₁, Subtype.ext hm₁, he₁, hc₁⟩
  · obtain ⟨y, eval, hy, hRead, hOperators⟩ := hE
    refine ⟨y, eval, congrArg φ hy, ?_, hOperators⟩
    intro x hx
    obtain ⟨z, hz, hsrc, hv⟩ := hRead x hx
    exact ⟨z, congrArg φ hz, hsrc, hv⟩

/-- Each of the six checked original hemisphere classes has the exact
physical endpoint chart at every actual point on the same prescribed image. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_hamiltonianHemisphere (hq : 2 < q)
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (k : Fin 3 × Bool) (p : (φ : X → X) '' Lₚ) :
    DiscEndpointClasswiseAcceptance (L := (φ : X → X) '' Lₚ)
      (roundDiscHamiltonianTransportBrane φ Br) (roundDiscHamiltonianPushACS φ J)
      (roundTorusMovingHemisphereDiscHamiltonianClass φ (Torus.hemisphere k)) p (q : ℝ≥0∞) := by
  obtain ⟨x, hx, he⟩ := p.property
  let p₀ : Lₚ := ⟨x, hx⟩
  have hp : roundDiscHamiltonianTransportPoint φ p₀ = p := Subtype.ext he
  rw [← hp]
  exact roundTorusMovingHemisphereDiscHamiltonianTransport_classwiseAtImage φ p₀
    (roundTorusMovingHemisphereDiscEndpointAcceptance_hemisphere hq k p₀)

end JainFirst.NativeInterface.V2
