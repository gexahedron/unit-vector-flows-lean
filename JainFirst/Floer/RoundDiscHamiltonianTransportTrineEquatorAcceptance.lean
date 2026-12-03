module

public import JainFirst.Floer.RoundDiscHamiltonianTransportRoundBounds
public import JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
public import JainFirst.Floer.RoundDiscHamiltonianTransportChart
public import JainFirst.Floer.RoundDiscProductTrineEquatorAcceptance
import all JainFirst.Floer.RoundDiscHamiltonianTransportRoundBounds
import all JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.RoundDiscProductTrineEquatorAcceptance
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscPotential

/-! The exact fixed moving-trine × genuine zero-equator class satisfies
the literal endpoint clauses on the prescribed Hamiltonian image, with
pushforward complex structure and the original source and intrinsic charts. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 160000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "T" => (RoundTrineAmbientModel × EuclideanSpace ℝ (Fin 2))
local notation "M" => (TrineProduct × UnitSphere)
local notation "I" => triangleModel.prod (𝓡 2)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Lₚ" => Set.prod triangle roundDiscSphereEquator
local notation "Br" => roundTrineEquatorEndpointBrane
local notation "J" => discProductStructure triangleProductStructure TiltedTorus.sphereStructure
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "B(" i "," a ")" =>
  roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)

private theorem openDisc_ae : ∀ᵐ z ∂μ, z ∈ openDisc := by
  unfold surfaceMeasure
  exact ae_restrict_mem isOpen_ball.measurableSet

/-- Acceptance of the specified integral class at the prescribed Hamiltonian
image point. No target frame bounds, identification with another ACS,
regularity, evaluation, or quotient assumptions are supplied. -/
theorem roundTrineEquatorEndpointAcceptance_hamiltonianAtImage (hq : 2 < q)
    (i : Fin 3) (a : Circle) (φ : M ≃ₘ⟮I, I⟯ M) (p : Lₚ) :
    DiscEndpointClasswiseAcceptance (L := (φ : M → M) '' Lₚ)
      (roundDiscHamiltonianTransportBrane φ Br) (roundDiscHamiltonianPushACS φ J)
      (roundDiscHamiltonianTransportClass φ (roundDiscHamiltonianTransport_image_mem φ Lₚ) B(i,a))
      (roundDiscHamiltonianTransportPoint φ p) (q : ℝ≥0∞) := by
  let L' := (φ : M → M) '' Lₚ
  let J' := roundDiscHamiltonianPushACS φ J
  let Br' := roundDiscHamiltonianTransportBrane φ Br
  let p' := roundDiscHamiltonianTransportPoint φ p
  let hmem : ∀ x : M, x ∈ Lₚ ↔ φ x ∈ L' := roundDiscHamiltonianTransport_image_mem φ Lₚ
  let β := B(i,a)
  let β' : DiscClass L' := roundDiscHamiltonianTransportClass φ hmem β
  have hβ : roundDiscHamiltonianTransportClass φ hmem β = β' := rfl
  have hJ : J = SmoothAlmostComplexStructure.pullback φ J' := roundDiscHamiltonianPushACS_pullback φ J
  let H : DiscModuli J 1 β ≃ₜ DiscModuli J' 1 β' :=
    roundDiscHamiltonianTransportMarkedHomeomorph φ hmem hJ hβ
  obtain ⟨hSupport, hExponent, hSource⟩ := roundTrineEquatorEndpointAcceptance hq i a p
  have hSupport' : Br'.support = L' :=
    (roundDiscHamiltonianTransportBrane_support φ Br).trans (congrArg (Set.image (φ : M → M)) hSupport)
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
    have hV : mfderiv I I φ (m x z) w₀ = v' := by
      rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact R.apply_symm_apply v'
    change roundDiscHamiltonianTransport_frame φ (b x z) v' ∈ P z ↔
      BraneData.TangentAt Br' (φ (m x z)) v'
    rw [← hV, roundDiscHamiltonianTransport_frame_read,
      roundDiscHamiltonianTransportBrane_tangentAt φ Br contMDiff_roundTrineEquatorEndpointEmbedding]
    exact hPlane x hx z hz w₀
  · intro x hx ξ v' hξ hv' z hz
    let ℓ (t : ℝ) := m (x + t • v') z
    have hℓ : ℓ 0 = m x z := by simp [ℓ]
    exact roundDiscHamiltonianTransport_variation_at_base (f := ℓ) φ hℓ (b x z) (ξ z)
      (hVar x hx ξ v' hξ hv' z hz)
  · obtain ⟨C, hC, hB⟩ := hBounds
    obtain ⟨K, hK, hKbind⟩ := exists_roundDiscHamiltonianRoundTransportFrame_bounds φ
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

/-- Every actual point of the prescribed Hamiltonian image has the complete
classwise endpoint acceptance, in the exact pushed-forward integral class. -/
theorem roundTrineEquatorEndpointAcceptance_hamiltonian (hq : 2 < q)
    (i : Fin 3) (a : Circle) (φ : M ≃ₘ⟮I, I⟯ M) (p : (φ : M → M) '' Lₚ) :
    DiscEndpointClasswiseAcceptance (L := (φ : M → M) '' Lₚ)
      (roundDiscHamiltonianTransportBrane φ Br) (roundDiscHamiltonianPushACS φ J)
      (roundDiscHamiltonianTransportClass φ (roundDiscHamiltonianTransport_image_mem φ Lₚ) B(i,a))
      p (q : ℝ≥0∞) := by
  obtain ⟨x, hx, he⟩ := p.property
  let p₀ : Lₚ := ⟨x, hx⟩
  have hp : roundDiscHamiltonianTransportPoint φ p₀ = p := Subtype.ext he
  rw [← hp]
  exact roundTrineEquatorEndpointAcceptance_hamiltonianAtImage hq i a φ p₀

end JainFirst.NativeInterface.V2
