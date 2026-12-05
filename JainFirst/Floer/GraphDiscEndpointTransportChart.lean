module

public import JainFirst.Floer.GraphDiscEndpointTransportBounds
public import JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
public import JainFirst.Floer.RoundDiscHamiltonianTransportChart
public import JainFirst.Floer.RoundDiscEndpointChart
import all JainFirst.Floer.RoundDiscEndpointChart
import all JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscPotential

/-!
# Transport of the complete original finite graph endpoint chart

The supplied physical diffeomorphism moves only the target map and its
actual frame.  The original raw completion, nonlinear residual, full and
sliced derivative, source orbits, intrinsic atlas and evaluation are
retained.  Uniform frame bounds are proved from compactness of the actual
finite sphere product.  Every full relative class and marked quotient is
transported by the same prescribed physical map.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 180000

variable {ι : Type} [Fintype ι]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

local notation "M" => (ι → UnitSphere)
local notation "I" => sphereProductModel ι
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private theorem graphEndpointTransport_openDisc_ae : ∀ᵐ z ∂μ, z ∈ openDisc := by
  unfold surfaceMeasure
  exact ae_restrict_mem isOpen_ball.measurableSet

/-- The complete original endpoint chart is transported through the
prescribed diffeomorphism, with no supplied target norm, regularity,
quotient or evaluation premise. -/
theorem graphDiscEndpointChart_transport
    {L : Set M} (Br : BraneData I M)
    (hBr : ContMDiff Br.model I ∞ Br.embedding)
    (J : SmoothAlmostComplexStructure I M) (φ : M ≃ₘ⟮I, I⟯ M)
    {β : DiscClass L} {β' : DiscClass ((φ : M → M) '' L)}
    (hβ : roundDiscHamiltonianTransportClass φ
      (roundDiscHamiltonianTransport_image_mem φ L) β = β')
    (u : MarkedDisc (L := L) J 1 β) (p₀ : L) (p₁ : (φ : M → M) '' L)
    (hp : φ p₀.val = p₁.val)
    (hChart : DiscEndpointChart Br J u p₀ q) :
    DiscEndpointChart (roundDiscHamiltonianTransportBrane φ Br)
      (roundDiscHamiltonianPushACS φ J)
      (roundDiscHamiltonianTransportMarked φ (roundDiscHamiltonianTransport_image_mem φ L)
        (roundDiscHamiltonianPushACS_pullback φ J) hβ u) p₁ q := by
  let J' := roundDiscHamiltonianPushACS φ J
  let Br' := roundDiscHamiltonianTransportBrane φ Br
  let hmem : ∀ x : M, x ∈ L ↔ φ x ∈ (φ : M → M) '' L :=
    roundDiscHamiltonianTransport_image_mem φ L
  let hJ : J = SmoothAlmostComplexStructure.pullback φ J' :=
    roundDiscHamiltonianPushACS_pullback φ J
  let H : DiscModuli J 1 β ≃ₜ DiscModuli J' 1 β' :=
    roundDiscHamiltonianTransportMarkedHomeomorph φ hmem hJ hβ
  obtain ⟨P, U, core, m, b, f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap, hSmooth, hFZero, hTube, hPhys, hPlane, hVar, hBounds, hOrbit₀, hOrbit₁,
    hSlice₀, hSlice₁, hQ, hE⟩ := hChart
  let u' : MarkedDisc J' 1 β' := roundDiscHamiltonianTransportMarked φ hmem hJ hβ u
  let m' := fun x z ↦ φ (m x z)
  let b' := fun x z ↦ roundDiscHamiltonianTransport_frame φ (b x z)
  have hMap' : m' 0 = u'.map.val.toFun := funext fun z ↦ congrArg φ (congrFun hMap z)
  have hClosed : ∀ᵐ z ∂μ, z ∈ closedDisc := graphEndpointTransport_openDisc_ae.mono fun _ hz ↦ ball_subset_closedBall hz
  have hTube' := roundDiscHamiltonianTransport_tube φ hTube
  refine ⟨P, U, core, m', b', f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap', hSmooth, hFZero, hTube', ?_, ?_, ?_, ?_, ?_, ?_, hSlice₀, hSlice₁, ?_, ?_⟩
  · intro x hx
    refine ⟨φ.contMDiff.comp_contMDiffOn (hPhys x hx).1, ?_⟩
    filter_upwards [(hPhys x hx).2, graphEndpointTransport_openDisc_ae] with z hz hzo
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
      roundDiscHamiltonianTransportBrane_tangentAt φ Br hBr]
    exact hPlane x hx z hz w₀
  · intro x hx ξ v' hξ hv' z hz
    let ℓ (t : ℝ) := m (x + t • v') z
    have hℓ : ℓ 0 = m x z := by simp [ℓ]
    exact roundDiscHamiltonianTransport_variation_at_base (f := ℓ) φ hℓ (b x z) (ξ z)
      (hVar x hx ξ v' hξ hv' z hz)
  · obtain ⟨C, hC, hB⟩ := hBounds
    obtain ⟨K, hK, hKbind⟩ := exists_graphDiscEndpointTransportFrame_bounds φ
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
    refine ⟨y, eval, (congrArg φ hy).trans hp, ?_, hOperators⟩
    intro x hx
    obtain ⟨z, hz, hsrc, hv⟩ := hRead x hx
    exact ⟨z, congrArg φ hz, hsrc, hv⟩

end JainFirst.NativeInterface.V2
