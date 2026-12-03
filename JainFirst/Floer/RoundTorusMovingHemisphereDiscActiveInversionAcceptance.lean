module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationAcceptance
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionClass
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionPhysical
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionEvaluation
public import JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
public import JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.DiscPotential
import all JainFirst.Native.BlockF2Branes

/-! The same literal V2 endpoint acceptance for the outer lower hemispheres.
Only the active factor undergoes the genuine reciprocal round rotation;
the actual geometric tube, marked quotient and lifted evaluation are
transported without changing the state operator. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev JainFirst.Native.Slice.Block
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "X" => (Fin 3 → UnitSphere)
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "V" => (Fin 3 → EuclideanSpace ℝ (Fin 1))
local notation "T" => cliffordTorus (Fin 3)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "φ" => roundTorusMovingHemisphereDiscActiveInversion
local notation "pt" => roundTorusMovingHemisphereDiscActiveInversionPoint
local notation "η" => roundTorusMovingHemisphereDiscInvertCarrier
local notation "eL" => roundTorusMovingHemisphereDiscActiveInversionEvalLinear
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Y" => Lp E q μ
local notation:max "βN(" j ")" => Torus.hemisphere ((j : Fin 3), false)
local notation:max "βS(" j ")" => Torus.hemisphere ((j : Fin 3), true)

private theorem openDisc_ae : ∀ᵐ z ∂μ, z ∈ openDisc := by
  unfold surfaceMeasure
  exact ae_restrict_mem isOpen_ball.measurableSet

/-- The actual active-factor rotation carries the inner endpoint to the
outer one without replacing the intrinsic brane or the round product J. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_activeInversionAtImage
    (hq : 2 < q) (i : Fin 3) (p : T) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ βS(i) (pt i p) (q : ℝ≥0∞) := by
  let ρ := φ i
  let hm := roundTorusMovingHemisphereDiscActiveInversion_mem i
  let hJ := roundTorusMovingHemisphereDiscActiveInversion_pullback i
  let hβ := roundTorusMovingHemisphereDiscActiveInversion_class i
  let H : DiscModuli (L := T) J₀ 1 βN(i) ≃ₜ DiscModuli (L := T) J₀ 1 βS(i) :=
    roundDiscHamiltonianTransportMarkedHomeomorph ρ hm hJ hβ
  obtain ⟨hSupport, hExponent, hSource⟩ := roundTorusMovingHemisphereDiscEndpointAcceptance_inner hq i p
  refine ⟨hSupport, hExponent, ?_⟩
  intro v
  let w := H.symm v.val
  have hw : DiscModuli.eval 0 w = p := by
    apply Subtype.ext
    apply ρ.injective
    have he := roundDiscHamiltonianTransportMarkedHomeomorph_eval ρ hm hJ hβ (0 : Fin 1) w
    change (DiscModuli.eval 0 (H w)).val = ρ (DiscModuli.eval 0 w).val at he
    rw [show H w = v.val from H.apply_symm_apply v.val] at he
    exact he.symm.trans (congrArg Subtype.val v.property)
  obtain ⟨u, hClass, hMark, planes, U, core, m, b, f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap, hSmooth, hFZero, hTube, hPhys, hPlane, hVar, hBounds, hOrbit₀, hOrbit₁,
    hSlice₀, hSlice₁, hQ, hE⟩ := hSource ⟨w, hw⟩
  let u' : MarkedDisc (L := T) J₀ 1 βS(i) := roundDiscHamiltonianTransportMarked ρ hm hJ hβ u
  let m' := fun x z ↦ ρ (m x z)
  let b' := fun x z ↦ roundDiscHamiltonianTransport_frame ρ (b x z)
  have hClass' : (Quotient.mk _ u' : DiscModuli (L := T) J₀ 1 βS(i)) = v.val :=
    (roundDiscHamiltonianTransportMarkedHomeomorph_mk ρ hm hJ hβ u).symm.trans
      ((congrArg H hClass).trans (H.apply_symm_apply v.val))
  have hMap' : m' 0 = u'.map.val.toFun := funext fun z ↦ congrArg ρ (congrFun hMap z)
  have hClosed : ∀ᵐ z ∂μ, z ∈ closedDisc := openDisc_ae.mono fun _ hz ↦ ball_subset_closedBall hz
  have hTube' := roundDiscHamiltonianTransport_tube ρ hTube
  refine ⟨u', hClass', hMark, planes, U, core, m', b', f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap', hSmooth, hFZero, hTube', ?_, ?_, ?_, ?_, ?_, ?_, hSlice₀, hSlice₁, ?_, ?_⟩
  · intro x hx
    refine ⟨ρ.contMDiff.comp_contMDiffOn (hPhys x hx).1, ?_⟩
    filter_upwards [(hPhys x hx).2, openDisc_ae] with z hz hzo
    exact hz.trans (roundTorusMovingHemisphereDiscActiveInversion_residual i (hPhys x hx).1 hzo (b x z)).symm
  · intro x hx z hz v'
    exact roundTorusMovingHemisphereDiscActiveInversion_frame_tangent i (m x z) (b x z) (planes z)
      (hPlane x hx z hz) v'
  · intro x hx ξ v' hξ hv' z hz
    let ℓ (t : ℝ) := m (x + t • v') z
    have hℓ : ℓ 0 = m x z := by simp [ℓ]
    exact roundDiscHamiltonianTransport_variation_at_base (f := ℓ) ρ hℓ (b x z) (ξ z)
      (hVar x hx ξ v' hξ hv' z hz)
  · obtain ⟨K, hK, hb⟩ := hBounds
    refine ⟨K, hK, fun x hx z hz ↦ ?_⟩
    exact roundTorusMovingHemisphereDiscActiveInversion_frame_bounds i (m x z) (b x z) K (hb x hx z hz)
  · have H₀ := roundDiscHamiltonianTransport_sourceJet ρ (hPhys 0 hZero).1 (b 0)
      (fun z ↦ (tangentSpaceCastModel Iℂ z).symm (1 - z ^ 2))
    filter_upwards [hOrbit₀, hClosed] with z h hz
    exact h.trans (H₀ hz).symm
  · have H₁ := roundDiscHamiltonianTransport_sourceJet ρ (hPhys 0 hZero).1 (b 0)
      (fun z ↦ (tangentSpaceCastModel Iℂ z).symm (Complex.I * (1 - z) ^ 2))
    filter_upwards [hOrbit₁, hClosed] with z h hz
    exact h.trans (H₁ hz).symm
  · obtain ⟨Q, hQsrc, huQ, hQread⟩ := hQ
    let Q' := roundDiscHamiltonianTransportMarkedChart ρ hm hJ hβ Q
    have hs : Q'.source = Q.source := roundDiscHamiltonianTransportMarkedChart_source ρ hm hJ hβ Q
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
      ρ hm hJ hβ Q v₀ (congrArg Subtype.val hm₀) hc₀ he₀
    exact ⟨v₁, Subtype.ext hm₁, he₁, hc₁⟩
  · obtain ⟨y, eval, hy, hRead, hOperators⟩ := hE
    let e' : slice.ker → V := eL i y ∘ eval
    have hy' : (B).embedding (η i y) = (pt i p).val :=
      (roundTorusMovingHemisphereDiscActiveInversion_embedding i y).symm.trans (congrArg ρ hy)
    refine ⟨η i y, e', hy', ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hsrc, hv⟩ := hRead x hx
      refine ⟨η i z, (roundTorusMovingHemisphereDiscActiveInversion_embedding i z).symm.trans
        (congrArg ρ hz), roundTorusMovingHemisphereDiscActiveInversion_extChartAt_mem i hsrc, ?_⟩
      change eL i y (eval x) = _
      rw [hv]
      exact (roundTorusMovingHemisphereDiscActiveInversion_centeredExtChartAt i y z).symm
    · obtain ⟨hf, he, ho₀, ho₁, hF, hI, hSF, hSI, hS, hRank⟩ := hOperators
      let A : slice.ker →L[ℝ] Y := (fderiv ℝ f 0).comp slice.ker.subtypeL
      let ev₀ : slice.ker → V := eval
      have he₀ : HasFDerivAt ev₀ (fderiv ℝ ev₀ 0) 0 := he
      have hR₀ : ∀ a : V, ∃ x : slice.ker, A x = 0 ∧ fderiv ℝ ev₀ 0 x = a := by
        intro a
        obtain ⟨x, hx, hr⟩ := hRank a
        exact ⟨x, hx, hr⟩
      obtain ⟨hed, hOnto⟩ := roundTorusMovingHemisphereDiscActiveInversion_evalDerivative
        (W := slice.ker) («Y» := Y) i y A ev₀ he₀ hR₀
      exact ⟨hf, hed, ho₀, ho₁, hF, hI, hSF, hSI, hS, hOnto⟩

/-- The actual outer hemisphere of any one active lower factor satisfies
the literal original endpoint predicate at every point. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_outer (hq : 2 < q) (i : Fin 3) (p : T) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ βS(i) p (q : ℝ≥0∞) := by
  let ρ := φ i
  have hm := roundTorusMovingHemisphereDiscActiveInversion_mem i (ρ.symm p.val)
  have hp₀ : ρ.symm p.val ∈ T := hm.2 (by rw [ρ.apply_symm_apply]; exact p.property)
  let p₀ : T := ⟨ρ.symm p.val, hp₀⟩
  have hp : pt i p₀ = p := Subtype.ext (ρ.apply_symm_apply p.val)
  rw [← hp]
  exact roundTorusMovingHemisphereDiscEndpointAcceptance_activeInversionAtImage hq i p₀

/-- The six actual round hemisphere classes of the original lower brane,
with the other factors genuinely constant, are now all accepted. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_hemisphere (hq : 2 < q)
    (v : Fin 3 × Bool) (p : T) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ (Torus.hemisphere v) p (q : ℝ≥0∞) := by
  rcases v with ⟨i, b⟩
  cases b
  · exact roundTorusMovingHemisphereDiscEndpointAcceptance_inner hq i p
  · exact roundTorusMovingHemisphereDiscEndpointAcceptance_outer hq i p

end JainFirst.NativeInterface.V2
