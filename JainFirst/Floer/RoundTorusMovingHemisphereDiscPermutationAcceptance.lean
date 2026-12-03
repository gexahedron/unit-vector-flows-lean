module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAcceptance
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationClass
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationPhysical
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationEvaluation
public import JainFirst.Floer.RoundDiscHamiltonianTransportDiscReadout
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
public import JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.DiscPotential
import all JainFirst.Native.BlockF2Branes

/-! The actual same-data V2 endpoint acceptance passes from the selected
coordinate-zero hemisphere to the other lower inner hemispheres by a
literal smooth cyclic relabelling. The state space and residual are kept,
while the geometric maps, inverse frames, and marked evaluation are moved. -/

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
local notation "β" => roundTorusMovingHemisphereDiscClass
local notation "φ" => roundTorusMovingHemisphereDiscPermutation
local notation "pt" => roundTorusMovingHemisphereDiscPermutationPoint
local notation "P" => roundTorusMovingHemisphereDiscPermute
local notation "eL" => roundTorusMovingHemisphereDiscPermutationEvalLinear
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Y" => Lp E q μ
local notation:max "βN(" j ")" => Torus.hemisphere ((j : Fin 3), false)

private theorem openDisc_ae : ∀ᵐ z ∂μ, z ∈ openDisc := by
  unfold surfaceMeasure
  exact ae_restrict_mem isOpen_ball.measurableSet

/-- Permute the actual physical ambient map without replacing the original
lower brane, its intrinsic charts, or its product complex structure. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_permutationAtImage
    (hq : 2 < q) (σ : Equiv.Perm (Fin 3)) (p : T) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ βN(σ 0) (pt σ p) (q : ℝ≥0∞) := by
  let ρ := φ σ
  let hm := roundTorusMovingHemisphereDiscPermutation_mem σ
  let hJ := roundTorusMovingHemisphereDiscPermutation_pullback σ
  let hβ := roundTorusMovingHemisphereDiscPermutation_class σ
  let H : DiscModuli (L := T) J₀ 1 β ≃ₜ DiscModuli (L := T) J₀ 1 βN(σ 0) :=
    roundDiscHamiltonianTransportMarkedHomeomorph ρ hm hJ hβ
  obtain ⟨hSupport, hExponent, hSource⟩ := roundTorusMovingHemisphereDiscEndpointAcceptance hq p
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
  let u' : MarkedDisc (L := T) J₀ 1 βN(σ 0) := roundDiscHamiltonianTransportMarked ρ hm hJ hβ u
  let m' := fun x z ↦ ρ (m x z)
  let b' := fun x z ↦ roundDiscHamiltonianTransport_frame ρ (b x z)
  have hClass' : (Quotient.mk _ u' : DiscModuli (L := T) J₀ 1 βN(σ 0)) = v.val :=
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
    exact hz.trans (roundTorusMovingHemisphereDiscPermutation_residual σ (hPhys x hx).1 hzo (b x z)).symm
  · intro x hx z hz v'
    exact roundTorusMovingHemisphereDiscPermutation_frame_tangent σ (m x z) (b x z) (planes z)
      (hPlane x hx z hz) v'
  · intro x hx ξ v' hξ hv' z hz
    let ℓ (t : ℝ) := m (x + t • v') z
    have hℓ : ℓ 0 = m x z := by simp [ℓ]
    exact roundDiscHamiltonianTransport_variation_at_base (f := ℓ) ρ hℓ (b x z) (ξ z)
      (hVar x hx ξ v' hξ hv' z hz)
  · obtain ⟨K, hK, hb⟩ := hBounds
    refine ⟨K, hK, fun x hx z hz ↦ ?_⟩
    exact roundTorusMovingHemisphereDiscPermutation_frame_bounds σ (m x z) (b x z) K (hb x hx z hz)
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
    let e' : slice.ker → V := eL σ ∘ eval
    have hy' : (B).embedding (P σ y) = (pt σ p).val :=
      (roundTorusMovingHemisphereDiscPermutation_embedding σ y).symm.trans (congrArg ρ hy)
    refine ⟨P σ y, e', hy', ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hsrc, hv⟩ := hRead x hx
      refine ⟨P σ z, (roundTorusMovingHemisphereDiscPermutation_embedding σ z).symm.trans
        (congrArg ρ hz), roundTorusMovingHemisphereDiscPermutation_extChartAt_mem σ hsrc, ?_⟩
      change eL σ (eval x) = _
      rw [hv]
      exact (roundTorusMovingHemisphereDiscPermutation_centeredExtChartAt σ y z).symm
    · obtain ⟨hf, he, ho₀, ho₁, hF, hI, hSF, hSI, hS, hRank⟩ := hOperators
      let A : slice.ker →L[ℝ] Y := (fderiv ℝ f 0).comp slice.ker.subtypeL
      let ev₀ : slice.ker → V := eval
      have he₀ : HasFDerivAt ev₀ (fderiv ℝ ev₀ 0) 0 := he
      have hR₀ : ∀ a : V, ∃ x : slice.ker, A x = 0 ∧ fderiv ℝ ev₀ 0 x = a := by
        intro a
        obtain ⟨x, hx, hr⟩ := hRank a
        exact ⟨x, hx, hr⟩
      obtain ⟨hed, hOnto⟩ := roundTorusMovingHemisphereDiscPermutation_evalDerivative
        (W := slice.ker) («Y» := Y) σ A ev₀ he₀ hR₀
      exact ⟨hf, hed, ho₀, ho₁, hF, hI, hSF, hSI, hS, hOnto⟩

/-- All three inner hemispheres satisfy the actual lower Clifford endpoint
predicate. Translation by `i` carries the verified class `(0,false)` to
`(i,false)` in the original integral homology group. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_inner (hq : 2 < q) (i : Fin 3) (p : T) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ βN(i) p (q : ℝ≥0∞) := by
  let σ := roundTorusMovingHemisphereDiscCycle i
  let p₀ := pt σ.symm p
  have h0 : σ 0 = i := roundTorusMovingHemisphereDiscCycle_zero i
  have hp : pt σ p₀ = p := by
    apply Subtype.ext
    change φ σ (φ σ.symm p.val) = p.val
    funext j
    simp only [roundTorusMovingHemisphereDiscPermutation_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have h := roundTorusMovingHemisphereDiscEndpointAcceptance_permutationAtImage hq σ p₀
  rw [hp, h0] at h
  exact h

end JainFirst.NativeInterface.V2
