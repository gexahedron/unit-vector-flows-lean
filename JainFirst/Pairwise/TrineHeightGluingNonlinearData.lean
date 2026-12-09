module

public import JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole

/-!
# Uniform nonlinear data with a genuine spare fibre radius

The coefficient radius is chosen from the original component charts and
the produced middle domain. Smoothness holds on twice that radius, so the
compact mean-value estimate applies on the entire eventual physical tube.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
  (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre)
  (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)

local notation "G" => trineSpatialGluingWholePrincipal u.map v.map D ψ eL eR
local notation "F" => trineSpatialGluingWholeResidual u.map v.map D ψ eL eR

/-- All nonlinear constants and domains for the physical whole-strip
section. The radius is available as an arbitrary cap in the tube producer. -/
structure TrineGluingWholeCoefficientData where
  radius : ℝ
  compact : Set Whole
  domain : Set Whole
  bound : ℝ
  radius_pos : 0 < radius
  compact_isCompact : IsCompact compact
  domain_isOpen : IsOpen domain
  compact_subset : compact ⊆ domain
  bound_nonneg : 0 ≤ bound
  left_radius : MapsTo eL (ball 0 (2*radius)) (ball 0 L.tube.radius)
  right_radius : MapsTo eR (ball 0 (2*radius)) (ball 0 R.tube.radius)
  middle_radius : 2*radius ≤ N.radius
  principal_smooth : ContDiffOn ℝ ∞ G (domain ×ˢ ball 0 (2*radius))
  residual_smooth : ContDiffOn ℝ ∞ F (domain ×ˢ ball 0 (2*radius))
  fibre_lipschitz : ∀ q ∈ compact, ∀ x y : Fibre, x ∈ ball 0 radius → y ∈ ball 0 radius →
    ‖G (q,x)-G (q,y)‖ ≤ bound*‖x-y‖ ∧
    ‖fiberHadamardFactor F (q,x)-fiberHadamardFactor F (q,y)‖ ≤ bound*‖x-y‖
  background : ∀ᶠ ℓ : ℝ in atTop,
    let b := trineSpatialGluingWholeBackground u v T S L.background R.background ℓ
    closure (range b) ⊆ compact ∧ b ∈ boundedCompositionDomain domain ∧
      ContDiffOn ℝ ∞ (b : Point → Whole) openStrip

private theorem gluing_equiv_mapsTo_small_ball (e : Fibre ≃L[ℝ] Fibre) {a r : ℝ}
    (hr : r ≤ a/(1+‖e.toContinuousLinearMap‖)) : MapsTo e (ball 0 r) (ball 0 a) := by
  intro x hx
  rw [mem_ball_iff_norm] at hx ⊢
  simp only [sub_zero] at hx ⊢
  calc
    ‖e x‖ ≤ ‖e.toContinuousLinearMap‖*‖x‖ := e.toContinuousLinearMap.le_opNorm x
    _ ≤ (1+‖e.toContinuousLinearMap‖)*‖x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    _ < (1+‖e.toContinuousLinearMap‖)*(a/(1+‖e.toContinuousLinearMap‖)) :=
      mul_lt_mul_of_pos_left (hx.trans_le hr) (by positivity)
    _ = a := by field_simp

/-- All radius and Lipschitz bounds are derived from the given original
component charts and the actual produced middle coefficient data. -/
theorem exists_trineGluingWholeCoefficientData :
    Nonempty (TrineGluingWholeCoefficientData L R ψ eL eR N) := by
  let r := min N.radius
    (min (L.tube.radius/(1+‖eL.toContinuousLinearMap‖))
      (R.tube.radius/(1+‖eR.toContinuousLinearMap‖)))
  have hr : 0 < r := lt_min N.radius_pos (lt_min
    (div_pos L.tube.radius_pos (by positivity)) (div_pos R.tube.radius_pos (by positivity)))
  have hrN : r ≤ N.radius := min_le_left _ _
  have heL : MapsTo eL (ball 0 r) (ball 0 L.tube.radius) := gluing_equiv_mapsTo_small_ball eL
    ((min_le_right _ _).trans (min_le_left _ _))
  have heR : MapsTo eR (ball 0 r) (ball 0 R.tube.radius) := gluing_equiv_mapsTo_small_ball eR
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,U,C,hK,hU,hKU,hC,hG,hF,hLip,hBackground⟩ :=
    exists_trineSpatialGluingWholeCoefficientBounds u v T S L R ψ eL eR N hr heL heR hrN
  have hDouble : 2*(r/2) = r := by ring
  exact ⟨{
    radius := r/2
    compact := K
    domain := U
    bound := C
    radius_pos := half_pos hr
    compact_isCompact := hK
    domain_isOpen := hU
    compact_subset := hKU
    bound_nonneg := hC
    left_radius := hDouble.symm ▸ heL
    right_radius := hDouble.symm ▸ heR
    middle_radius := hDouble.symm ▸ hrN
    principal_smooth := hDouble.symm ▸ hG
    residual_smooth := hDouble.symm ▸ hF
    fibre_lipschitz := hLip
    background := hBackground }⟩

/-- The original certified component strips supply aligned frames, the
middle coefficient domain, and the complete uniform nonlinear whole model. -/
theorem exists_trineHeight_nonlinearSpliceData
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hCertT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCertS : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart)) :
    ∃ eL eR : Fibre ≃L[ℝ] Fibre, TrineGluingAlignedMiddle D u v T S ψ eL eR ∧
      ∃ N : TrineGluingMiddleCoefficientData u v T S ψ eL eR,
        Nonempty (TrineGluingWholeCoefficientData L R ψ eL eR N) := by
  obtain ⟨eL,eR,hMiddle,⟨N⟩⟩ := exists_trineHeight_alignedMiddleCoefficientData
    u v T S ψ ε hε hπ hH hRound hCertT hCertS hx hzero hFrame
  exact ⟨eL,eR,hMiddle,N,exists_trineGluingWholeCoefficientData L R ψ eL eR N⟩

end JainFirst.Pairwise.TrineAmbient
