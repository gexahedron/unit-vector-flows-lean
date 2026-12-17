module

public import JainFirst.Pairwise.TrineKleinHilbertSpatialSection
public import JainFirst.Native.SpatialRelativeWeakEquation
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# A common frozen-end window for the actual trine family

The compactified end graphs lie in a fixed open set on which all parameter
values agree. The existing spatial tube then supplies one neighbourhood of
the zero state and one longitudinal window for the entire family. Both
actual coefficient functions agree on its tails, including at nonsmooth
completed states. On the original smooth core the joint section is exactly
the weighted physical residual, and its parameter derivative has no cutoff.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Time" => ℝ × TrineProduct
local notation "Jets" => TrineSpatialJetFeatures
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- Actual principal coefficient with the parameter as its first argument. -/
abbrev trineSpatialFamilyPrincipal {P : Type} (family : P → StripData trineProductForm)
    (f : C(ChordInterval × ChordInterval, TrineProduct)) :
    P × (Jets × Fibre) → Fibre →L[ℝ] Fibre :=
  fun q ↦ trineSpatialResidualPrincipal f (family q.1) q.2

/-- Actual zeroth coefficient with the parameter as its first argument. -/
abbrev trineSpatialFamilyZeroth {P : Type} (family : P → StripData trineProductForm)
    (f : C(ChordInterval × ChordInterval, TrineProduct)) : P × (Jets × Fibre) → Fibre :=
  fun q ↦ trineSpatialResidualZeroth f (family q.1) q.2

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (pair : Λ → StripData trineProductForm) (b₀ : Λ)
  {input output : HamiltonianChord (pair b₀) globalTrine globalEquators}
  (u : Strip (pair b₀) input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ}


variable (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

include hTube in
omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- Compactified chord graphs, a fixed open frozen set and the literal
family equality give one open state neighbourhood with exact tail
coefficients for every parameter. No uniform decay rate is assumed. -/
theorem exists_trineSpatial_uniformFrozenCoefficients
    (hmap : S.map 0 = u.map)
    (hH : ∀ b, (pair b).hamiltonian = (pair b₀).hamiltonian)
    {Ω : Set Time} (hΩ : IsOpen Ω)
    (hEnd : ∀ t : ChordInterval,
      ((t : ℝ), u.map (chordStart, t)) ∈ Ω ∧
      ((t : ℝ), u.map (chordFinish, t)) ∈ Ω)
    (hFrozen : ∀ (b : Λ) (q : Time), q ∈ Ω →
      (pair b).complexStructure.tangentEndomorphism q =
        (pair b₀).complexStructure.tangentEndomorphism q) :
    ∃ L ≥ (0 : ℝ), ∃ V : Set (StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4), IsOpen V ∧ 0 ∈ V ∧ V ⊆ S.region ∧
      ∀ b ∈ V, ∀ (param : Λ) (w : Point), w ∈ openStrip → L ≤ |w.1| →
        (trineSpatialFamilyPrincipal pair u.map) (param, trineSpatialResidualJetAt u.map T w, S.fullBoundedValue b w) =
          (trineSpatialFamilyPrincipal pair u.map) (b₀, trineSpatialResidualJetAt u.map T w, S.fullBoundedValue b w) ∧
        (trineSpatialFamilyZeroth pair u.map) (param, trineSpatialResidualJetAt u.map T w, S.fullBoundedValue b w) =
          (trineSpatialFamilyZeroth pair u.map) (b₀, trineSpatialResidualJetAt u.map T w, S.fullBoundedValue b w) := by
  obtain ⟨L, r, hL, hr, hWindow⟩ :=
    exists_spatialStripTube_uniformEndWindow S hΩ (by simpa only [hmap] using hEnd)
  let V : Set (StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4) := S.region ∩ S.fullBoundedValue ⁻¹' ball 0 r
  have hV : IsOpen V := S.region_isOpen.inter (isOpen_ball.preimage S.fullBoundedValue.continuous)
  have h0 : (0 : (StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)) ∈ V := ⟨S.zero_mem_region, by simpa using hr⟩
  refine ⟨L, hL, V, hV, h0, inter_subset_left, ?_⟩
  intro b hb param w hw hTail
  have hNorm : ‖S.fullBoundedValue b‖ < r := mem_ball_zero_iff.mp hb.2
  have hwC : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hMem := hWindow b hb.1 hNorm w hwC hTail
  have hMapAt : stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w) :=
    S.stripMap_eq_tube_fullBoundedValue hb.1 hwC
  rw [hMapAt] at hMem
  let x : Fibre := S.fullBoundedValue b w
  have hx : x ∈ ball 0 S.radius := S.value_ball hb.1 (closedStripValuePoint w)
  have hDomain := trineSpatialResidualDomain_mem_of_tube u T S hTube w x hx
  have hJ := hFrozen param (w.2, S.tube (w, x)) hMem
  constructor
  · change trineSpatialResidualPrincipal u.map (pair param) (trineSpatialResidualJetAt u.map T w, x) =
      trineSpatialResidualPrincipal u.map (pair b₀) (trineSpatialResidualJetAt u.map T w, x)
    rw [trineSpatialResidualPrincipal_eq_otherPair u T S hTube (pair param) w hwC x hx hDomain,
      trineSpatialResidualPrincipal_eq_otherPair u T S hTube (pair b₀) w hwC x hx hDomain]
    simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx, hJ]
  · change trineSpatialResidualZeroth u.map (pair param) (trineSpatialResidualJetAt u.map T w, x) =
      trineSpatialResidualZeroth u.map (pair b₀) (trineSpatialResidualJetAt u.map T w, x)
    rw [trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair param) w hw x hx hDomain,
      trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair b₀) w hw x hx hDomain]
    simp only [SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hx, hJ, hH param]

variable (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
  (hG : ContDiffOn ℝ ∞ (trineSpatialFamilyPrincipal pair u.map) (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)))
  (hF : ContDiffOn ℝ ∞ (trineSpatialFamilyZeroth pair u.map) (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)))

include hTube hG hF in
/-- The original weighted raw jets give the uncut physical coordinate
residual at every completed state whose tail lies in the frozen region. -/
theorem trineSpatial_relativeSection_ae
    (hmap : S.map 0 = u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (L : ℝ) (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)
    (hb : b ∈ S.region) (param : Λ)
    (hFrozen : ∀ w ∈ openStrip, L ≤ |w.1| →
      (trineSpatialFamilyZeroth pair u.map) (param, background w, S.fullBoundedValue b w) =
        (trineSpatialFamilyZeroth pair u.map) (b₀, background w, S.fullBoundedValue b w)) :
    S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map)
      (trineSpatialFamilyZeroth pair u.map) hG hF L (b, param) =ᵐ[ν] fun w ↦
      (b.val w).2.1 + S.pairPrincipalInFrame (pair param) w (S.fullBoundedValue b w) (b.val w).2.2 +
        Real.exp (δ * |w.1|) • S.pairZerothResidualInFrame (pair param) w (S.fullBoundedValue b w) := by
  have hzero := trineSpatial_reference_zero u T S hTube hmap background hJet U
    (contDiffOn_coeff_freeze b₀ hF) hbackground
  have h := S.spatialRelativeSection_ae background U hU b₀
    (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map)
    hG hF L hbackground hzero b hb param hFrozen
  filter_upwards [h, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with w hw hwS
  have hx : S.fullBoundedValue b w ∈ ball 0 S.radius := S.value_ball hb (closedStripValuePoint w)
  have hDomain := trineSpatialResidualDomain_mem_of_tube u T S hTube w _ hx
  rw [hw]
  change (b.val w).2.1 +
    trineSpatialResidualPrincipal u.map (pair param) (background w, S.fullBoundedValue b w) (b.val w).2.2 +
      Real.exp (δ * |w.1|) • trineSpatialResidualZeroth u.map (pair param)
        (background w, S.fullBoundedValue b w) = _
  rw [hJet w (Ioo_subset_Icc_self hwS),
    trineSpatialResidualPrincipal_eq_otherPair u T S hTube (pair param) w
      (Ioo_subset_Icc_self hwS) _ hx hDomain,
    trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair param) w hwS _ hx hDomain]

include hTube hG hF in
/-- Every completed zero satisfies the actual physical coefficient
equation with the genuine weak derivative of its coordinate field. -/
theorem trineSpatial_relativeSection_zero_weakEquation
    (hmap : S.map 0 = u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (L : ℝ) (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)
    (hb : b ∈ S.region) (param : Λ)
    (hFrozen : ∀ w ∈ openStrip, L ≤ |w.1| →
      (trineSpatialFamilyZeroth pair u.map) (param, background w, S.fullBoundedValue b w) =
        (trineSpatialFamilyZeroth pair u.map) (b₀, background w, S.fullBoundedValue b w))
    (hsection : S.spatialRelativeSection background U hU b₀
      (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG hF L (b, param) = 0) :
    ∀ᵐ w ∂ν, SpatialStripTube.coordinateWeakDerivative b w (1, 0) +
      S.pairPrincipalInFrame (pair param) w (S.fullBoundedValue b w)
        (SpatialStripTube.coordinateWeakDerivative b w (0, 1)) +
      S.pairZerothResidualInFrame (pair param) w (S.fullBoundedValue b w) = 0 := by
  have hzero := trineSpatial_reference_zero u T S hTube hmap background hJet U
    (contDiffOn_coeff_freeze b₀ hF) hbackground
  have h := S.spatialRelativeSection_zero_weakEquation background U hU b₀
    (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map)
    hG hF L hbackground hzero b hb param hFrozen hsection
  filter_upwards [h, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with w hw hwS
  have hx : S.fullBoundedValue b w ∈ ball 0 S.radius := S.value_ball hb (closedStripValuePoint w)
  have hDomain := trineSpatialResidualDomain_mem_of_tube u T S hTube w _ hx
  change SpatialStripTube.coordinateWeakDerivative b w (1, 0) +
    trineSpatialResidualPrincipal u.map (pair param) (background w, S.fullBoundedValue b w)
      (SpatialStripTube.coordinateWeakDerivative b w (0, 1)) +
    trineSpatialResidualZeroth u.map (pair param) (background w, S.fullBoundedValue b w) = 0 at hw
  rw [hJet w (Ioo_subset_Icc_self hwS),
    trineSpatialResidualPrincipal_eq_otherPair u T S hTube (pair param) w
      (Ioo_subset_Icc_self hwS) _ hx hDomain,
    trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair param) w hwS _ hx hDomain] at hw
  exact hw

include hTube hG hF in
/-- Exact tail freezing on one represented state identifies the relative
section with the physical residual on the original smooth core. -/
theorem trineSpatial_relativeSection_eq_weightedResidual
    (hmap : S.map 0 = u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (L : ℝ) (b : (StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)) (hb : b ∈ S.core) (param : Λ)
    (hFrozen : ∀ w ∈ openStrip, L ≤ |w.1| →
      (trineSpatialFamilyZeroth pair u.map) (param, background w, S.fullBoundedValue b w) =
        (trineSpatialFamilyZeroth pair u.map) (b₀, background w, S.fullBoundedValue b w)) :
    S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG hF L (b, param) =ᵐ[ν] fun w ↦
      Real.exp (δ * |w.1|) • S.frame b w (stripResidual (pair param) (S.map b) w) := by
  obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
  have hzero := trineSpatial_reference_zero u T S hTube hmap background hJet U
    (contDiffOn_coeff_freeze b₀ hF) hbackground
  have hFreeze : ∀ w ∈ openStrip, L ≤ |w.1| →
      (trineSpatialFamilyZeroth pair u.map) (param, background w, ξ w) = (trineSpatialFamilyZeroth pair u.map) (b₀, background w, ξ w) := by
    intro w hw hL
    simpa only [S.fullBoundedValue_smooth ξ b hξ hjet (Ioo_subset_Icc_self hw)]
      using hFrozen w hw hL
  have hs := S.spatialRelativeSection_smoothCore background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG hF L
    hbackground hzero ξ b (S.core_subset_region hb) param hξ hjet hFreeze
  filter_upwards [hs, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with w hw hwS
  have hPhysical := S.frame_stripResidual_eq_featureCoefficients (pair param) background
    (fun q ↦ (trineSpatialFamilyPrincipal pair u.map) (param, q)) (fun q ↦ (trineSpatialFamilyZeroth pair u.map) (param, q)) (by
      intro z hz x hx
      rw [hJet z (Ioo_subset_Icc_self hz)]
      exact trineSpatialResidualPrincipal_eq_otherPair u T S hTube (pair param) z
        (Ioo_subset_Icc_self hz) x hx (trineSpatialResidualDomain_mem_of_tube u T S hTube z x hx))
    (by
      intro z hz x hx
      rw [hJet z (Ioo_subset_Icc_self hz)]
      exact trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair param) z hz x hx
        (trineSpatialResidualDomain_mem_of_tube u T S hTube z x hx)) hb ξ hξ hjet hwS
  exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·) hPhysical.symm)

include hTube hG hF in
/-- Once the actual family is frozen on a fixed end neighbourhood, the
cutoff disappears from the original completed parameter derivative. -/
theorem trineSpatial_relativeSection_parameter_uncut
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (L : ℝ)
    (hFrozen : ∀ w ∈ openStrip, L ≤ |w.1| → ∀ param : Λ,
      (trineSpatialFamilyZeroth pair u.map) (param, background w, 0) = (trineSpatialFamilyZeroth pair u.map) (b₀, background w, 0)) :
    ∃ B : Λ →L[ℝ] StripLp (E := Fibre) 4,
      HasFDerivAt
        (fun param ↦ S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG hF L (0, param))
        B b₀ ∧
      ∀ a : Λ, B a =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) •
        fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b₀ a := by
  obtain ⟨B, hB, hAE⟩ := S.spatialRelativeSection_parameter_at_center_uncut
    background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG hF L hbackground hFrozen
  refine ⟨B, hB, fun a ↦ ?_⟩
  filter_upwards [hAE a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with w hw hwS
  rw [hw]
  have hEq : (fun param ↦ (trineSpatialFamilyZeroth pair u.map) (param, background w, 0)) =
      fun param ↦ S.pairZerothResidualInFrame (pair param) w 0 := by
    funext param
    rw [hJet w (Ioo_subset_Icc_self hwS)]
    exact trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair param) w hwS 0
      (mem_ball_self S.radius_pos)
      (trineSpatialResidualDomain_mem_of_tube u T S hTube w 0 (mem_ball_self S.radius_pos))
  rw [hEq]

include hTube in
/-- One actual tube, one open neighbourhood and one window carry the joint
smooth section, its original state derivative, the physical weak equation
on all completed states, its smooth-core residual and its uncut parameter
derivative simultaneously. -/
theorem exists_trineSpatial_physicalJointSection
    (hmap : S.map 0 = u.map)
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hH : ∀ b, (pair b).hamiltonian = (pair b₀).hamiltonian)
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure))
    {Ω : Set Time} (hΩ : IsOpen Ω)
    (hEnd : ∀ t : ChordInterval,
      ((t : ℝ), u.map (chordStart, t)) ∈ Ω ∧
      ((t : ℝ), u.map (chordFinish, t)) ∈ Ω)
    (hFrozen : ∀ (b : Λ) (q : Time), q ∈ Ω →
      (pair b).complexStructure.tangentEndomorphism q =
        (pair b₀).complexStructure.tangentEndomorphism q) :
    ∃ L ≥ (0 : ℝ), ∃ V : Set (StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4), IsOpen V ∧ 0 ∈ V ∧ V ⊆ S.region ∧
    ∃ hG' : ContDiffOn ℝ ∞ (trineSpatialFamilyPrincipal pair u.map) (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
    ∃ hF' : ContDiffOn ℝ ∞ (trineSpatialFamilyZeroth pair u.map) (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
      ContDiffOn ℝ ∞ (S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG' hF' L)
        (V ×ˢ (univ : Set Λ)) ∧
      HasFDerivAt
        (fun b ↦ S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG' hF' L (b, b₀))
        (S.spatialLinearization background U hU
          (fun x ↦ (trineSpatialFamilyPrincipal pair u.map) (b₀, x)) (fun x ↦ (trineSpatialFamilyZeroth pair u.map) (b₀, x))
          (contDiffOn_coeff_freeze b₀ hG') (contDiffOn_coeff_freeze b₀ hF')) 0 ∧
      (∀ b ∈ V, ∀ param : Λ,
        S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map)
          (trineSpatialFamilyZeroth pair u.map) hG' hF' L (b, param) =ᵐ[ν] fun w ↦
          (b.val w).2.1 + S.pairPrincipalInFrame (pair param) w (S.fullBoundedValue b w) (b.val w).2.2 +
            Real.exp (δ * |w.1|) • S.pairZerothResidualInFrame (pair param) w (S.fullBoundedValue b w)) ∧
      (∀ b ∈ V, ∀ param : Λ,
        S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map)
          (trineSpatialFamilyZeroth pair u.map) hG' hF' L (b, param) = 0 →
        ∀ᵐ w ∂ν, SpatialStripTube.coordinateWeakDerivative b w (1, 0) +
          S.pairPrincipalInFrame (pair param) w (S.fullBoundedValue b w)
            (SpatialStripTube.coordinateWeakDerivative b w (0, 1)) +
          S.pairZerothResidualInFrame (pair param) w (S.fullBoundedValue b w) = 0) ∧
      (∀ b ∈ V, b ∈ S.core → ∀ param : Λ,
        S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG' hF' L (b, param) =ᵐ[ν] fun w ↦
          Real.exp (δ * |w.1|) • S.frame b w (stripResidual (pair param) (S.map b) w)) ∧
      ∃ B : Λ →L[ℝ] StripLp (E := Fibre) 4,
        HasFDerivAt
          (fun param ↦ S.spatialRelativeSection background U hU b₀ (trineSpatialFamilyPrincipal pair u.map) (trineSpatialFamilyZeroth pair u.map) hG' hF' L (0, param))
          B b₀ ∧
        ∀ a : Λ, B a =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) •
          fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b₀ a := by
  obtain ⟨L, hL, V, hV, h0, hSub, hFreeze⟩ :=
    exists_trineSpatial_uniformFrozenCoefficients pair b₀ u T S hTube hmap hH hΩ hEnd hFrozen
  obtain ⟨hG', hF', hSmooth, hState, -⟩ :=
    exists_trineSpatial_jointSection_on pair b₀ u T S hTube background U hU hDomain
      hbackground hJet hH hJ L
  have hFreeze' (b) (hb : b ∈ V) (param : Λ) (w : Point) (hw : w ∈ openStrip) (hTail : L ≤ |w.1|) :
      (trineSpatialFamilyZeroth pair u.map) (param, background w, S.fullBoundedValue b w) =
        (trineSpatialFamilyZeroth pair u.map) (b₀, background w, S.fullBoundedValue b w) := by
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact (hFreeze b hb param w hw hTail).2
  refine ⟨L, hL, V, hV, h0, hSub, hG', hF',
    hSmooth.mono (prod_mono hSub Subset.rfl), hState, ?_, ?_, ?_, ?_⟩
  · intro b hb param
    exact trineSpatial_relativeSection_ae pair b₀ u T S hTube background U hU hG' hF'
      hmap hbackground hJet L b (hSub hb) param (hFreeze' b hb param)
  · intro b hb param hsection
    exact trineSpatial_relativeSection_zero_weakEquation pair b₀ u T S hTube
      background U hU hG' hF' hmap hbackground hJet L b (hSub hb) param
      (hFreeze' b hb param) hsection
  · intro b hb hcore param
    apply trineSpatial_relativeSection_eq_weightedResidual pair b₀ u T S hTube
      background U hU hG' hF' hmap hbackground hJet L b hcore param
    exact hFreeze' b hb param
  · apply trineSpatial_relativeSection_parameter_uncut pair b₀ u T S hTube
      background U hU hG' hF' hbackground hJet L
    intro w hw hTail param
    rw [hJet w (Ioo_subset_Icc_self hw)]
    simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply]
      using (hFreeze 0 h0 param w hw hTail).2

end JainFirst.Pairwise.TrineAmbient
