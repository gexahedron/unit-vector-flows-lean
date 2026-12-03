module

public import JainFirst.Pairwise.TrineSpatialGluingInverse
public import JainFirst.Pairwise.TrineHeightRegularIndexPositive
public import JainFirst.Pairwise.TrineHeightCrossCircleSymmetry
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Actual index-one components for trine strip gluing

Every regular original index-one strip has a right inverse on the physical
translation slice of its actual weighted spatial derivative. The source
space, trace planes, nonlinear residual, translation jet and phase all
come from the same spatial tube. Surjectivity is transported from the
given off-center regularity witness; it is not assumed for an unrelated
coordinate operator.

This constructs the component inverse input to splicing. It does not
assert a right inverse for a preglued operator or a geometric gluing collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => ℝ × ℝ
local notation "Maps" => C(ChordInterval × ChordInterval, P)
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- A component inverse retaining the exact physical chart and phase.
The operator in every field is the derivative of this one spatial section. -/
structure TrineSpatialGluingComponent
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (δ : ℝ) where
  background : Point →ᵇ Jets
  tube : SpatialStripTube I₃ (M := P) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u))
  features : Set Jets
  features_open : IsOpen features
  principal_smooth : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map D)
    (features ×ˢ ball (0 : Fibre) tube.radius)
  zeroth_smooth : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map D)
    (features ×ˢ ball (0 : Fibre) tube.radius)
  background_jet : ∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z
  background_mem : background ∈ boundedCompositionDomain features
  tube_literal : tube.compactTube = trineSpatialCompactTube u.map T
  map_zero : tube.map 0 = u.map
  ends : ∀ (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)
    (t : ChordInterval),
    tube.map b (chordStart, t) = u.map (chordStart, t) ∧
      tube.map b (chordFinish, t) = u.map (chordFinish, t)
  realized : (tube.spatialSectionChart background features features_open
      (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
      principal_smooth zeroth_smooth D input output).SectionRealized
    D input output (trineArcBrane false) (trineArcBrane true)
  derivative : HasFDerivAt
    (tube.spatialSection background features features_open
      (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
      principal_smooth zeroth_smooth)
    (tube.spatialLinearization background features features_open
      (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
      principal_smooth zeroth_smooth) 0
  orbit : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
  slice : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4 →L[ℝ] ℝ
  inverse : StripLp (E := Fibre) 4 →L[ℝ]
    StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
  phase : ℝ → Maps → ℝ
  radius : ℝ
  orbit_physical : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
    stripJet δ (fun z ↦ (tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
      (mfderiv 𝓘(ℝ, Point) I₃ (stripMap u.map) z (1, 0)))
  orbit_ne_zero : orbit ≠ 0
  slice_orbit : slice orbit = 1
  kernel : (tube.spatialLinearization background features features_open
    (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
    principal_smooth zeroth_smooth).ker = ℝ ∙ orbit
  right_inverse : (tube.spatialLinearization background features features_open
    (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
    principal_smooth zeroth_smooth).comp inverse = ContinuousLinearMap.id ℝ _
  inverse_phase : slice.comp inverse = 0
  left_inverse : inverse.comp (tube.spatialLinearization background features features_open
    (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D)
    principal_smooth zeroth_smooth) = ContinuousLinearMap.id ℝ _ - slice.smulRight orbit
  inverse_range : inverse.range = slice.ker
  radius_pos : 0 < radius
  phase_continuous : Continuous (uncurry phase)
  phase_derivative_continuous :
    Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1)
  phase_differentiable : ∀ a m, DifferentiableAt ℝ (fun r ↦ phase r m) a
  phase_zero : phase 0 u.map = 0
  phase_normalized : HasDerivAt (fun a ↦ phase a u.map) 1 0
  phase_shift : ∀ a m, phase a m = phase 0 (compactStripShift a m)
  phase_read : ∀ b ∈ tube.region, dist (tube.map b) u.map < radius →
    phase 0 (tube.map b) = slice b

/-- On one interval chosen before the compatible datum, every original
regular index-one realization produces a genuine phase-normalized component
inverse. No inverse or kernel-spanning hypothesis is supplied. -/
theorem exists_trineHeight_family_uniform_gluingComponent
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = triangleProductStructure p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
        TrineSpatialOffCenterRegularity u δ →
      ∀ T : StripProductTransport (trineSpatialIndexedMap u.map),
        TrineSpatialSectionHasIndex u T δ 1 → Nonempty (TrineSpatialGluingComponent u T δ) := by
  obtain ⟨κ, hκ, hTranslation⟩ :=
    exists_trineHeight_uniform_nativeTranslationPhase ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u hu r T hIndex ↦ ?_⟩
  have hRegular := r.regularity_of_nativeIndex T hδ.le hIndex
  obtain ⟨b, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hEnds, hReal, hFD, hFred, hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let L := S.spatialLinearization b U hU g f hG hF
  have hOnto : Surjective L := hRegular b S U hU hG hF hJet hBg
  obtain ⟨orbit, slice, phase, radius, hRaw, hNonzero, hKernel, hSlice,
      hRadius, hPhase, hPhaseDeriv, hDiff, hPhaseZero, hNormalized, hShift, hRead⟩ :=
    hTranslation D hH hRound input output u hu T δ hδ hδκ S hTube
      b U hU hBg hJet hG hF
  obtain ⟨Q, hQ, hSQ, hQD, hRange, _, _⟩ :=
    TrineGluing.exists_phase_rightInverse L hFred hOnto hI orbit slice hNonzero hKernel hSlice
  exact ⟨{
    background := b
    tube := S
    features := U
    features_open := hU
    principal_smooth := hG
    zeroth_smooth := hF
    background_jet := hJet
    background_mem := hBg
    tube_literal := hTube
    map_zero := hMap
    ends := hEnds
    realized := hReal
    derivative := hFD
    orbit := orbit
    slice := slice
    inverse := Q
    phase := phase
    radius := radius
    orbit_physical := hRaw
    orbit_ne_zero := hNonzero
    slice_orbit := hSlice
    kernel := TrineGluing.ker_eq_translation_span L hFred hOnto hI hNonzero hKernel
    right_inverse := hQ
    inverse_phase := hSQ
    left_inverse := hQD
    inverse_range := hRange
    radius_pos := hRadius
    phase_continuous := hPhase
    phase_derivative_continuous := hPhaseDeriv
    phase_differentiable := hDiff
    phase_zero := hPhaseZero
    phase_normalized := hNormalized
    phase_shift := hShift
    phase_read := hRead }⟩

end JainFirst.Pairwise.TrineAmbient
