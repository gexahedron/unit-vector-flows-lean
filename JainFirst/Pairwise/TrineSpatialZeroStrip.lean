module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialZeroBoundary
public import JainFirst.Pairwise.TrineSpatialZeroEnergy
public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
import all JainFirst.Floer.Strip
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.NativeInterface.Data
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Native finite-energy strips represented by every completed trine section zero. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D

/-- The actual boundary constraint includes both compactified end corners. -/
theorem trineSpatialTube_map_compact_boundary
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hδ : 0 ≤ δ) {b : StripW1p δ planes 4} (hb : b ∈ S.region)
    (side : Bool) (s : ChordInterval) :
    S.map b (s, if side then chordFinish else chordStart) ∈
      stripLabels globalTrine globalEquators side := by
  let K : Set ChordInterval := {s | S.map b (s, if side then chordFinish else chordStart) ∈
    stripLabels globalTrine globalEquators side}
  have hClosed : IsClosed (stripLabels globalTrine globalEquators side) := by
    simpa only [trineArcBrane_support] using (trineArcBrane_isCompact side).isClosed
  have hK : IsClosed K := hClosed.preimage
    ((S.map b).continuous.comp (continuous_id.prodMk continuous_const))
  have hr : range stripParameter ⊆ K := by
    rintro _ ⟨a, rfl⟩
    have h := trineSpatialTube_map_boundary_support u T S hTube hδ hb side a
    change S.map b (stripParameter a, if side then chordFinish else chordStart) ∈
      stripLabels globalTrine globalEquators side
    cases side <;> simpa [stripMap, chordParameter] using h
  exact closure_minimal hr hK (Native.Slice.Block.denseRange_stripParameter s)

/-- Completed zeros lie in the true smooth core and solve the physical
Hamiltonian equation for the original tuple-valued strip datum. -/
theorem trineSpatialSection_zero_core_and_equation
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hδ : 0 ≤ δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsection : S.spatialSection background U hU G F hG hF b = 0) :
    b ∈ S.core ∧ ∀ z ∈ Floer.openStrip, stripResidual D (S.map b) z = 0 := by
  have hξ := (trineSpatialSection_zero_smooth_closedStrip u T S hTube hmap
    hδ background hJet U hU hG hF hbackground b hb hsection).1
  have hzero := trineSpatial_reference_zero u T S hTube hmap background hJet U hF hbackground
  refine ⟨S.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ, ?_⟩
  apply S.spatialSection_zero_stripResidual_of_contDiffOn D background U hU G F hG hF
    hδ hbackground hzero ?_ ?_ b hb hsection hξ
  · intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact trineSpatialResidualPrincipal_eq_pair u T S hTube w (Ioo_subset_Icc_self hw) x hx
      (trineSpatialResidualDomain_mem_of_tube u T S hTube w x hx)
  · intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact trineSpatialResidualZeroth_eq_pair u T S hTube w hw x hx
      (trineSpatialResidualDomain_mem_of_tube u T S hTube w x hx)

/-- The literal map of every completed zero is a native finite-energy strip.
Only reference feature integrability is supplied; the displaced map's
smoothness, equation, ends, boundary and energy are all proved here. -/
@[expose] def trineSpatialSectionZeroStrip
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsection : S.spatialSection background U hU G F hG hF b = 0)
    (hχs : MemLp (fun w ↦ fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T)
      Floer.closedStrip w (1, 0)) 2 (volume.restrict Floer.openStrip)) :
    Strip D input output := by
  have hSmooth := trineSpatialSection_zero_smooth_closedStrip u T S hTube hmap
    hδ.le background hJet U hU hG hF hbackground b hb hsection
  have hEq := (trineSpatialSection_zero_core_and_equation u T S hTube hmap
    hδ.le background hJet U hU hG hF hbackground b hb hsection).2
  have hds := memLp_trineSpatialTube_ambient_longitudinal_two u T S hTube
    hδ b hb hSmooth.1 hχs
  refine { map := S.map b
           atOutput := ?_
           atInput := ?_
           atLower := ?_
           atUpper := ?_
           smooth := hSmooth.2
           equation := hEq
           finiteEnergy := trine_stripFiniteEnergy_of_longitudinal_memLp
             (S.map b) hSmooth.2 hEq hds }
  · intro t
    rw [S.map_at_start, ← S.map_zero, hmap]
    exact u.atOutput t
  · intro t
    rw [S.map_at_finish, ← S.map_zero, hmap]
    exact u.atInput t
  · intro s
    exact trineSpatialTube_map_compact_boundary u T S hTube hδ.le hb false s
  · intro s
    exact trineSpatialTube_map_compact_boundary u T S hTube hδ.le hb true s

/-- Reference decay and the certified transport supply every energy premise
for actual reconstruction of every zero in the full completed chart. -/
theorem exists_trineSpatialSectionZero_strip
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsection : S.spatialSection background U hU G F hG hF b = 0) :
    ∃ w : Strip D input output, w.map = S.map b := by
  exact ⟨trineSpatialSectionZeroStrip u T S hTube hmap hδ background hJet U hU hG hF
    hbackground b hb hsection
    (memLp_trineSpatialFeature_longitudinal_two u T hCert hγ hDecay a ha), rfl⟩

end JainFirst.Pairwise.TrineAmbient
