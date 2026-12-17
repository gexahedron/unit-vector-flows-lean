module

public import JainFirst.Pairwise.TrineSpatialResidualIdentification
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.TrineArcLabels

/-!
# Completed nonlinear section for the actual trine/equator strip

The centre and both compactified end faces are exactly those of the given
strip. On its full native weighted chart, the geometric residual gives the
completed section. Its Fréchet derivative has the genuine variable principal
coefficient and the vertical derivative of the actual displaced residual.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D

/-- The actual spatial state chart, nonlinear weighted section, and explicit
derivative at the true solution, for its true finite-feature background. -/
@[expose] def TrineSpatialSectionOn (δ : ℝ) (background : Point →ᵇ Jets) : Prop :=
  ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ planes,
    ∃ U : Set Jets, ∃ hU : IsOpen U,
    ∃ hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius),
    ∃ hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius),
      background ∈ boundedCompositionDomain U ∧
      S.compactTube = trineSpatialCompactTube u.map T ∧
      S.map 0 = u.map ∧
      (∀ (b : StripW1p δ planes 4) (t : ChordInterval),
        S.map b (chordStart, t) = u.map (chordStart, t) ∧
        S.map b (chordFinish, t) = u.map (chordFinish, t)) ∧
      let c : StripSectionChart (I := I₃) (M := TrineProduct) D input output 4 δ :=
        S.spatialSectionChart background U hU G F hG hF D input output
      c.SectionRealized D input output (trineArcBrane false) (trineArcBrane true) ∧
      HasFDerivAt c.sectionMap (S.spatialLinearization background U hU G F hG hF) 0 ∧
      ∀ b : StripW1p δ planes 4,
        S.spatialLinearization background U hU G F hG hF b =ᵐ[ν] fun w ↦
          (b.val w).2.1 + G (background w, 0) (b.val w).2.2 +
            fderiv ℝ (fun x : Fibre ↦ F (background w, x)) 0 (b.val w).1

/-- The finite geometric first jet of the original strip produces its actual
weighted full-state section. No abstract realization assumption is used. -/
theorem exists_trineSpatial_spatialSectionChart_of_jetBackground
    (δ : ℝ) (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hCompact : closure (range background) ⊆ Prod.fst ⁻¹' range (trineSpatialFeatures u.map T)) :
    TrineSpatialSectionOn u T δ background := by
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_trineSpatialResidualDomain u.map T
  obtain ⟨S, hRad, hTube, hmap, hEnd, hPlanes, hNorm⟩ := exists_trineSpatialStripTube u T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ h ↦ hRange (hCompact h)
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      (fun p : Jets × Fibre ↦ (p.1.1, p.2)) ⁻¹' trineSpatialResidualDomain u.map :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hG := (contDiffOn_trineSpatialResidualPrincipal u.map D).mono hDomain
  have hF := (contDiffOn_trineSpatialResidualZeroth u.map D).mono hDomain
  have hC (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (trineSpatialResidualFeatureMap u.map T w, x) ∈ trineSpatialResidualDomain u.map :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hPG : ∀ w ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      G (background w, x) = S.pairPrincipalInFrame D w x := by
    intro w hw x hx
    have hc : w ∈ Floer.closedStrip := Ioo_subset_Icc_self hw
    rw [hJet w hc]
    exact trineSpatialResidualPrincipal_eq_pair u T S hTube w hc x hx (hC w x hx)
  have hPF : ∀ w ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      F (background w, x) = S.pairZerothResidualInFrame D w x := by
    intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact trineSpatialResidualZeroth_eq_pair u T S hTube w hw x hx (hC w x hx)
  refine ⟨S, U, hU, hG, hF, hB, hTube, hmap, hEnd, ?_, ?_, ?_⟩
  · apply S.spatialSectionChart_realized_of_pairCoefficients D u hmap background U hU
      G F hG hF hB hPG hPF (trineArcBrane false) (trineArcBrane true)
      (trineArcBrane_support false) (trineArcBrane_support true) hδ
    · intro b hb s a
      exact hPlanes b (S.core_subset_region hb) false s a
    · intro b hb s a
      exact hPlanes b (S.core_subset_region hb) true s a
    · exact hNorm
  · exact S.spatialSection_hasFDerivAt_zero background U hU G F hG hF hB
  · exact S.spatialLinearization_ae background U hU G F hG hF hB

end JainFirst.Pairwise.TrineAmbient
