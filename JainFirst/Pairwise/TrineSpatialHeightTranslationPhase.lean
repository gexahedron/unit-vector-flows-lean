module

public import JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit
public import JainFirst.Pairwise.TrineSpatialNativePhaseSlice
public import JainFirst.Pairwise.TrineHeightDecay
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.Strip

/-!
# Uniform actual translation and phase for prescribed first-height strips

One weight interval is chosen before the strip or locally round structure.
Every nonstationary strip then supplies its actual completed translation
kernel vector and a phase whose pullback is the same normalized bounded
linear slice. All objects belong to the supplied original spatial chart.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square, P)
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- The prescribed first-height family has a common weight interval for
actual completed translation kernels and their physical normalized
phases. No orbit, phase, or ambient decay certificate is assumed. -/
theorem exists_trineHeight_uniform_nativeTranslationPhase
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (D : StripData trineProductForm),
      (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
      (∀ k : Bool × Bool,
        ∃ U : Set P, IsOpen U ∧ globalArcEndPoint k.1 k.2 ∈ U ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace Iₛ p,
            D.complexStructure.tangentEndomorphism (t, p) v = triangleProductStructure p v) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
      ∀ (T : StripProductTransport (trineSpatialIndexedMap u.map)) (δ : ℝ), 0 < δ → δ < γ →
        let planes := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
        let g := trineSpatialResidualPrincipal u.map D
        let f := trineSpatialResidualZeroth u.map D
        ∀ (S : SpatialStripTube Iₛ (M := P) δ planes),
          S.compactTube = trineSpatialCompactTube u.map T →
        ∀ (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U), b ∈ boundedCompositionDomain U →
          (∀ w ∈ Floer.closedStrip, b w = trineSpatialResidualJetAt u.map T w) →
        ∀ (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
          (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
        ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ)
          (F : ℝ → Maps → ℝ) (r : ℝ),
          (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
            stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
              (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
          orbit ≠ 0 ∧ S.spatialLinearization b U hU g f hG hF orbit = 0 ∧ slice orbit = 1 ∧
          0 < r ∧ Continuous (uncurry F) ∧
          Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ F a p.2) p.1) ∧
          (∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a) ∧
          F 0 u.map = 0 ∧ HasDerivAt (fun a ↦ F a u.map) 1 0 ∧
          (∀ a m, F a m = F 0 (compactStripShift a m)) ∧
          ∀ b' ∈ S.region, dist (S.map b') u.map < r → F 0 (S.map b') = slice b' := by
  obtain ⟨γ, hγ, hEnds⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨γ, hγ, fun D hH hround input output u hu T δ hδ hδγ ↦ ?_⟩
  dsimp only
  intro S hTube b U hU hBg hJet hG hF
  let rate := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrγ : rate < γ := by dsimp [rate]; linarith
  have hr : 0 < rate := hδ.trans hδr
  have hDecay := hEnds D hH hround input output u rate hr hrγ
  obtain ⟨o₀, i₀, hx⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨o₁, i₁, hy⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  let a (out : Bool) := if out then globalArcEndPoint o₁ i₁ else globalArcEndPoint o₀ i₀
  have ha (out : Bool) (t : ChordInterval) : (if out then output else input).val t = a out := by
    cases out
    · exact hx t
    · exact hy t
  obtain ⟨orbit, hRaw, hNonzero, hKernel⟩ :=
    exists_trineSpatialNativeTranslationOrbit_of_decay u T hu hδr hr hDecay a ha
      S hTube b U hU hBg hJet hG hF
  obtain ⟨slice, F, r, hr, hFC, hDC, hDiff, hF₀, hDeriv, hShift, hRead, hNorm⟩ :=
    exists_trineSpatialNativePhaseSlice u T S hTube hu
  exact ⟨orbit, slice, F, r, hRaw, hNonzero, hKernel, hNorm orbit hRaw,
    hr, hFC, hDC, hDiff, hF₀, hDeriv, hShift, hRead⟩

end JainFirst.Pairwise.TrineAmbient
