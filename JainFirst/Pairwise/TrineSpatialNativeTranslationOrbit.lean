module

public import JainFirst.Pairwise.TrineSpatialNativeTranslationTrace
public import JainFirst.Pairwise.TrineSpatialNativeTranslationDecay
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Pairwise.TrineSpatialNativeTranslationKernel
public import JainFirst.Pairwise.TrineSpatialSection
public import JainFirst.Native.StripAnalysis.Translation
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual completed translation kernel of the trine chart

The original raw weighted jet is a nonzero native state. A normalized
bounded functional reads it, and the true spatial linearization
annihilates it by the pointwise differentiated physical equation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 125000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "ι" => trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- At a nonstationary central strip, the same realized spatial chart
has its actual translation in the kernel and normalized by a bounded
real slice functional. The jet and operator use the literal native weight. -/
theorem exists_trineSpatialNativeTranslationOrbit_of_ambientChordJets
    (hu : u.Nonstationary)
    {δ rate : ℝ} (hrate : δ < rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
        C * Real.exp (-rate * |s|))
    (S : SpatialStripTube Iₛ (M := P) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U) (hBg : b ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, b w = trineSpatialResidualJetAt u.map T w)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map D)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map D)
      (U ×ˢ ball (0 : Fibre) S.radius)) :
    let planes := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
    let g := trineSpatialResidualPrincipal u.map D
    let f := trineSpatialResidualZeroth u.map D
    ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 ∧ S.spatialLinearization b U hU g f hG hF orbit = 0 := by
  let planes := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let ξ := trineSpatialNativeTranslationField u T
  let e (z : Point) : TangentSpace Iₛ (stripMap u.map z) ≃L[ℝ] Fibre := (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
  let w := fun z : Point ↦ e z (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))
  have hξ := contDiffOn_trineSpatialNativeTranslationField u T
  have hPhys : EqOn ξ w openStrip := fun z hz ↦
    trineSpatialNativeTranslationField_eq_mfderiv u T S hTube hz
  have hplanes := trineSpatialNativeTranslationField_mem_planes u T S hTube
  obtain ⟨C, R, _, _, hDecay⟩ :=
    exists_trineSpatialNativeTranslationField_decay_of_ambientChordJets u T b hJet rate hEnd
  have hDecay' : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0), fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
        C * Real.exp (-(rate * |z.1|)) := by simpa only [neg_mul] using hDecay
  obtain ⟨orbit, slice, hRaw, hNonzero, hSlice⟩ :=
    exists_strip_translation_slice_of_exp_decay u hu hrate planes 4 (by norm_num) e ξ hξ hPhys hplanes hDecay'
  refine ⟨orbit, slice, hRaw, hNonzero, hSlice, ?_⟩
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hRawξ : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν] stripJet δ ξ := by
    filter_upwards [hRaw, ae_restrict_mem hopen.measurableSet] with z hz hs
    have hlocal : ∀ᶠ q in 𝓝 z, q ∈ openStrip := hopen.mem_nhds hs
    have he : w =ᶠ[𝓝 z] ξ := hlocal.mono fun _ hw ↦ (hPhys hw).symm
    rw [hz]
    change stripJet δ w z = stripJet δ ξ z
    rw [stripJet, stripJet, he.self_of_nhds, he.fderivWithin_eq_of_nhds]
  apply Lp.ext
  filter_upwards [S.spatialLinearization_ae b U hU g f hG hF hBg orbit, hRawξ, ae_restrict_mem hopen.measurableSet,
    Lp.coeFn_zero Fibre 4 ν] with z hz hj hs hzero
  rw [hz, hj, hzero]
  let ρ := Real.exp (δ * |z.1|)
  change ρ • fderivWithin ℝ ξ closedStrip z (1, 0) +
    g (b z, 0) (ρ • fderivWithin ℝ ξ closedStrip z (0, 1)) +
    fderiv ℝ (fun q : Fibre ↦ f (b z, q)) 0 (ρ • ξ z) = 0
  have hK : fderivWithin ℝ ξ closedStrip z (1, 0) +
      g (b z, 0) (fderivWithin ℝ ξ closedStrip z (0, 1)) +
      fderiv ℝ (fun q : Fibre ↦ f (b z, q)) 0 (ξ z) = 0 :=
    trineSpatialNativeTranslationField_linearized_eq_zero u T S hTube b hJet hs
  rw [map_smul, map_smul, ← smul_add, ← smul_add, hK, smul_zero]

/-- Actual native end asymptotics at constant chords construct the weighted
translation kernel vector of the original trine section. Ambient jet decay
and trace membership are conclusions of the preceding geometric results. -/
theorem exists_trineSpatialNativeTranslationOrbit_of_decay
    (hu : u.Nonstationary) {δ rate : ℝ} (hrate : δ < rate) (hRate : 0 < rate)
    (hDecay : ExponentialChordAsymptotics D u rate)
    (a : Bool → TrineProduct) (ha : ∀ out t, (if out then output else input).val t = a out)
    (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U) (hBg : b ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, b w = trineSpatialResidualJetAt u.map T w)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map D)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map D)
      (U ×ˢ ball (0 : Fibre) S.radius)) :
    let planes := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
    let g := trineSpatialResidualPrincipal u.map D
    let f := trineSpatialResidualZeroth u.map D
    ∃ orbit : StripW1p δ planes 4,
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ S.spatialLinearization b U hU g f hG hF orbit = 0 := by
  obtain ⟨orbit, _, hRaw, hNonzero, _, hKernel⟩ :=
    exists_trineSpatialNativeTranslationOrbit_of_ambientChordJets u T hu hrate
      (exists_trineSpatialAmbientChordJets_of_decay u hRate hDecay a ha)
      S hTube b U hU hBg hJet hG hF
  exact ⟨orbit, hRaw, hNonzero, hKernel⟩

end JainFirst.Pairwise.TrineAmbient
