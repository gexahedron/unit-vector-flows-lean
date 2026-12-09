module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationTrace
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationDecay
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationKernel
public import JainFirst.Native.StripAnalysis.Translation
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The completed central translation vector of the actual graph chart

The original raw weighted jet is a nonzero native state. A normalized
bounded functional reads it, and the true spatial linearization
annihilates it by the pointwise differentiated physical equation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "Width" => Icc (0 : ℝ) 1
local notation "ι" => sphereProductInclusion D
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At a nonstationary central strip, the same realized spatial chart
has its actual translation in the kernel and normalized by a bounded
real slice functional. The jet and operator use the literal native weight. -/
theorem exists_roundGraphSpatialTranslationOrbit_of_ambientChordJets
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hHamiltonian : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    {input output : HamiltonianChord (I := Iₛ) A (L X) (L Y)} (u : Strip A input output) (hu : u.Nonstationary)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
      (HeightGraphStripMap.ofStrip G X Y u)))
    {δ rate : ℝ} (hrate : δ < rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
        C * Real.exp (-rate * |s|))
    (S : SpatialStripTube Iₛ (M := P) δ
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U) (hBg : b ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, b w = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T w)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u) A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u) A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hChart : (S.spatialSectionChart b U hU
      (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u) A.complexStructure)
      (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u) A.complexStructure) hG hF A
      input output).SectionRealized A input output (B X) (B Y)) :
    let v := HeightGraphStripMap.ofStrip G X Y u
    let planes := roundGraphSpatialPlanes G φ v T
    let g := roundGraphSpatialPrincipal G φ v A.complexStructure
    let f := roundGraphSpatialZerothResidual G φ v A.complexStructure
    ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 ∧ S.spatialLinearization b U hU g f hG hF orbit = 0 := by
  let v := HeightGraphStripMap.ofStrip G X Y u
  let planes := roundGraphSpatialPlanes G φ v T
  let g := roundGraphSpatialPrincipal G φ v A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ v A.complexStructure
  let ξ := roundGraphSpatialTranslationField G φ v T
  let e (z : Point) : TangentSpace Iₛ (stripMap u.map z) ≃L[ℝ] Fibre := (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
  let w := fun z : Point ↦ e z (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))
  have hξ := contDiffOn_roundGraphSpatialTranslationField G φ v T
  have hPhys : EqOn ξ w openStrip := fun z hz ↦
    roundGraphSpatialTranslationField_eq_mfderiv G φ v T S hTube hz
  have hplanes := roundGraphSpatialTranslationField_mem_planes G φ v T S hTube A input output
    b U hU hG hF hChart
  obtain ⟨C, R, _, _, hDecay⟩ :=
    exists_roundGraphSpatialTranslationField_decay_of_ambientChordJets G φ A u T b hJet rate hEnd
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
    roundGraphSpatialTranslationField_linearized_eq_zero G φ A hHamiltonian u T S hTube b hJet hs
  rw [map_smul, map_smul, ← smul_add, ← smul_add, hK, smul_zero]

end JainFirst.Floer.V4

