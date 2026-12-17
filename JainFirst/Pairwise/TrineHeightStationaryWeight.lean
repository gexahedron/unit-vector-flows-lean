module

public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineHeightData
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Ends

/-!
# A stationary weight chosen before the almost complex structure

In normalized charts the two coordinate planes depend only on the actual
height flow and the embedded branes. The completed inverse therefore has
one positive weight interval for every datum with the prescribed Hamiltonian.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

/-- Normalizing the center frame fixes both actual coordinate boundary planes. -/
theorem trineChord_normalizedChart_planes_unique (D : StripData trineProductForm)
    (g : HamiltonianChord D globalTrine globalEquators)
    (ψ χ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hψ : g.val chordStart ∈ ψ.source) (hχ : g.val chordStart ∈ χ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hψ = partialChartFrame χ (g.val chordStart) hχ)
    {Q₀ Q₁ Q₀' Q₁' : Submodule ℝ TrineArcFibre}
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁)
    (hχ₀ : χ.toOpenPartialHomeomorph.IsImage globalTrine Q₀')
    (hχ₁ : χ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁') :
    Q₀ = Q₀' ∧ Q₁ = Q₁' := by
  let x := g.val chordStart
  let j₀ := (B false).embedding
  let j₁ := chordFlow D 1 0 ∘ (B true).embedding
  have hA : range j₀ = globalTrine := trineArcBrane_support false
  have hB : range (B true).embedding = globalEquators := trineArcBrane_support true
  have hB' : range j₁ = chordFlow D 0 1 ⁻¹' globalEquators := by
    rw [chordFlowReverse_range D isSymplectic_trineProductForm, hB]
  obtain ⟨a, ha⟩ : x ∈ range j₀ := hA.symm ▸ g.property.1
  have hx₁ : x ∈ chordFlow D 0 1 ⁻¹' globalEquators := by
    change chordFlow D 0 1 x ∈ globalEquators
    exact chord_eq_flow D ambientForm_nondegenerate g chordFinish ▸ g.property.2.1
  obtain ⟨b, hb⟩ : x ∈ range j₁ := hB'.symm ▸ hx₁
  have hs₀ := trineArcBrane_isSmoothEmbedding false
  have hs₁ := chordFlowReverse_lagrangianEmbedding D isSymplectic_trineProductForm
    (trineArcBrane_lagrangian true) 1
  have hψa : j₀ a ∈ ψ.source := ha ▸ hψ
  have hχa : j₀ a ∈ χ.source := ha ▸ hχ
  have hψb : j₁ b ∈ ψ.source := hb ▸ hψ
  have hχb : j₁ b ∈ χ.source := hb ▸ hχ
  have h₀ := adaptedChart_frame_tangent hs₀ hψa (hA.symm ▸ hψ₀)
  have h₀' := adaptedChart_frame_tangent hs₀ hχa (hA.symm ▸ hχ₀)
  have h₁ := adaptedChart_frame_tangent hs₁.isSmoothEmbedding hψb (hB'.symm ▸ hψ₁)
  have h₁' := adaptedChart_frame_tangent hs₁.isSmoothEmbedding hχb (hB'.symm ▸ hχ₁)
  rw [partialChartFrame_eq_of_eq ψ hψa hψ ha, hF,
    ← partialChartFrame_eq_of_eq χ hχa hχ ha] at h₀
  rw [partialChartFrame_eq_of_eq ψ hψb hψ hb, hF,
    ← partialChartFrame_eq_of_eq χ hχb hχ hb] at h₁
  exact ⟨h₀.symm.trans h₀', h₁.symm.trans h₁'⟩

/-- One positive weight threshold works before choosing the datum, the chord,
or the normalized simultaneous chart. The Hamiltonian is the explicit height. -/
theorem exists_trineHeight_uniform_smallWeight_principal_isInvertible
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ η > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
      (g : HamiltonianChord D globalTrine globalEquators)
      (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
      (hx : g.val chordStart ∈ ψ.source),
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) →
      ∀ {Q₀ Q₁ : Submodule ℝ TrineArcFibre},
        ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ →
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ →
        ∀ δ : ℝ, |δ| < η →
          (Native.Slice.Block.stripConstantPrincipal
            (prescribedHeight_stationaryStructure D g).toLinearMap.toContinuousLinearMap
            δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  classical
  let R := heightData ε
  let hR := heightData_hamiltonian ε
  let c (b : Bool × Bool) := prescribedHeightChord R ε hR b.1 b.2
  choose χ hχ Q₀' Q₁' h0 hframe hL₀ hL₁ using
    fun b : Bool × Bool ↦ exists_normalized_prescribedHeightChordChart R ε hR hε hπ (c b)
  choose η hη hinv using fun b : Bool × Bool ↦
    exists_prescribedHeightChart_smallWeight_principal_isInvertible R ε hR hε hπ
      (c b) (χ b) (hχ b) (hframe b) (hL₀ b) (hL₁ b)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty η,
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun b _ ↦ hη b), ?_⟩
  intro D hH g ψ hx hF Q₀ Q₁ hQ₀ hQ₁ δ hδ
  obtain ⟨b, rfl⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective g
  have hflow : chordFlow D 0 1 = chordFlow R 0 1 := by
    rw [prescribedHeight_chordFlow D ε hH, prescribedHeight_chordFlow R ε hR]
  have hχ₁ : (χ b).toOpenPartialHomeomorph.IsImage
      (chordFlow D 0 1 ⁻¹' globalEquators) (Q₁' b) := by
    rw [hflow]
    exact hL₁ b
  obtain ⟨rfl, rfl⟩ := trineChord_normalizedChart_planes_unique D
    (prescribedHeightChord D ε hH b.1 b.2) ψ (χ b) hx (hχ b)
    (hF.trans (hframe b).symm) hQ₀ hQ₁ (hL₀ b) hχ₁
  exact hinv b δ (hδ.trans_le (Finset.inf'_le η (Finset.mem_univ b)))

end JainFirst.Pairwise.TrineAmbient
