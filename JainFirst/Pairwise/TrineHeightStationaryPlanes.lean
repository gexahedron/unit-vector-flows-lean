module

public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.TrineFrozenDiscNeighbourhoods
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import JainFirst.Native.BlockF2CompatibleStripInverse
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.Generators2Tangents
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes

/-!
# Stationary boundary planes for the first-sphere height

The literal trine and equator inclusions, transported by the actual height
flow, give complementary Lagrangian planes in a normalized chord chart.
The completed constant Cauchy--Riemann operator on these planes has a
bounded inverse at every sufficiently small exponential weight.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm

/-- The native strip branes carry the actual Lagrangian embeddings. -/
theorem trineArcBrane_lagrangian (side : Bool) :
    ambientForm_nondegenerate.IsLagrangianEmbedding (B side).model (B side).embedding :=
  frozenDiscLabel_lagrangian (finTwoEquiv.symm side)

section Height

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
  (hε : 0 < ε) (hπ : ε < Real.pi)

include hH hε hπ

/-- Native nondegeneracy for the explicit height on the actual two inclusions. -/
theorem prescribedHeight_nativeNondegenerate :
    NondegeneratePair (I₀ := (B false).model) (I₁ := (B true).model)
      D ambientForm_nondegenerate (B false).embedding (B true).embedding
      (chordFlow D 0) := by
  have h₀ := trineArcBrane_lagrangian false
  have h₁ := trineArcBrane_lagrangian true
  refine nondegeneratePair_chordFlow D ambientForm_nondegenerate _ _ h₀ h₁
    (by simp [trineArcBrane, Module.finrank_prod]) ?_
  apply (nondegenerateChordEndpoints_iff_disjoint D ambientForm_nondegenerate _ _
    (h₀.isImmersion.contMDiff.mdifferentiable (by simp))
    (h₁.isImmersion.contMDiff.mdifferentiable (by simp))
    (h₀.isImmersion.mfderiv_injective (by simp))
    (h₁.isImmersion.mfderiv_injective (by simp))).2
  intro p hp
  change chordFlow D 0 1 ((B false).embedding p.1) = (B true).embedding p.2 at hp
  let c : HamiltonianChord D globalTrine globalEquators :=
    chordOfInitialPoint D ambientForm_nondegenerate
      ⟨(B false).embedding p.1, p.1.property, by
        change chordFlow D 0 1 ((B false).embedding p.1) ∈ globalEquators
        rw [hp]
        exact p.2.property⟩
  have hstart : c.val chordStart = (B false).embedding p.1 := by
    simp [c, chordOfInitialPoint]
  have hfinish : c.val chordFinish = (B true).embedding p.2 := hp
  rw [disjoint_iff_inf_le]
  rintro v ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let w := mfderiv (B false).model I₃ (B false).embedding p.1 a
  have hw₀ : (B false).TangentAt (c.val chordStart) w := by
    rw [hstart, tangentAt_iff_mem_tangent (B false) h₀.isEmbedding.injective p.1 rfl]
    exact ⟨a, rfl⟩
  have hw₁ : (B true).TangentAt (c.val chordFinish)
      (mfderiv I₃ I₃ (chordFlow D 0 1) (c.val chordStart) w) := by
    rw [hstart, hfinish,
      tangentAt_iff_mem_tangent (B true) h₁.isEmbedding.injective p.2 rfl]
    exact ⟨b, hb.trans ha.symm⟩
  have hw := prescribedHeightChord_nondegenerate D ε hH hε hπ c w hw₀ hw₁
  change v = 0
  exact ha.symm.trans (by
    change mfderiv I₃ I₃ (chordFlow D 0 1) ((B false).embedding p.1) w = 0
    rw [hw, map_zero])

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

/-- A normalized simultaneous chart for every actual height chord. -/
theorem exists_normalized_prescribedHeightChordChart
    (g : HamiltonianChord D globalTrine globalEquators) :
    ∃ (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
      (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ TrineArcFibre),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ := by
  have hA : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hB : range (B true).embedding = globalEquators := trineArcBrane_support true
  let g' : HamiltonianChord D (range (B false).embedding) (range (B true).embedding) :=
    ⟨g.val, hA.symm ▸ g.property.1, hB.symm ▸ g.property.2.1, g.property.2.2⟩
  obtain ⟨χ, Q, hx, hzero, _, _, _, h₀, h₁, _⟩ :=
    exists_chordFlow_endDarbouxChart D hω
      (prescribedHeight_nativeNondegenerate D ε hH hε hπ) g'
  obtain ⟨ψ, hx', U, _, hψ₀, hframe, hplanes⟩ :=
    exists_normalized_partialChart χ hx hzero (tangentSpaceCastModel I₃ (g.val chordStart))
  refine ⟨ψ, hx', (boundaryPlane _).map U.toLinearMap, Q.map U.toLinearMap,
    hψ₀, hframe, ?_, ?_⟩
  · rw [← hA]
    exact hplanes _ _ h₀
  · rw [← hB]
    exact hplanes _ _ h₁

/-- The round complex structure in the native tangent model at the chord. -/
def prescribedHeight_stationaryStructure
    (g : HamiltonianChord D globalTrine globalEquators) : AlmostComplexStructure TrineArcFibre :=
  (triangleProductStructure.almostComplexStructureAt (g.val chordStart)).transport
    (tangentSpaceCastModel I₃ (g.val chordStart)).toLinearEquiv

/-- The chart's boundary images are the actual complementary Lagrangian planes. -/
theorem prescribedHeight_normalizedChart_complementaryLagrangians
    (g : HamiltonianChord D globalTrine globalEquators)
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart))
    {Q₀ Q₁ : Submodule ℝ TrineArcFibre}
    (hQ₀ : ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀)
    (hQ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁) :
    let Ω := (ambientForm_nondegenerate.symplecticFormAt (g.val chordStart)).transport
      (tangentSpaceCastModel I₃ (g.val chordStart)).toLinearEquiv
    IsCompl Q₀ Q₁ ∧ Ω.IsLagrangian Q₀ ∧ Ω.IsLagrangian Q₁ ∧
      Ω.Compatible (prescribedHeight_stationaryStructure D g) := by
  let x := g.val chordStart
  let j₀ := (B false).embedding
  let j₁ := chordFlow D 1 0 ∘ (B true).embedding
  have hnd := prescribedHeight_nativeNondegenerate D ε hH hε hπ
  have hA : range j₀ = globalTrine := trineArcBrane_support false
  have hB : range (B true).embedding = globalEquators := trineArcBrane_support true
  have hB' : range j₁ = chordFlow D 0 1 ⁻¹' globalEquators := by
    rw [chordFlowReverse_range D hω, hB]
  have hP₀ : ψ.toOpenPartialHomeomorph.IsImage (range j₀) Q₀ := hA.symm ▸ hQ₀
  have hP₁ : ψ.toOpenPartialHomeomorph.IsImage (range j₁) Q₁ := hB'.symm ▸ hQ₁
  obtain ⟨a, ha⟩ : x ∈ range j₀ := hA.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (B true).embedding := hB.symm ▸ g.property.2.1
  have hab : chordFlow D 0 1 (j₀ a) = (B true).embedding b := by
    rw [ha, hb]
    exact chord_eq_flow D ambientForm_nondegenerate g chordFinish
  have hab' : j₀ a = j₁ b := by
    change j₀ a = chordFlow D 1 0 ((B true).embedding b)
    rw [← hab, chordFlow_trans D ambientForm_nondegenerate, chordFlow_self]
  have hxc : j₀ a ∈ ψ.source := ha ▸ hx
  have h := adaptedChart_complementary_lagrangian_planes ambientForm_nondegenerate hnd.1
    (chordFlowReverse_lagrangianEmbedding D hω hnd.2.1 1) hab'
    (chordFlowReverse_tangent_isCompl D hω hnd a b hab) ψ hxc hP₀ hP₁
  dsimp only at h
  rw [partialChartFrame_eq_of_eq ψ hxc hx ha, hF] at h
  let S (y : TrineProduct) : SymplecticForm TrineArcFibre := ambientForm_nondegenerate.symplecticFormAt y
  have hs : S (j₀ a) = S x := congrArg S ha
  change (ambientForm_nondegenerate.symplecticFormAt (j₀ a) : SymplecticForm TrineArcFibre) =
    ambientForm_nondegenerate.symplecticFormAt x at hs
  rw [hs] at h
  exact ⟨h.1, h.2.1, h.2.2,
    (triangleProductStructure_compatible.compatibleAt x).transport
      (tangentSpaceCastModel I₃ x).toLinearEquiv⟩

omit hH hε hπ in
/-- The actual nonlinear chart coefficient has this constant value at its center. -/
theorem prescribedHeight_normalizedChart_structure_zero
    (g : HamiltonianChord D globalTrine globalEquators)
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hx : g.val chordStart ∈ ψ.source) (h0 : ψ (g.val chordStart) = 0)
    (hF : partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart)) :
    triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph 0 =
      (prescribedHeight_stationaryStructure D g).toLinearMap.toContinuousLinearMap := by
  rw [partialChartStructure_center_of_frame _ ψ hx h0 _ hF]
  apply ContinuousLinearMap.ext
  intro v
  let x := g.val chordStart
  let e := tangentSpaceCastModel I₃ x
  change e (triangleProductStructure.toEndomorphism x (e.symm v)) =
    (prescribedHeight_stationaryStructure D g) v
  rw [prescribedHeight_stationaryStructure, AlmostComplexStructure.transport_apply]
  change e (triangleProductStructure.toEndomorphism x (e.symm v)) =
    e (triangleProductStructure.almostComplexStructureAt x (e.symm v))
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A bounded inverse on the completed weighted strip space for the actual planes. -/
theorem exists_prescribedHeightChart_smallWeight_principal_isInvertible
    (g : HamiltonianChord D globalTrine globalEquators)
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart))
    {Q₀ Q₁ : Submodule ℝ TrineArcFibre}
    (hQ₀ : ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀)
    (hQ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      (Native.Slice.Block.stripConstantPrincipal
        (prescribedHeight_stationaryStructure D g).toLinearMap.toContinuousLinearMap
        δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  obtain ⟨hcomp, hL₀, hL₁, hJ⟩ :=
    prescribedHeight_normalizedChart_complementaryLagrangians D ε hH hε hπ g ψ hx hF hQ₀ hQ₁
  exact Native.Slice.Block.exists_smallWeight_stripConstantPrincipal_isInvertible
    hJ hL₀ hL₁ hcomp.disjoint

end Height

end JainFirst.Pairwise.TrineAmbient
