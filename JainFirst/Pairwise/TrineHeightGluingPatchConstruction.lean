module

public import JainFirst.Pairwise.TrineSpatialGluingPatchActual
public import JainFirst.Pairwise.TrineHeightGluingSpliceTube
import all JainFirst.Pairwise.TrineHeightGluingSpliceTube
public import JainFirst.Pairwise.TrineSpatialGluingTrace
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTube
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTrace
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.GluingSpliceComparison

/-!
# Uniform actual trine patch and cut maps

The physical fixed-alignment splice construction and compact frame
bounds are combined here. Both maps act on the actual moving trace
spaces; their composition partitions the whole equation space exactly,
and their operator norms are independent of the neck length.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.StripGluing
open TauCeti.Floer (contDiff_pregluingCutoff pregluingCutoff pregluingCutoff_of_le_neg_one
  pregluingCutoff_of_one_le)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8900000
set_option synthInstance.maxHeartbeats 160000

local notation "Target" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "hσ" => isSymplectic_trineProductForm
local notation "Brane" b => stripLabels globalTrine globalEquators b
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) Target Fibre ∞

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ}

/-- The actual two component tubes, a common aligned chart, and their
original bounded feature jets supply the full uniform three-piece
patch construction on the actual fixed-radius pregluing tube. -/
theorem exists_trineHeight_actual_uniform_gluingPatches
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (A : StripData trineProductForm)
    (hH : ∀ t p, A.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    {input middle output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A middle output) (v : Strip A input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (U : StripProductTransport (trineSpatialIndexedMap v.map))
    (S₀ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (S₁ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes v.map U (trineSpatialStripEdges v)))
    (h₀ : S₀.compactTube = trineSpatialCompactTube u.map T)
    (h₁ : S₁.compactTube = trineSpatialCompactTube v.map U)
    (hδ : 0 ≤ δ) (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
    (hx : middle.val chordStart ∈ ψ.source)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart))
    (eL eR : Fibre ≃L[ℝ] Fibre)
    (hMiddle : TrineGluingAlignedMiddle A u v T U ψ eL eR)
    (hLower : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' globalEquators) (B true))
    (hMap₀ : S₀.map 0 = u.map) (hMap₁ : S₁.map 0 = v.map)
    {rChart : ℝ} (hrChart : 0 < rChart) (hChart : ball (0 : Fibre) rChart ⊆ ψ.target)
    (rMax : ℝ) (hrMax : 0 < rMax)
    (background₀ background₁ : Point →ᵇ TrineSpatialJetFeatures)
    (hJet₀ : ∀ z ∈ Floer.closedStrip, background₀ z = trineSpatialResidualJetAt u.map T z)
    (hJet₁ : ∀ z ∈ Floer.closedStrip, background₁ z = trineSpatialResidualJetAt v.map U z)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ r > (0 : ℝ), r ≤ rMax ∧ ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ),
      ∀ᶠ ℓ : ℝ in atTop,
      let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
      let P := spatialSpliceModelPlanes (trineSpatialPlanes u.map T (trineSpatialStripEdges u))
        (trineSpatialPlanes v.map U (trineSpatialStripEdges v)) B ℓ
      let Q := chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ
      ∃ C : SpatialStripTube I₃ (M := Target) δ Q,
        C.radius = r ∧
        C.compactTube = chordFlowSplicedCompactTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ ∧
        EqOn C.tube (chordFlowSplicedTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ)
          (Floer.closedStrip ×ˢ univ) ∧
        EqOn (stripMap (C.map 0)) (chordFlowChartPreglue A (hσ) u v ψ ℓ) Floer.closedStrip ∧
        (∀ side s, ∀ x ∈ ball (0 : Fibre) r, x ∈ Q side s →
          C.tube ((s,time side),x) ∈ Brane side) ∧
        ∃ (b : ∀ i, StripFibreMap (P i) Q) (c : ∀ i, StripFibreMap Q (P i)),
          (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight ℓ i z.1 • spatialSpliceToWholeFrame eL eR J i z) ∧
          (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight ℓ i z.1 • spatialSpliceFromWholeFrame eL eR J i z) ∧
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point), ∀ x : Fibre,
            ∑ i, (b i).toFun z ((c i).toFun z x) = x) ∧
          ∀ i, ‖(b i).sourceMap 0 p‖ ≤ B₀ ∧ ‖(c i).targetMap p‖ ≤ B₁ := by
  obtain ⟨r,W,hr,hCap,hW,_heL,_heR,hDiff,hEnd,hFinite,hTubes⟩ :=
    exists_trineHeight_actual_spliceTube_of_alignment ε hε hπ A hH u v T U S₀ S₁ h₀ h₁
      hδ ψ B hx hFrame eL eR hMiddle hLower hUpper hMap₀ hMap₁ hrChart hChart rMax hrMax
  have hRead := hTubes.mono (fun ℓ h ↦ by
    obtain ⟨C,_hCr,_hCompact,_hEq,_hZero,_hDisplaced,hJ,_hPlane,_hBoundary⟩ := h
    exact fun z hz hs ↦ (hJ.2 z hz hs).1)
  have hPlane := hTubes.mono (fun ℓ h ↦ by
    obtain ⟨C,_hCr,_hCompact,_hEq,_hZero,_hDisplaced,_hJ,hPlane,_hBoundary⟩ := h
    exact hPlane)
  obtain ⟨B₀,hB₀,B₁,hB₁,hMaps⟩ := exists_trineSpatial_uniform_gluingPatches
    A u v T U S₀ S₁ ψ eL eR B background₀ background₁ hJet₀ hJet₁ hr hW hDiff hEnd
    (fun q hq ↦ (hFinite q hq 0 (mem_ball_self hr)).2) hRead hPlane p
  refine ⟨r,hr,hCap,B₀,hB₀,B₁,hB₁,?_⟩
  filter_upwards [hTubes,hMaps] with ℓ hTube hMap
  obtain ⟨C,hCr,hCompact,hEq,hZero,_hDisplaced,_hJ,_hPlane,hBoundary⟩ := hTube
  exact ⟨C,hCr,hCompact,hEq,hZero,hBoundary,hMap⟩

end JainFirst.Pairwise.TrineAmbient
