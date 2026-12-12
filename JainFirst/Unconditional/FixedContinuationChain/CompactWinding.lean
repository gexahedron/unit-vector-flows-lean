module

public import JainFirst.Unconditional.FixedContinuationChain.CompactBoundary
public import JainFirst.Unconditional.FixedContinuationChain.Telescope

/-! The signed Maslov number of the exact source minus its chain equals the difference of the horizontal angles. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactWindingFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)

open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

open Pairwise.NativeSelectedStageChainMaslovGeometry Pairwise.TrineThomChain
private theorem denseRange_stripParameter : DenseRange stripParameter := by
  have hc : _root_.IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩



namespace Measured

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high
local notation "Cl" => PolygonClass (TopCat.of Target) labels


theorem winding {N : ℕ} (m : Measured D n) (l : Fin (N+1) → Measured D n)
    (hu₀ : ∀ t, m.map (t,chordStart) ∈ low.support)
    (hu₁ : ∀ t, m.map (t,chordFinish) ∈ high.support)
    (hv₀ : ∀ i t, (l i).map (t,chordStart) ∈ low.support)
    (hv₁ : ∀ i t, (l i).map (t,chordFinish) ∈ high.support)
    (hP : Boundaries m.T labels pair edges m.P false true hu₀ hu₁)
    (hR : ∀ i, Boundaries (l i).T labels pair edges (l i).P false true (hv₀ i) (hv₁ i))
    {ref : Key → I → V → Fibre} {cost : Key → ℝ}
    (X : m.Framing ref cost) (Y : ∀ i, (l i).Framing ref cost)
    (ho : m.key false = (l 0).key false)
    (hi : m.key true = (l (Fin.last N)).key true)
    (hm : ∀ i : Fin N, (l i.castSucc).key true = (l i.succ).key false)
    (B : (PolygonClass.boundary (X := TopCat.of Target) labels).ker)
    (hB : B.val = signedSquareClass (Y := TopCat.of Target) labels false true m.map hu₀ hu₁ -
      ∑ i, signedSquareClass (Y := TopCat.of Target) labels false true (l i).map (hv₀ i) (hv₁ i)) :
    (compactMaslov low high h₀ h₁ B : ℝ) * (2 * Real.pi) =
      complexBoundaryAngle X.E X.hE - ∑ i, complexBoundaryAngle (Y i).E (Y i).hE := by
  let e := (m.corrected X.C (chordStart,chordStart)).symm
  let a : V ≃L[ℂ] FC :=
    modelComplexReadout e (inverse_complex X.reads (chordStart,chordStart))
  let D₀ := (RealV).map (a.toLinearMap.restrictScalars ℝ)
  have hD₀ : IsComplexRealForm D₀ :=
    isComplexRealForm_map_modelEquiv a (isMaximalTotallyReal_realSubspace (n := Fin (n+1)))
  obtain ⟨Q,hQ⟩ := (sphereProductComplexRealReference_isComplexRealForm D).exists_linearEquiv_map_eq hD₀
  let J := Q.toContinuousLinearEquiv
  have hJ : (sphereProductComplexRealReference D).map (J.toLinearMap.restrictScalars ℝ) = D₀ := hQ
  have hWind := closedLabelledThomWinding_signedSquare_chain_eq_boundaryAngles
    (X := TopCat.of Target) (ι := Bool) Core labels (fixedSection low high h₀ h₁)
    (CompactEndGauge.plane labels pair edges) (plane_real labels pair (sides_valid low high h₀ h₁) edges)
    (sphereProductComplexRealReference_isComplexRealForm D)
    (fixedSection_ray low high h₀ h₁) (fixedSection_continuous low high h₀ h₁)
    (fun i x ↦ ne_zero_of_mem_determinantSquareRay (fixedSection_ray low high h₀ h₁ i x))
    stripParameter denseRange_stripParameter false true m.map (fun i ↦ (l i).map)
    hu₀ hu₁ hv₀ hv₁ B hB
    (physical m.T a X.reads) (fun i ↦ physical (l i).T a (Y i).reads)
    (continuous_physical m.T a X.reads) (fun i ↦ continuous_physical (l i).T a (Y i).reads)
    (X.determinant_eq (Y 0) a ho) (X.determinant_eq (Y (Fin.last N)) a hi)
    (fun i ↦ (Y i.castSucc).determinant_eq (Y i.succ) a (hm i))
    (X.boundary a J) (fun i ↦ (Y i).boundary a J)
    (X.boundary_continuous a J) (fun i ↦ (Y i).boundary_continuous a J)
    (reference_plane m.T a X.reads false low h₀ _ hP.1 (X.boundary a J) (X.boundary_planes a J hJ))
    (reference_plane m.T a X.reads true high h₁ _ hP.2 (X.boundary a J) (X.boundary_planes a J hJ))
    (fun i ↦ reference_plane (l i).T a (Y i).reads false low h₀ _ (hR i).1
      ((Y i).boundary a J) ((Y i).boundary_planes a J hJ))
    (fun i ↦ reference_plane (l i).T a (Y i).reads true high h₁ _ (hR i).2
      ((Y i).boundary a J) ((Y i).boundary_planes a J hJ))
  simpa only [Framing.boundary_angle] using hWind

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
