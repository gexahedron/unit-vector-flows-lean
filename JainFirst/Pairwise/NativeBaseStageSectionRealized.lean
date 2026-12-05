module

public import JainFirst.Pairwise.NativeBaseStageComplexCoordinates
public import JainFirst.Pairwise.OrdinaryStageBaseFrameBounds
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedTrace
public import JainFirst.Pairwise.NativeBaseStageMapVariation
public import JainFirst.Floer.V4.PairExistence.StationaryStripTrace
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart

/-! A genuine native physical section chart on the original base product.
All fields use ONE family of original local charts and ONE choice of
their tube radii, at the retained original analysis weight. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients OrdinaryStageBase TrineReindex NativeInterface.V2
open JainFirst.Unconditional.PSS TrineAmbient

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance baseStageSectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (δ : ℝ)
    (datum : V → StripData trineProductForm)
    (input output : ∀ v, HamiltonianChord (datum v) globalTrine globalEquators)
    (c : ∀ v, StripSectionChart (datum v) (input v) (output v) 4 δ)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "P" => (fun v ↦ (c v).planes)
local notation "X" => StripW1p δ (baseStripPlanes G φ P) 4
local notation "X₀" v:max => StripW1p δ (c v).planes 4
local notation "Datum" => vertexProductStripData G φ datum
local notation "Chord" => HamiltonianChord Datum G.vertexConstraint (edgeStage (∅ : Finset E))
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane (∅ : Finset E)
local notation "f" => (fun v ↦ (c v).map)
local notation "frames" => (fun v ↦ (c v).frame)
local notation "sections" => (fun v ↦ (c v).sectionMap)
local notation "cores" => (fun v ↦ (c v).core)
local notation "regions" => (fun v ↦ (c v).region)
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ

/-- Every field belongs to the SAME original local-chart product. -/
def baseProductSectionChart (r : V → ℝ) (hr : ∀ v, 0 < r v) (i o : Chord) :
    StripSectionChart Datum i o 4 δ where
  planes := baseStripPlanes G φ P
  region := baseStripNormalizedRegion G φ r hr δ P 4 regions
  core := baseStripNormalizedRegion G φ r hr δ P 4 cores
  map := baseStripNormalizedMap G φ r hr δ P 4 f
  frame := baseStripNormalizedFrame G φ r hr δ P 4 f frames
  sectionMap := baseStripNormalizedSection G φ r hr δ P 4 sections

/-- All original native SectionRealized clauses hold for one constructed
graph chart, with the original vertex and empty-stage brane presentations. -/
theorem exists_baseProductSectionChart_realized (hδ : 0 < δ)
    (hLocal : ∀ v, (c v).SectionRealized (datum v) (input v) (output v)
      (trineArcBrane false) (trineArcBrane true))
    (center : ∀ v, X₀ v) (hcenter : ∀ v, center v ∈ (c v).core) (i o : Chord) :
    ∃ (r : V → ℝ) (hr : ∀ v, 0 < r v),
      (baseProductSectionChart G φ δ datum input output c r hr i o).SectionRealized
        Datum i o B₀ B₁ := by
  classical
  have ho := fun v ↦ (hLocal v).2.2.2.2.1
  have hsub := fun v ↦ (hLocal v).2.2.2.2.2.1
  have hdense := fun v ↦ (hLocal v).2.2.2.2.2.2.1
  have hsmooth := fun v ↦ (hLocal v).2.2.2.2.2.2.2.1
  have htube := fun v ↦ (hLocal v).2.2.2.2.2.2.2.2.1
  have hphysical := fun v ↦ (hLocal v).2.2.2.2.2.2.2.2.2.1
  have hlower := fun v ↦ (hLocal v).2.2.2.2.2.2.2.2.2.2.1
  have hupper := fun v ↦ (hLocal v).2.2.2.2.2.2.2.2.2.2.2.1
  have hvariation := fun v ↦ (hLocal v).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnorm := fun v ↦ (hLocal v).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hT (v : V) : TubularChartRealization
      (I := ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      baseClosedComplexStrip complexStripMeasure 4 (baseStripComplexRaw δ)
      (ContinuousLinearMap.id ℝ _) stripComplexJets (fun _ ↦ (0 : Fin 0 → ℝ))
      (c v).region (c v).core (fun b z ↦ stripMap ((c v).map b) (z.re,z.im)) := by
    obtain ⟨J,hJ,hT⟩ := htube v
    rw [complexJets_eq_canonical J hJ] at hT
    exact hT
  obtain ⟨r,hr,hTube⟩ := exists_baseStripNormalized_tubularChartRealization G φ δ P 4
    regions cores f center (fun v ↦ hsub v (hcenter v)) hT
  have hCore := baseStripNormalizedRegion_core G φ r hr δ P 4 cores regions hsub hdense
  obtain ⟨B,hB,hBounds⟩ := baseStripNormalizedFrame_bounds G φ r hr δ P 4
    f frames regions Floer.closedStrip hnorm
  refine ⟨r,hr,graphBranes_support G φ Floer.V2.Label.vertex,nativeStageBrane_support ∅,
    ?_,hδ,isOpen_baseStripNormalizedRegion G φ r hr δ P 4 regions ho,hCore.1,hCore.2,
    baseStripNormalizedSection_contDiffOn G φ r hr δ P 4 sections regions hsmooth,
    ⟨stripComplexJets,stripComplexJets_ae_eq,hTube⟩,?_,?_,?_,
    strip_growing_trace_acceptance δ (baseStripPlanes G φ P) hδ.le,?_,B,hB,hBounds⟩
  · norm_num [NativeInterface.AdmissibleExponent]
  · intro x hx
    have hs := fun v ↦ (hphysical v _ (hx v (mem_univ v))).1
    refine ⟨assembleMapC_smooth e (fun v ↦ piMap_smooth (hs v)),?_⟩
    exact baseStripNormalizedSection_residual G φ r hr δ P 4 datum f frames sections x hs
      (fun v ↦ (hphysical v _ (hx v (mem_univ v))).2)
  · intro x hx s w
    have h := baseStripNormalizedFrame_boundary G φ r hr δ P 4 f frames x false s
      (fun v u ↦ hlower v _ (hx v (mem_univ v)) s u)
    simpa [baseProductSectionChart, mixedStageBoundaryBrane] using h w
  · intro x hx s w
    have h := baseStripNormalizedFrame_boundary G φ r hr δ P 4 f frames x true s
      (fun v u ↦ hupper v _ (hx v (mem_univ v)) s u)
    simpa [baseProductSectionChart, mixedStageBoundaryBrane] using h w
  · intro x hx ξ η hξ hraw z hz
    exact baseNormalizedMap_hasMFDerivAt_variation G φ r hr δ P
      f frames cores hvariation x hx ξ η hξ hraw z hz

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseProductSectionChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseProductSectionChart

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseProductSectionChart_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseProductSectionChart_realized
