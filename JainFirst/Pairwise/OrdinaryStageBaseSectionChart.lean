module

public import JainFirst.Pairwise.OrdinaryStageBaseDirectional
public import JainFirst.Pairwise.OrdinaryStageBaseFrameBounds
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedTrace
public import JainFirst.Floer.V4.PairExistence.StationaryStripTrace
import all JainFirst.NativeInterface.V2.Strips

/-! The full native weighted chart assembled from the local trine charts. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Unconditional.PSS TrineReindex NativeTorusWeights TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

open Floer.V4 JainFirst.Native.Slice.Block

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (δ : ℝ) (D : V → StripData trineProductForm)
  {l u : V → Set TrineProduct}
  (i o : ∀ a, HamiltonianChord (D a) (l a) (u a))
  {L U : Set (Dart E → UnitSphere)}
  (gi go : HamiltonianChord (vertexProductStripData G φ D) L U)
  (c : ∀ a, StripSectionChart (D a) (i a) (o a) 4 δ)

set_option quotPrecheck false
local notation "P" => (fun a ↦ (c a).planes)
local notation "B" => mixedStageBoundaryBrane G φ (∅ : Finset E)
local notation "C" => (fun a ↦ (c a).core)
local notation "R" => (fun a ↦ (c a).region)
local notation "M" => (fun a ↦ (c a).map)
local notation "F" => (fun a ↦ (c a).frame)
local notation "S" => (fun a ↦ (c a).sectionMap)

/-- The graph section uses the exact local radii, raw weighted source
and residuals in the original numbering. -/
def baseStripProductSectionChart (r : V → ℝ) (hr : ∀ a, 0 < r a) :
    StripSectionChart (vertexProductStripData G φ D) gi go 4 δ where
  planes := baseStripPlanes G φ P
  region := baseStripNormalizedRegion G φ r hr δ P 4 R
  core := baseStripNormalizedRegion G φ r hr δ P 4 C
  map := baseStripNormalizedMap G φ r hr δ P 4 M
  frame := baseStripNormalizedFrame G φ r hr δ P 4 M F
  sectionMap := baseStripNormalizedSection G φ r hr δ P 4 S

/-- All full-state realization fields assemble from genuine local charts,
at a shared weight, on the full product of their regions. -/
theorem exists_baseStripProductSectionChart_realized
    (hδ : 0 < δ) (hL : (B false).support = L) (hU : (B true).support = U)
    (center : ∀ a, StripW1p δ (c a).planes 4)
    (hc : ∀ a, center a ∈ (c a).region)
    (h : ∀ a, (c a).SectionRealized (D a) (i a) (o a) (trineArcBrane false)
      (trineArcBrane true)) :
    ∃ (r : V → ℝ) (hr : ∀ a, 0 < r a),
      (baseStripProductSectionChart G φ δ D i o gi go c r hr).SectionRealized
        (vertexProductStripData G φ D) gi go (B false) (B true) := by
  let htube a := (h a).2.2.2.2.2.2.2.2.1
  have ht a : TubularChartRealization (I := I₃) baseClosedComplexStrip complexStripMeasure 4
      (baseStripComplexRaw δ) (ContinuousLinearMap.id ℝ _) stripComplexJets
      (fun _ ↦ (0 : Fin 0 → ℝ)) ((c a).region) ((c a).core)
      (fun x z ↦ stripMap ((c a).map x) (z.re,z.im)) := by
    obtain ⟨j,hj,hjTube⟩ := htube a
    have he : j = stripComplexJets := by
      apply ContinuousLinearMap.ext
      intro x
      exact Lp.ext ((hj x).trans (stripComplexJets_ae_eq x).symm)
    subst j
    exact hjTube
  obtain ⟨r,hr,hTube⟩ := exists_baseStripNormalized_tubularChartRealization G φ δ P 4 R C M
    center hc ht
  let Q := baseStripNormalizedSource G φ r hr δ P 4
  have hOD := baseStripNormalizedRegion_core G φ r hr δ P 4 C R
    (fun a ↦ (h a).2.2.2.2.2.1) (fun a ↦ (h a).2.2.2.2.2.2.1)
  have hopen := isOpen_baseStripNormalizedRegion G φ r hr δ P 4 R
    (fun a ↦ (h a).2.2.2.2.1)
  have hSmooth := baseStripNormalizedSection_contDiffOn G φ r hr δ P 4 S R
    (fun a ↦ (h a).2.2.2.2.2.2.2.1)
  have hb x (hx : x ∈ baseStripNormalizedRegion G φ r hr δ P 4 C) (a : V) :
      Q x a ∈ (c a).core := hx a (mem_univ a)
  have hNorm := baseStripNormalizedFrame_bounds G φ r hr δ P 4 M F R Floer.closedStrip
    (fun a ↦ (h a).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨r,hr,hL,hU,by norm_num [JainFirst.NativeInterface.AdmissibleExponent],hδ,hopen,hOD.1,hOD.2,hSmooth,
    ⟨stripComplexJets,stripComplexJets_ae_eq,hTube⟩,?_,?_,?_,
    JainFirst.NativeInterface.V2.strip_growing_trace_acceptance δ (baseStripPlanes G φ P) hδ.le,?_,hNorm⟩
  · intro b hb'
    have hloc a := (h a).2.2.2.2.2.2.2.2.2.1 _ (hb b hb' a)
    exact ⟨assembleMapC_smooth e (fun a ↦ piMap_smooth (hloc a).1),
      baseStripNormalizedSection_residual G φ r hr δ P 4 D M F S b
        (fun a ↦ (hloc a).1) (fun a ↦ (hloc a).2)⟩
  · intro b hb' s
    exact baseStripNormalizedFrame_boundary G φ r hr δ P 4 M F b false s
      (fun a ↦ (h a).2.2.2.2.2.2.2.2.2.2.1 _ (hb b hb' a) s)
  · intro b hb' s
    exact baseStripNormalizedFrame_boundary G φ r hr δ P 4 M F b true s
      (fun a ↦ (h a).2.2.2.2.2.2.2.2.2.2.2.1 _ (hb b hb' a) s)
  · intro b hb' ξ v hξ hv z hz
    exact baseStripNormalizedFrame_directional G φ r hr δ P 4 M F b v ξ hξ hv z
      (fun a η w hη hw ↦ (h a).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hb b hb' a) η w
        hη hw z hz)

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripProductSectionChart_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripProductSectionChart_realized

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSectionChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSectionChart
