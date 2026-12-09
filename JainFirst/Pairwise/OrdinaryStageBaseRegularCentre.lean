module

public import JainFirst.Pairwise.OrdinaryStageBaseSectionChart

/-! Actual product centre and onto derivative at the retained weight. -/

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

/-- The full realized chart at the exact graph map whose actual block
restrictions are represented by the supplied local centres. -/
theorem exists_baseStripProductSectionChart_regularCentre
    (hδ : 0 < δ) (hL : (B false).support = L) (hU : (B true).support = U)
    (m : C(Square, Dart E → UnitSphere))
    (center : ∀ a, StripW1p δ (c a).planes 4)
    (hc : ∀ a, center a ∈ (c a).core)
    (h : ∀ a, (c a).SectionRealized (D a) (i a) (o a) (trineArcBrane false)
      (trineArcBrane true))
    (hmap : ∀ a, piMap ((c a).map (center a)) = blockMapC e a m)
    (hzero : ∀ a, (c a).sectionMap (center a) = 0)
    (honto : ∀ a, Surjective (fderiv ℝ (c a).sectionMap (center a))) :
    ∃ Cg : StripSectionChart (vertexProductStripData G φ D) gi go 4 δ,
      Cg.SectionRealized (vertexProductStripData G φ D) gi go (B false) (B true) ∧
        ∃ b ∈ Cg.core, Cg.map b = m ∧ Cg.sectionMap b = 0 ∧
          Surjective (fderiv ℝ Cg.sectionMap b) := by
  have hcR a := (h a).2.2.2.2.2.1 (hc a)
  obtain ⟨r, hr, hR⟩ := exists_baseStripProductSectionChart_realized G φ δ D i o gi go c
    hδ hL hU center hcR h
  let src := baseStripNormalizedSource G φ r hr δ P 4
  let b := src.symm center
  have hb (a : V) : src b a = center a :=
    congrFun (src.apply_symm_apply center) a
  refine ⟨baseStripProductSectionChart G φ δ D i o gi go c r hr, hR, b, ?_, ?_, ?_, ?_⟩
  · intro a _
    exact (hb a).symm ▸ hc a
  · change assembleMapC e (fun a ↦ piMap ((c a).map (src b a))) = m
    rw [show (fun a ↦ piMap ((c a).map (src b a))) = (fun a ↦ blockMapC e a m) from
      funext fun a ↦ (congrArg (fun t ↦ piMap ((c a).map t)) (hb a)).trans (hmap a)]
    exact assembleMapC_block e m
  · exact baseStripNormalizedSection_zero G φ r hr δ P 4 S b
      (fun a ↦ (hb a).symm ▸ hzero a)
  · let T a := fderiv ℝ (c a).sectionMap (center a)
    have hdiff a : HasFDerivAt ((c a).sectionMap) (T a) (src b a) := by
      rw [hb a]
      have hsm := (h a).2.2.2.2.2.2.2.1
      have ho := (h a).2.2.2.2.1
      exact ((hsm.contDiffAt (ho.mem_nhds (hcR a))).differentiableAt (by simp)).hasFDerivAt
    have hg := baseStripNormalizedSection_hasFDerivAt G φ r hr δ P 4 (x := b) hdiff
    change Surjective (fderiv ℝ (baseStripNormalizedSection G φ r hr δ P 4 S) b)
    rw [hg.fderiv]
    exact baseStripNormalizedDerivative_surjective G φ r hr δ P 4 T honto

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripProductSectionChart_regularCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripProductSectionChart_regularCentre
