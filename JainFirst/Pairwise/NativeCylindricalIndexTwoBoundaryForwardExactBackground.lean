module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardBackgroundTranslation
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardMiddleBackground
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

import all Mathlib.Analysis.Normed.Operator.Basic
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the exact selected whole background on the physical
strip. Only its unused values exterior to the width interval are
canonically clipped, preserving every physical coefficient and the
same open finite coefficient domain. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => (Icc (0 : ℝ) 1)
local notation "ν" => ((volume.restrict openStrip : MeasureTheory.Measure Point))
local notation "side" b => (ite (b = true) chordFinish chordStart)
local instance forwardExactBackgroundFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)

/-- The selected packet was free to extend its outer jet reads beyond
the closed strip. Transverse clipping changes no physical value and
never increases the closed feature range. The resulting exact physical
background is supremum-norm continuous in the actual neck length. -/
theorem exists_continuous_cylindrical_retainedExactBackground
    {α : Type} [TopologicalSpace α] (len : α → ℝ) (hlen : Continuous len)
    {F₀ F₁ : Feat × E → E} {ρ : ℝ}
    (m : α → Point →ᵇ TimedJet) (offset : α → Target)
    (M₀ : α → MeasureTheory.Lp (E × E × E →L[ℝ] E) ∞ ν)
    (U : ∀ p, SpatialStripTube I (M := M) δ (P (len p)))
    (E₀ : ∀ p, Dom (len p) → Target) (D : ∀ p, Dom (len p) →L[ℝ] Target)
    (hPack : ∀ p, RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (len p) ρ
      (U p) (m p) (offset p) (E₀ p) (D p) (M₀ p))
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    {rL rR : ℝ} (hrL : 0 < rL) (hrR : 0 < rR)
    (hr₀ : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u₀)
      (u₀ (side b,stripTransportMidpoint)) (!b) rL)
    (hr₁ : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap v₀)
      (v₀ (side b,stripTransportMidpoint)) (!b) rR)
    (hf₀ : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile Fr₀.matrix b (fun s ↦ Real.exp (-rL*|s|)))
    (hf₁ : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile Fr₁.matrix b (fun s ↦ Real.exp (-rR*|s|))) :
    let βold (p : α) : Point →ᵇ Whole := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets)
      (shiftedCoefficientBackground (X := Jets) C₀.background (len p)) (m p)
      (shiftedCoefficientBackground (X := Jets) C₁.background (-(len p)))
    ∃ β : α → Point →ᵇ Whole, Continuous β ∧
      (∀ p, EqOn (β p) (βold p) closedStrip) ∧
      ∀ p (O : Set Whole), closure (range (βold p)) ⊆ O → closure (range (β p)) ⊆ O := by
  intro βold
  obtain ⟨l,hl,hlAt⟩ := exists_continuous_cylindrical_originalBackgroundTranslation C₀ hu hrL hr₀ hf₀
  obtain ⟨g,hg,hgAt⟩ := exists_continuous_cylindrical_originalBackgroundTranslation C₁ hv hrR hr₁ hf₁
  have hmAt (p : α) (z : Point) :
      m p z = GrowingJets.actualTimedJet left right (len p) (coefficientBandClip z) :=
    (hPack p).2.2.2.1 z
  have hm := continuous_cylindrical_actualMiddleBackground len hlen left right
    (contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu)
    (contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv) m hmAt
  let clip (z : Point) : Point := (z.1,(chordParameter z.2 : ℝ))
  have hClipId (z : Point) (hz : z ∈ closedStrip) : clip z = z :=
    Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  have hClipBand (z : Point) : coefficientBandClip (clip z) = coefficientBandClip z := by
    unfold coefficientBandClip
    exact Prod.ext rfl
      (congrArg Subtype.val (projIcc_of_mem zero_le_one (chordParameter z.2).property))
  let β (p : α) : Point →ᵇ Whole := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (l (len p)) (m p) (g (-(len p)))
  have hb : ∀ p z, β p z = βold p (clip z) := by
    intro p z
    change stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (l (len p)) (m p) (g (-(len p))) z =
      stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (shiftedCoefficientBackground (X := Jets) C₀.background (len p)) (m p)
        (shiftedCoefficientBackground (X := Jets) C₁.background (-(len p))) (clip z)
    have hmz : m p z = m p (clip z) := (hmAt p z).trans (by rw [hmAt p (clip z),hClipBand z])
    simp only [stitchedCoefficientBackground_apply,shiftedCoefficientBackground_apply,hlAt,hgAt,
      Prod.mk_add_mk,add_zero,clip] at hmz ⊢
    rw [hmz]
  refine ⟨β, continuous_cylindrical_stitchedBackground (X := Jets) (Z := TimedJet) (Y := Jets) _ _ _ (hl.comp hlen) hm
    (hg.comp hlen.neg), ?_, fun p O hO ↦ ?_⟩
  · intro p z hz
    rw [hb,hClipId z hz]
  · apply (closure_mono ?_).trans hO
    rintro y ⟨z,rfl⟩
    exact ⟨clip z,(hb p z).symm⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_continuous_cylindrical_retainedExactBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_continuous_cylindrical_retainedExactBackground
