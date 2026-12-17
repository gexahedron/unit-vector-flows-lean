module

public import JainFirst.Unconditional.FixedContinuationEnergy.SignedArea
public import JainFirst.Unconditional.FixedContinuationEnergy.AreaEnergy
import all JainFirst.Pairwise.NativeContinuationEndpointActualChain
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Pairwise.ContinuationFullWindowArea

/-! For two strips with the original ordered paths, identify the area of
their signed difference with the difference of the two corrected energies. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

section Curves

open Pairwise.NativeContinuationEndpointChain Extraction.EnergyArea

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  (L : O → Set M) {F H' : O → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (H' j)] (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold (I' j) ∞ (L j)]

def ReadsArea (σ : SmoothTwoForm I M)
    (A : PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ) : Prop :=
  ∀ (a b : O) (f : Point → M) (hf : ContMDiff 𝓘(ℝ, Point) I ∞ f)
    (h₀ : ∀ r : ℝ, f (r,0) ∈ L a) (h₁ : ∀ r : ℝ, f (r,1) ∈ L b),
    A (signedSquareClass L a b (smoothSquareRestriction f hf)
        (fun s ↦ h₀ s) (fun s ↦ h₁ s)) =
      ∫ z in unitSquare, planeAreaDensity σ.val f z

theorem readsArea (σ : SmoothTwoForm I M)
    (hclosed : mextDeriv σ.val = 0)
    (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) σ.val = 0) :
    ReadsArea L σ (areaEvaluationFamily L I' σ hclosed (fun j ↦ (hL j).contMDiff) hVan) :=
  area_signed L I' σ hclosed hL hVan

end Curves

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {O : Type} {L : O → Set M} {a b : O} {input output : C(ChordInterval, M)}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {A : PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ}

def curvatureTerm (D : ContinuationData form) (F : C(Square,M)) : ℝ :=
  ∫ z in openStrip, D.curvature z (stripMap F z)

theorem reparam_energy
    (ι : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (hω : form.IsNondegenerate) (hA : ReadsArea L form A)
    (u : ContinuationStrip D (fun _ ↦ L a) (fun _ ↦ L b) input output)
    (hi : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) Width)
    (ho : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) Width)
    {δ : ℝ} (hj : ContinuationStripFullEndJets u δ)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp)) :
    A (signedSquareClass L a b (reparam u.map)
        (fun s ↦ reparam_lower u.map s ▸ u.atLower (lengthMap s))
        (fun s ↦ reparam_upper u.map s ▸ u.atUpper (lengthMap s))) =
      u.energy - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) +
        curvatureTerm D u.map := by
  have hw := extended_smooth ι u hi ho hj
  have h₀ (s : ℝ) : extended u.map (s,0) ∈ L a := by
    simp only [extended,Real.smoothTransition.zero]
    exact (show chordParameter (0:ℝ) = chordStart from projIcc_of_mem zero_le_one (0 : ChordInterval).property) ▸
      u.atLower (lengthAt s)
  have h₁ (s : ℝ) : extended u.map (s,1) ∈ L b := by
    simp only [extended,Real.smoothTransition.one]
    exact (show chordParameter (1:ℝ) = chordFinish from projIcc_of_mem zero_le_one (1 : ChordInterval).property) ▸
      u.atUpper (lengthAt s)
  exact (hA a b (extended u.map) hw h₀ h₁).trans (area_extended hω u hw hends hHm hHp)

theorem corrected_difference
    (ι : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (hω : form.IsNondegenerate) (hA : ReadsArea L form A)
    (u v : ContinuationStrip D (fun _ ↦ L a) (fun _ ↦ L b) input output)
    (hi : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) Width)
    (ho : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) Width)
    {δ : ℝ} (hu : ContinuationStripFullEndJets u δ) (hv : ContinuationStripFullEndJets v δ)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp)) :
    A (signedSquareClass L a b u.map u.atLower u.atUpper -
        signedSquareClass L a b v.map v.atLower v.atUpper) =
      u.energy + curvatureTerm D u.map - (v.energy + curvatureTerm D v.map) := by
  rw [← class_sub L a b u.map v.map u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm), map_sub,
    reparam_energy ι hω hA u hi ho hu hends hHm hHp,
    reparam_energy ι hω hA v hi ho hv hends hHm hHp]
  ring

end JainFirst.Unconditional.FixedContinuationEnergy
