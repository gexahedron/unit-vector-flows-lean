module

public import JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRealizedRegularity
import all JainFirst.NativeInterface.V2.Data

/-! Apply the literal weighted-chart recovery with the geometric stage supports named explicitly. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  {B : Λ → StripData form} {a₀ : Λ}

variable  {P : Λ → StripLp (E := E) 4} {L : Λ →L[ℝ] StripLp (E := E) 4}
  {K : Set (ℝ × M)} {margin : ℝ}

/-- Around a genuinely visited original Fredholm chart, use the same
compactified tube, exact curved boundaries and joint residual to obtain
state regularity of nearby actual strips away from one nowhere-dense set. -/
theorem exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels
    (h₀ : range j₀ = L₀) (h₁ : range j₁ = L₁)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame
        (fun s ↦ h₀.symm ▸ u.atLower s) (fun s ↦ h₁.symm ▸ u.atUpper s)))
    (J : CobordismFixedBoundaryNormedJointSection u C B a₀ P L K margin)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hδ₀ : 0 < δ)
    (hFred : C.linearization.IsFredholm) (hOn : Surjective (C.linearization.coprod L))
    {x : Bool → M} {rate B₀' : ℝ} (hδ : δ < rate) (hRate : 0 ≤ rate) (hB : 0 ≤ B₀')
    (huEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x out) out rate)
    (hMatrix : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ B₀') :
    let lower := cobordismFixedBoundary_embeddingBrane j₀
    let upper := cobordismFixedBoundary_embeddingBrane j₁
    ∃ (η εw r : ℝ) (Bad : Set Λ), 0 < η ∧ 0 < εw ∧ 0 < r ∧
      IsClosed Bad ∧ IsNowhereDense Bad ∧
      ∀ {a : Λ} {left right : HamiltonianChord (B a) L₀ L₁}
        (v : Strip (B a) left right),
        ‖a - a₀‖ < r → a ∉ Bad →
        (∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x out) out rate) →
        let b : Point → W := fun z ↦ i (stripMap v.map z) - i (stripMap u.map z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
          ‖hb.toLp (stripJet δ b)‖ < εw → ActualStripStateRegular lower upper δ v := by
  subst L₀
  subst L₁
  exact exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection
    C rfl J hi hδ₀ hFred hOn hδ hRate hB huEnd hMatrix

end JainFirst.Pairwise
