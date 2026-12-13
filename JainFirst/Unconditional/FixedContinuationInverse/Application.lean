module
public import JainFirst.Unconditional.FixedContinuationInverse.Attachment
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection

/-! At each retained configuration only the ordinary translation mode must be removed. The fixed member operator is invertible. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixApplicationFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixApplicationJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixApplicationJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.FixedContinuationInverse

namespace BreakingNeck

variable {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  {T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y}
  {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {hδ : 0 ≤ δ} {side : Bool}

set_option quotPrecheck false
local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary (cylindrical_directional_kernel_finrank_one)

def RegularOrbit (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (δ : ℝ)
    (L H : BraneData I M) {P : StripData form} {l h : Set M}
    {x y : HamiltonianChord P l h} (u : Strip P x y) : Prop :=
  ∃ (C : StripLocation incl (CobordismFixedBoundaryFeatures E Amb) δ u.toContinuation
      (fun _ ↦ L) (fun _ ↦ H))
    (ξ : Point → E) (v : StripW1p δ C.planes 4),
    ContDiffOn ℝ ∞ ξ Floer.openStrip ∧ (∀ q ∈ Floer.openStrip,
      ξ q = C.tube.frame C.state q (mfderiv 𝓘(ℝ,Point) I (stripMap u.map) q (1,0))) ∧
    ((fun z ↦ (v.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • ξ z) ∧
    stripJetOperator δ C.planes 4 C.coefficient v = 0 ∧
    (stripJetOperator δ C.planes 4 C.coefficient).index = 1 ∧
    ∀ a, |a| ≤ δ → (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol C.coefficient a)).IsFredholm ∧
      ∃ I : StripLp (E := E) 4 →L[ℝ] StripW1p 0 C.planes 4,
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol C.coefficient a)).comp I =
          ContinuousLinearMap.id ℝ _

theorem fixed_at_breaking [BoundarylessManifold I M]
    (p : SliceAt u T side hδ) (hs : AlignedSlice p) (hω : form.IsNondegenerate)
    (L H : BraneData I M)
    (hS : ∃ S : EndPatch E (fun R ↦ (atDouble T R).planes) (fun R ↦ (atDouble T R).stateSymbol) side δ 1,
      (stripJetOperator 0 S.X 4 S.A).IsInvertible)
    (ha : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex side),
      let y := z+(breakingCenter side R,0)
      AgreesAt D (ContinuationData.ofStripData P₀) y (y+(breakingShift side (2*R),0)) ∧
      lowerBrane (stripParameter y.1) = L ∧ upperBrane (stripParameter y.1) = H)
    (w : ContinuationStrip D lower upper i₀ o₀)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (hj : (stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).IsInvertible)
    (hp : aligned side w.map u.map (fun R ↦ Y (selectedLength T R)))
    (ho : RegularOrbit incl δ L H u) :
    ∃ B > (0 : ℝ), ∀ᶠ L in atTop, InverseAt p B L := by
  obtain ⟨Cu,ξ,v,hξ,hactual,hValue,hker,hIndex,hDir⟩ := ho
  obtain ⟨hFin,hRank⟩ := cylindrical_directional_kernel_finrank_one Cu.coefficient hδ Cu.ds hDir hIndex
    (breakingSlope side δ) (abs_breakingSlope side hδ)
  obtain ⟨_,Q,hQ⟩ := hDir (breakingSlope side δ) (abs_breakingSlope side hδ)
  obtain ⟨e,he,hI⟩ := late_alignment p hs Cu ξ
  let U₀ := T.frames p.neck p.start_le
  let χ := Cu.referenceVector U₀ (breakingShift side p.neck) ξ
  have hr := fixed_vector_recovery side v ξ χ hValue
    (Cu.reference_smooth U₀ _ hξ) hδ p.reference.test
    (Cu.reference_normalized U₀ p.reference ξ hactual)
    Cu.coefficient Cu.ds hker _ rfl Q hQ hFin hRank.le
  obtain ⟨B,hB,h⟩ := fixed_estimate (atDouble T) side hω L H hδ hS ha w u Cw Cu
    p.reference.test ξ χ e hr hj hp he
  exact ⟨B,hB,hI B h⟩

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
