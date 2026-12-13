module
public import JainFirst.Unconditional.FixedContinuationInverse.Chart
import all JainFirst.Native.BlockF2WeightGauge

/-! For an index-zero regular comparison member, read the same physical derivative and conjugate its actual inverse by the smooth weight gauge. -/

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

local instance fixRigidFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixRigidJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixRigidJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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





open JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {Pm Pp : StripData form} {Ω K₀ : Set M}
  {𝓕 : AdmissibleContinuationFamily D Pm Pp Ω K₀}

local notation "Jet" => (X × (Point →L[ℝ] X))
local notation "Chart" => RetainedNativeChart (Z := Jet) 𝓕 δ lower upper
  lowerBrane upperBrane input output

open JainFirst.Native.Slice.Block

theorem rigid_gauge {N : Symbol} (hN : ∀ᵐ z ∂ν, ∀ w : E, N z (0,w,0) = w)
    (hf : (stripJetOperator δ P 4 N).IsFredholm)
    (hi : (stripJetOperator δ P 4 N).index = 0)
    (hon : Surjective (stripJetOperator δ P 4 N)) :
    (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible := by
  let G := stripWeightGauge δ 0 P 4
  let T := stripWeightTargetGauge (V := E) δ 4
  let D := stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)
  let L := stripJetOperator δ P 4 N
  have h : L.IsInvertible := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hf,L.bijective_of_surjective_of_index_eq_zero hf.finite_ker hon hi⟩
  obtain ⟨e,he⟩ := h
  have hg := stripJetOperator_smoothWeightSplice_gauge P 4 N δ hN
  refine ⟨G.symm.trans (e.trans T),?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have ht := DFunLike.congr_fun hg (G.symm x)
  change D (G (G.symm x)) = T (L (G.symm x)) at ht
  rw [G.apply_symm_apply] at ht
  change T (e.toContinuousLinearMap (G.symm x)) = D x
  rw [he]
  exact ht.symm

theorem rigid_member (hδ : 0 ≤ δ) (a : HilbertParameters)
    (w : ContinuationStrip (𝓕.data a) lower upper input output)
    (C : Chart) (x : StripW1p δ C.planes 4) (g : ChartReadoutGeometry incl C)
    (hc : x ∈ C.tube.core) (hm : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ)
    (hf : (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).IsFredholm)
    (hs : Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x))
    (hi : (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).index = 0) :
    ∃ B : StripLocation incl (X × E) δ w lowerBrane upperBrane,
      (stripJetOperator 0 B.planes 4 (stripSmoothWeightSpliceSymbol B.coefficient δ)).IsInvertible := by
  obtain ⟨hb,G,hG⟩ := retained_image C x (g.atNativeSolution hc w hm hEnd)
  let A := C.coefficients
  obtain ⟨N,hN,hD,hds⟩ := current_symbol (S := C.tube) (x := x) (Z := Jet) (𝓕.data a)
    A.background A.domain A.domain_open A.background_mem
    (fun p ↦ A.principal (a,p)) (fun p ↦ A.zeroth (a,p))
    (contDiffOn_coeff_freeze a A.principal_smooth) (contDiffOn_coeff_freeze a A.zeroth_smooth)
    (A.principal_native a) (A.zeroth_native a)
    (fun y ↦ C.sectionMap (y,a))
    (C.section_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hy ↦ ⟨hy,mem_univ _⟩) (fun y hy ↦ C.physical_residual y hy a) hδ hc hb
  rw [hD] at hf hs hi
  exact ⟨⟨C.planes,C.tube,x,hc,hm,C.lower_tangent x hc,C.upper_tangent x hc,G,_,hG,N,hN,hds⟩,
    rigid_gauge hds hf hi hs⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
