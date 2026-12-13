module

public import JainFirst.Unconditional.CompactCompositionInverse.Formula
public import JainFirst.Unconditional.CompactCompositionInverse.Estimate
public import JainFirst.Unconditional.CompactCompositionInverse.Physical
public import JainFirst.Unconditional.CompactCompositionInverse.Field
public import JainFirst.Unconditional.CompactCompositionInverse.Control
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Native.BlockF2ClosedCore

/-! Pointwise comparison of the weighted coefficient on the middle patch, keeping the residual and perturbation terms. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace MiddleChart

variable {g : HamiltonianChord P L₀ L₁} (N : MiddleChart P g)

variable {Q : Bool → ℝ → Submodule ℝ E} (hω : form.IsNondegenerate)
    (S : SpatialStripTube I (M := M) δ Q)

open JainFirst.Native.Slice.Block (stripWeightLogDerivative stripFibreJetField stripClosed_mem_nhds stripFibreJetField_apply)

theorem pointwise {z : Point} (hz : z ∈ Floer.openStrip)
    (D D₀ : ContinuationData form)
    (hJ : ∀ y, D.complexStructure.tangentEndomorphism (z,y) =
      P.complexStructure.tangentEndomorphism (z.2,y))
    (hJ₀ : ∀ y, D₀.complexStructure.tangentEndomorphism (z,y) =
      P.complexStructure.tangentEndomorphism (z.2,y))
    (hH : ∀ y, D₀.hamiltonian (z,y) = P.hamiltonian (z.2,y))
    (U M₀ : (E × E × E) →L[ℝ] E)
    (hU : ∀ j : Jet, U j = j.2.1 + S.continuationPrincipalInFrame D z 0 j.2.2 +
      fderiv ℝ (S.continuationZerothResidualInFrame D z) 0 j.1 -
      stripWeightLogDerivative δ z.1 • j.1)
    (hM : ∀ j : Jet, M₀ j = j.2.1 + N.field hω (z.2,0) j.2.2 -
      stripWeightLogDerivative δ z.1 • j.1)
    (hsrc : ∀ᶠ w in 𝓝 z, chordFlow P w.2 0 (S.tube (w,0)) ∈ N.chart.source)
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hB : ‖N.fromModel hω S z‖ ≤ K)
    (hD : ‖fderiv ℝ (fun x ↦ (chartFibreFDeriv (N.coordinates hω S) z x).inverse) 0‖ ≤ K)
    (hsmall : ‖chartBaseFDeriv (N.coordinates hω S) z 0‖ ≤ η)
    (hA : let A := fun u ↦ N.field hω (z.2,u)
          let y := N.coordinates hω S (z,0)
          DifferentiableAt ℝ A y ∧ ‖A y‖ ≤ K ∧ ‖fderiv ℝ A y‖ ≤ K ∧ ‖A y-A 0‖ ≤ η)
    (hZ : ‖fderiv ℝ (S.continuationZerothResidualInFrame D z) 0 -
      fderiv ℝ (S.continuationZerothResidualInFrame D₀ z) 0‖ ≤ η) :
    ‖U.comp (stripFibreJetField (N.fromModel hω S) z) - (N.fromModel hω S z).comp M₀‖ ≤
      (K * (1 + K) + K * K * (1 + K) + K) * η := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Φ := N.coordinates hω S
  let A := fun u ↦ N.field hω (z.2,u)
  let y := Φ (z,0)
  let B := N.fromModel hω S
  let Z := fderiv ℝ (S.continuationZerothResidualInFrame D z) 0
  let Z₀ := fderiv ℝ (S.continuationZerothResidualInFrame D₀ z) 0
  let T := fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0
  have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hy : chordFlow P z.2 0 (S.tube (z,0)) ∈ N.chart.source := hsrc.self_of_nhds
  have hf : ContDiffAt ℝ 2 Φ (z,0) := by
    have hu : (S.undoHamiltonian P hω).tube (z,0) ∈ N.chart.source := by
      rwa [S.undoHamiltonian_tube P hω hc]
    exact ((S.undoHamiltonian P hω).contDiffAt_coordinateTube N.chart hz
      (mem_ball_self S.radius_pos) hu).of_le (by simp)
  have hi : ∀ᶠ w in 𝓝 z, (chartFibreFDeriv Φ w 0).IsInvertible := by
    filter_upwards [hsrc,stripClosed_mem_nhds hz] with w hw hc
    exact N.invertible hω S hc hw
  have hd (v : Point) (hv : ‖v‖ ≤ 1) : ‖chartBaseFDeriv Φ z 0 v‖ ≤ η :=
    ((chartBaseFDeriv Φ z 0).le_opNorm _).trans
      ((mul_le_mul hsmall hv (norm_nonneg _) hη).trans_eq (mul_one _))
  refine middle_defect_bound B z (A y) (A 0) (fderiv ℝ A y) T (chartBaseFDeriv Φ z 0 (1,0))
    (chartBaseFDeriv Φ z 0 (0,1)) (Z-Z₀) U M₀ (stripWeightLogDerivative δ z.1)
    hK hη hB hD hA.2.1 hA.2.2.1 (hd _ (by simp [Prod.norm_def]))
    (hd _ (by simp [Prod.norm_def])) hA.2.2.2 hZ ?_ hM
  intro j
  rw [hU]
  refine congrArg (fun v ↦ v - stripWeightLogDerivative δ z.1 • B z j.1) ?_
  exact middle_operator_formula Φ A z (S.continuationPrincipalInFrame D z 0) Z Z₀ hf hA.1 hi
    (N.principal hω S hc hy D hJ) (N.potential hω S hz hy D₀ hJ₀ hH) j

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
