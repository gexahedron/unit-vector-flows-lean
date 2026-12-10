module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.Native
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Families

/-!
# A single countable native cover for the retained required problems

The problem index is fixed in advance. Each index retains its original
target, continuation family, geometric and perturbation parameters,
parameter-dependent boundary tracks and complete input/output paths.
All weighted charts use the one supplied original weight.

The local chart input is the original section construction's local
native zero correspondence, indexed by its actual section, tube readout
and source domain. The conclusion selects one countable subset of the
tagged original chart indices. Every source zero is read in its original
section and original tube, and its problem tag is unchanged.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Analysis NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {κ : Type*} [Countable κ]
  (E H M : κ → Type)
  [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]
  [∀ k, TopologicalSpace (H k)]
  (I : ∀ k, ModelWithCorners ℝ (E k) (H k))
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace (H k) (M k)]
  [∀ k, IsManifold (I k) ∞ (M k)] [∀ k, SecondCountableTopology (M k)]
  (form : ∀ k, SmoothTwoForm (I k) (M k))
  (CParam : κ → Type*) [∀ k, TopologicalSpace (CParam k)]
  [∀ k, SecondCountableTopology (CParam k)]
  (family : ∀ k, (ℝ × CParam k) → ContinuationData (form k))
  (lower upper : ∀ k, (ℝ × CParam k) → ChordInterval → Set (M k))
  (input output : ∀ k, C(ChordInterval, M k))
  (ChartIndex : κ → Type*)
  (Fibre : ∀ k, ChartIndex k → Type)
  [∀ k j, NormedAddCommGroup (Fibre k j)] [∀ k j, NormedSpace ℝ (Fibre k j)]
  [∀ k j, FiniteDimensional ℝ (Fibre k j)]
  (δ : ℝ) (planes : ∀ k j, Bool → ℝ → Submodule ℝ (Fibre k j))
  (originalSections : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × CParam k) → StripLp (E := Fibre k j) 4)
  (originalReadouts : ∀ k j,
    StripW1p δ (planes k j) 4 × (ℝ × CParam k) →
      C(ChordInterval × ChordInterval, M k))
  (originalDomains : ∀ k j,
    Set (StripW1p δ (planes k j) 4 × (ℝ × CParam k)))
  (charts : ∀ k, OriginalWeightedCharts
    (family k) (lower k) (upper k) (input k) (output k)
    (Fibre k) δ (planes k) (originalSections k) (originalReadouts k) (originalDomains k))

/-- One countable tagged chart family covers every positive-neck native
solution of every retained required problem, at the same original weight.
The represented source state belongs to the original domain, solves the
original residual and has the literal original physical map. -/
theorem countableNativeJointZeroCover_allProblems
    (hLocal : ∀ k, LocalChartsAtPositiveSolutions
      (family k) (lower k) (upper k) (input k) (output k)
      (Fibre k) δ (planes k) (originalSections k) (originalReadouts k)
      (originalDomains k) (charts k)) :
    ∃ J : Set (Sigma ChartIndex), J.Countable ∧
      (∀ k j, (⟨k, j⟩ : Sigma ChartIndex) ∈ J →
        SeparableSpace (StripW1p δ (planes k j) 4 × ℝ) ∧
          IsOpen (charts k j).toJointZeroChart.positiveSourceDomain) ∧
      ∀ k p
        (u : ContinuationStrip (family k p) (lower k p) (upper k p)
          (input k) (output k))
        (_hp : 0 < p.1), ∃ j,
        (⟨k, j⟩ : Sigma ChartIndex) ∈ J ∧
        ∃ q : (charts k j).toJointZeroChart.PositiveSourceZero,
          ((charts k j).toJointZeroChart.positiveHomeomorph q).val.val =
            nativePoint (family k) (lower k) (upper k) (input k) (output k) p u ∧
          q.val.1.2 = p.1 ∧ q.val.2 = p.2 ∧
          (q.val.1.1, (q.val.1.2, q.val.2)) ∈ originalDomains k j ∧
          originalSections k j (q.val.1.1, (q.val.1.2, q.val.2)) = 0 ∧
          originalReadouts k j (q.val.1.1, (q.val.1.2, q.val.2)) = u.map := by
  let : ∀ k, SecondCountableTopology
      (PositiveNativeCarrier
        (nativeTime (family k) (lower k) (upper k) (input k) (output k))) :=
    fun k ↦ positiveNativeCarrier_secondCountable
      (family k) (lower k) (upper k) (input k) (output k)
  let joint := fun k j ↦ (charts k j).toJointZeroChart
  have hCover : ∀ k z,
      0 < nativeTime (family k) (lower k) (upper k) (input k) (output k) z →
        ∃ j, z ∈ (joint k j).nativeDomain := by
    intro k
    rintro ⟨⟨p, m⟩, u, hu⟩ hp
    change ContinuationStrip (family k p) (lower k p) (upper k p)
      (input k) (output k) at u
    change u.map = m at hu
    subst m
    exact hLocal k p u hp
  obtain ⟨J, hJ, hAll⟩ := exists_countable_requiredProblem_zero_cover
    (fun k ↦ NativeCarrier (family k) (lower k) (upper k) (input k) (output k))
    CParam (fun k ↦ C(ChordInterval × ChordInterval, M k))
    (fun k ↦ nativeTime (family k) (lower k) (upper k) (input k) (output k))
    (fun k ↦ nativeParameter (family k) (lower k) (upper k) (input k) (output k))
    (fun k ↦ nativeMap (family k) (lower k) (upper k) (input k) (output k))
    ChartIndex (fun k j ↦ StripW1p δ (planes k j) 4)
    (fun k j ↦ StripLp (E := Fibre k j) 4) joint hCover
  refine ⟨J, hJ, ?_, ?_⟩
  · intro k j _
    exact ⟨jointWeightedState_separable δ (planes k j),
      (charts k j).toJointZeroChart.positiveSourceDomain_open⟩
  · intro k p u hp
    obtain ⟨j, hj, q, hq, ht, hc, hm⟩ :=
      hAll k (nativePoint (family k) (lower k) (upper k) (input k) (output k) p u) hp
    refine ⟨j, hj, q, congrArg Subtype.val hq, ht.symm, hc.symm, ?_, ?_, ?_⟩
    · exact q.property.1.1
    · exact q.property.2
    · exact hm.symm

end JainFirst.Unconditional.RelativeHomotopyChartCover
