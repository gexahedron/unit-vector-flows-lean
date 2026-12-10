module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted

/-!
# Countably many original native relative continuation charts

The supplied original sections and tube readouts have source
State × (ℝ × Parameter), as in the actual relative-section construction.
The local zero homeomorphisms are parameterized by these exact functions.
Canonical product reassociation puts the unchanged joint state in the
form (State × ℝ) × Parameter before countable extraction.

The local chart producer remains explicit. Countability, source
separability and the positive-neck restriction are conclusions, with the
original weighted W¹,⁴ state, L⁴ target, full endpoints and boundary tracks.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Analysis NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {CParam : Type*} [TopologicalSpace CParam]
  (family : (ℝ × CParam) → ContinuationData form)
  (lower upper : (ℝ × CParam) → ChordInterval → Set M)
  (input output : C(ChordInterval, M))
  {ι : Type*} (Fibre : ι → Type)
  [∀ j, NormedAddCommGroup (Fibre j)] [∀ j, NormedSpace ℝ (Fibre j)]
  [∀ j, FiniteDimensional ℝ (Fibre j)]
  (δ : ℝ) (planes : ∀ j, Bool → ℝ → Submodule ℝ (Fibre j))
  (originalSections : ∀ j, (StripW1p δ (planes j) 4 × (ℝ × CParam)) →
    StripLp (E := Fibre j) 4)
  (originalReadouts : ∀ j, (StripW1p δ (planes j) 4 × (ℝ × CParam)) →
    C(ChordInterval × ChordInterval, M))
  (originalDomains : ∀ j, Set (StripW1p δ (planes j) 4 × (ℝ × CParam)))

/-- The actual local charts are tied by their type to the supplied
original section, tube readout and domain, at the retained weight. -/
abbrev OriginalWeightedCharts :=
  ∀ j, OriginalZeroChart (State := StripW1p δ (planes j) 4)
    (Target := StripLp (E := Fibre j) 4)
    (nativeTime family lower upper input output)
    (nativeParameter family lower upper input output)
    (nativeMap family lower upper input output)
    (originalSections j) (originalReadouts j) (originalDomains j)

variable (charts : OriginalWeightedCharts family lower upper input output
  Fibre δ planes originalSections originalReadouts originalDomains)

/-- Exactly the pointwise local native zero-chart output still owed by
parameter-sections. No countability or chart at zero neck is assumed. -/
def LocalChartsAtPositiveSolutions : Prop :=
  ∀ p (u : ContinuationStrip (family p) (lower p) (upper p) input output),
    0 < p.1 → ∃ j, nativePoint family lower upper input output p u ∈
      (charts j).nativeDomain

/-- Countably many original charts represent every positive-neck native
solution by a zero of its supplied original residual and the literal
supplied tube readout. All parameters and the original source domain are
recorded in the conclusion. -/
def CountableNativeJointZeroCover : Prop :=
  ∃ J : Set ι, J.Countable ∧
    (∀ j ∈ J, SeparableSpace (StripW1p δ (planes j) 4 × ℝ) ∧
      IsOpen (charts j).toJointZeroChart.positiveSourceDomain) ∧
    ∀ p (u : ContinuationStrip (family p) (lower p) (upper p) input output)
      (_hp : 0 < p.1), ∃ j ∈ J,
      ∃ q : (charts j).toJointZeroChart.PositiveSourceZero,
        ((charts j).toJointZeroChart.positiveHomeomorph q).val.val =
          nativePoint family lower upper input output p u ∧
        q.val.1.2 = p.1 ∧ q.val.2 = p.2 ∧
        (q.val.1.1, (q.val.1.2, q.val.2)) ∈ originalDomains j ∧
        originalSections j (q.val.1.1, (q.val.1.2, q.val.2)) = 0 ∧
        originalReadouts j (q.val.1.1, (q.val.1.2, q.val.2)) = u.map

/-- The countable native cover is derived from the exact original local
charts; the only coordinate change is canonical product reassociation. -/
theorem countableNativeJointZeroCover_of_localCharts
    [SecondCountableTopology CParam] [SecondCountableTopology M]
    (hLocal : LocalChartsAtPositiveSolutions family lower upper input output
      Fibre δ planes originalSections originalReadouts originalDomains charts) :
    CountableNativeJointZeroCover family lower upper input output
      Fibre δ planes originalSections originalReadouts originalDomains charts := by
  let : SecondCountableTopology
      (PositiveNativeCarrier (nativeTime family lower upper input output)) :=
    positiveNativeCarrier_secondCountable family lower upper input output
  let joint := fun j ↦ (charts j).toJointZeroChart
  have hCover : ∀ z, 0 < nativeTime family lower upper input output z →
      ∃ j, z ∈ (joint j).nativeDomain := by
    rintro ⟨⟨p, m⟩, u, hu⟩ hp
    change ContinuationStrip (family p) (lower p) (upper p) input output at u
    change u.map = m at hu
    subst m
    exact hLocal p u hp
  obtain ⟨J, hJ, hAll⟩ := exists_countable_positiveChart_zero_cover
    (nativeTime family lower upper input output)
    (nativeParameter family lower upper input output)
    (nativeMap family lower upper input output)
    (fun j ↦ StripW1p δ (planes j) 4)
    (fun j ↦ StripLp (E := Fibre j) 4) joint hCover
  refine ⟨J, hJ, ?_, ?_⟩
  · intro j _
    exact ⟨jointWeightedState_separable δ (planes j),
      (charts j).toJointZeroChart.positiveSourceDomain_open⟩
  · intro p u hp
    obtain ⟨j, hj, q, hq, ht, hc, hm⟩ :=
      hAll (nativePoint family lower upper input output p u) hp
    refine ⟨j, hj, q, congrArg Subtype.val hq, ht.symm, hc.symm, ?_, ?_, ?_⟩
    · exact q.property.1.1
    · exact q.property.2
    · exact hm.symm

end JainFirst.Unconditional.RelativeHomotopyChartCover
