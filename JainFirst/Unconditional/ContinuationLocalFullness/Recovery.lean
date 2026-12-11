module

public import JainFirst.Unconditional.ContinuationLocalFullness.Curve
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces

/-!
# Local fullness of the same retained continuation corrections

The original framed family, its supplied states and their literal native
recoveries are fixed before the theorem. A later threshold only restricts
these functions. Once the original continuity, neck injectivity and retained
index-one premises are supplied, every interval of these exact tube maps
contains a neighbourhood in the original native index-one fibre.

No correction, frame, continuation parameter, weight, brane or endpoint is
reselected. This theorem does not construct the upstream coherent family or
replace its index attachment by the index of another chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  Pairwise.NativeSelectedContinuationRegularity ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {a : Λ}

/-- Restriction of the already chosen native recovery to a later open ray.
Only its neck domain changes. -/
def retainedRecoveryRay {N₀ : ℝ}
    (u : ∀ R : ℝ, N₀ ≤ R → ContinuationStrip (family.data a) lower upper input output)
    (N : ℝ) (hN : N₀ ≤ N) :
    Ioi N → ContinuationStrip (family.data a) lower upper input output :=
  fun r ↦ u r.val (hN.trans r.property.le)

omit [ProperSpace E] in
/-- Increasing the ray threshold preserves the same physical recovery. -/
theorem retainedRecoveryRay_readout {N₀ : ℝ}
    (u : ∀ R : ℝ, N₀ ≤ R → ContinuationStrip (family.data a) lower upper input output)
    (N : ℝ) (hN : N₀ ≤ N) (r : Ioi N) :
    (retainedRecoveryRay u N hN r).map = (u r.val (hN.trans r.property.le)).map := rfl

variable {Amb F : Type}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {preglue : ℝ → C(Square, M)}

/-- The original same-correction conclusion in literal tube-map form.
The states may be those of any supplied coherent correction family; no
norm bound or additional analytic estimate is needed for this topological
deduction once the named input actions hold. -/
theorem retainedCorrections_localFullness
    (T : BreakingFrameFamily incl F (family.data a) δ lower upper lowerBrane upperBrane
      input output preglue)
    (N₀ : ℝ) (hStart : T.start ≤ N₀)
    (x : ∀ R : ℝ, ∀ hR : N₀ ≤ R,
      StripW1p δ (T.frames R (hStart.trans hR)).planes 4)
    (u : ∀ R : ℝ, N₀ ≤ R → ContinuationStrip (family.data a) lower upper input output)
    (hMap : ∀ R hR, (T.frames R (hStart.trans hR)).tube.map (x R hR) = (u R hR).map)
    (N : ℝ) (hN : N₀ ≤ N)
    (hContinuous : Continuous fun r : Ioi N ↦ (retainedRecoveryRay u N hN r).map)
    (hInjective : Injective fun r : Ioi N ↦ (retainedRecoveryRay u N hN r).map)
    (hIndex : ∀ r : Ioi N, HasRetainedIndexOneMap (Z := Z) family δ lower upper
      lowerBrane upperBrane input output a (nativeMap (retainedRecoveryRay u N hN r)))
    (r : Ioi N) {J : Set ℝ} (hJ : IsOpen J) (hr : r.val ∈ J) :
    {m : IndexOneFibre (Z := Z) family δ lower upper lowerBrane upperBrane input output a |
      ∃ s : Ioi N, s.val ∈ J ∧
        (T.frames s.val (hStart.trans (hN.trans s.property.le))).tube.map
          (x s.val (hN.trans s.property.le)) = m.val.val} ∈
      𝓝 (indexOneRay (retainedRecoveryRay u N hN) hIndex r) := by
  have h := indexOneRay_openInterval (retainedRecoveryRay u N hN)
    hContinuous hInjective hIndex r hJ hr
  apply mem_of_superset h
  rintro m ⟨s, hs, rfl⟩
  exact ⟨s, hs, hMap s.val (hN.trans s.property.le)⟩

/-- The same correction family gives an open embedding after restriction
to the common later ray. This is the punctured-collar input; boundary
convergence and coverage remain the separate original actions. -/
theorem retainedCorrections_isOpenEmbedding
    {N₀ : ℝ}
    (u : ∀ R : ℝ, N₀ ≤ R → ContinuationStrip (family.data a) lower upper input output)
    (N : ℝ) (hN : N₀ ≤ N)
    (hContinuous : Continuous fun r : Ioi N ↦ (retainedRecoveryRay u N hN r).map)
    (hInjective : Injective fun r : Ioi N ↦ (retainedRecoveryRay u N hN r).map)
    (hIndex : ∀ r : Ioi N, HasRetainedIndexOneMap (Z := Z) family δ lower upper
      lowerBrane upperBrane input output a (nativeMap (retainedRecoveryRay u N hN r))) :
    IsOpenEmbedding (indexOneRay (retainedRecoveryRay u N hN) hIndex) :=
  indexOneRay_isOpenEmbedding (retainedRecoveryRay u N hN) hContinuous hInjective hIndex

end JainFirst.Unconditional.ContinuationLocalFullness
