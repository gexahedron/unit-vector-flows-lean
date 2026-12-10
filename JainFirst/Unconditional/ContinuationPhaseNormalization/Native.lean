module

public import JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral
public import JainFirst.Unconditional.ContinuationPhaseNormalization.PhaseReturn
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence

/-!
# Phase normalization for the original continuation end readings

The theorem takes the mathematical fields of the supplied reference phase,
not a continuous-return hypothesis. It derives the return from that same
phase's normalized physical derivative. The source maps and the limiting
autonomous representative are unchanged, and no new subsequence is taken.

The final native consumers are universal in the continuation datum, moving
tracks, complete endpoints and original positive weight. Consequently they
apply to each required compact or moving paper continuation problem. The
only sequence input used is the value part of its original smooth reading.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhaseNormalization

open Floer NativeInterface.V2 ContinuationLimitUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
  (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞

/-- The small shifts are constructed from the same raw reference phase data.
No already-normalized sequence, continuous return, or different phase is an input. -/
theorem exists_reference_small_returns
    (S : SpatialStripTube I (M := M) δ planes)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : E →L[ℝ] ℝ) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (m : ℕ → C(Point, M)) (hm : Tendsto m atTop (𝓝 (physicalReadback u.map))) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        physicalTranslate (q n) (m n) ∈ referenceDomain (I := I) β C a₀ ∧
        referencePhase (I := I) β ℓ C a₀ (physicalTranslate (q n) (m n)) = 0 := by
  obtain ⟨hu, hzero⟩ :=
    reference_phase_centre S β hInterior ℓ C hSource hGraph u a₀ hCentre
  exact exists_small_returns_of_normalized_phase
    (referenceDomain (I := I) β C a₀) (referenceDomain_isOpen (I := I) β hCompact C a₀)
    (referencePhase (I := I) β ℓ C a₀)
    (referencePhase_continuousOn (I := I) β hβ.continuous hCompact ℓ C a₀)
    (physicalReadback u.map) hu hzero
    (reference_phase_hasDerivAt S β hβ hCompact hInterior ℓ C hSource hGraph
      u a₀ hCentre hNorm) m hm

/-- Negative breaking: the fixed phase vanishes on the literal `v_n(s-R_n,t)`
readback, and the neck differs from the original centre magnitude by `o(1)`. -/
theorem exists_reference_negative_necks
    (S : SpatialStripTube I (M := M) δ planes)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : E →L[ℝ] ℝ) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (w : ℕ → C(Square, M)) (a : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    (hReading : CompactReading w a u.map) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧
        physicalTranslate (R n) (physicalReadback (w n)) ∈ referenceDomain (I := I) β C a₀ ∧
        referencePhase (I := I) β ℓ C a₀
          (physicalTranslate (R n) (physicalReadback (w n))) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (R n) (physicalReadback (w n))) atTop
        (𝓝 (physicalReadback u.map)) := by
  have hm := physicalProfile_tendsto_of_compact_windows w u.map a hReading
  obtain ⟨q, hq, hRoot⟩ := exists_reference_small_returns S β hβ hCompact hInterior
    ℓ C hSource hGraph u a₀ hCentre hNorm _ hm
  exact exists_negative_normalized_necks_of_small_returns
    (fun n ↦ physicalReadback (w n)) (physicalReadback u.map) a q hq hRoot ha hm

/-- Positive breaking: the same phase vanishes on the literal `v_n(s+R_n,t)`
readback. Only the end reading is shifted; the source maps are unchanged. -/
theorem exists_reference_positive_necks
    (S : SpatialStripTube I (M := M) δ planes)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : E →L[ℝ] ℝ) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (w : ℕ → C(Square, M)) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hReading : CompactReading w a u.map) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧
        physicalTranslate (-R n) (physicalReadback (w n)) ∈ referenceDomain (I := I) β C a₀ ∧
        referencePhase (I := I) β ℓ C a₀
          (physicalTranslate (-R n) (physicalReadback (w n))) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (-R n) (physicalReadback (w n))) atTop
        (𝓝 (physicalReadback u.map)) := by
  have hm := physicalProfile_tendsto_of_compact_windows w u.map a hReading
  obtain ⟨q, hq, hRoot⟩ := exists_reference_small_returns S β hβ hCompact hInterior
    ℓ C hSource hGraph u a₀ hCentre hNorm _ hm
  exact exists_positive_normalized_necks_of_small_returns
    (fun n ↦ physicalReadback (w n)) (physicalReadback u.map) a q hq hRoot ha hm

variable {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {continuationInput continuationOutput : C(ChordInterval, M)}

/-- Native negative-end consumer on the same continuation sequence and supplied
autonomous representative. Its original central reading is retained literally. -/
theorem native_negative_phase_normalization
    (S : SpatialStripTube I (M := M) δ planes)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : E →L[ℝ] ℝ) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (w : ℕ → ContinuationStrip D lower upper continuationInput continuationOutput)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    (hEnd : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (central : C(Square, M))
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) central) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧
        physicalTranslate (R n) (physicalReadback ((w n).map)) ∈ referenceDomain (I := I) β C a₀ ∧
        referencePhase (I := I) β ℓ C a₀
          (physicalTranslate (R n) (physicalReadback ((w n).map))) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (R n) (physicalReadback ((w n).map))) atTop
        (𝓝 (physicalReadback u.map)) ∧
      SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) central := by
  obtain ⟨R, hR, hError, hZero, hNew⟩ := exists_reference_negative_necks
    S β hβ hCompact hInterior ℓ C hSource hGraph u a₀ hCentre hNorm
    (fun n ↦ (w n).map) a ha hEnd.values
  exact ⟨R, hR, hError, hZero, hNew, hCentral⟩

/-- Native positive-end consumer on the same continuation datum, tracks, full
endpoints, weight, frame, phase and original limiting strip. -/
theorem native_positive_phase_normalization
    (S : SpatialStripTube I (M := M) δ planes)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : E →L[ℝ] ℝ) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (w : ℕ → ContinuationStrip D lower upper continuationInput continuationOutput)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hEnd : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (central : C(Square, M))
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) central) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧
        physicalTranslate (-R n) (physicalReadback ((w n).map)) ∈ referenceDomain (I := I) β C a₀ ∧
        referencePhase (I := I) β ℓ C a₀
          (physicalTranslate (-R n) (physicalReadback ((w n).map))) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (-R n) (physicalReadback ((w n).map))) atTop
        (𝓝 (physicalReadback u.map)) ∧
      SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) central := by
  obtain ⟨R, hR, hError, hZero, hNew⟩ := exists_reference_positive_necks
    S β hβ hCompact hInterior ℓ C hSource hGraph u a₀ hCentre hNorm
    (fun n ↦ (w n).map) a ha hEnd.values
  exact ⟨R, hR, hError, hZero, hNew, hCentral⟩

end JainFirst.Unconditional.ContinuationPhaseNormalization
