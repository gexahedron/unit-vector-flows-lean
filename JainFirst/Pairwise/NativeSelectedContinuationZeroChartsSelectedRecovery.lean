module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsInterior
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Floer.StripParameterInverse

/-! The exact producer record feeds the entire completed-to-native
reconstruction via its own weak section formula. The only case distinction
is how the same physical tracks supply closed-edge smoothness. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M A Z Uχ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Uχ] [NormedSpace ℝ Uχ] [CompleteSpace Uχ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : Λ}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (family.data a₀) lower upper input output)
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
  (Cav : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)

omit [ProperSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] in
include u in
/-- The tube sides known at every finite length extend to the two missing
compactified corners by the literal chord identities, not a closed-brane or
constant-end assumption. -/
theorem continuation_selected_compactified_sides
    (hEnds : ∀ x t, S.map x (chordStart,t) = output t ∧ S.map x (chordFinish,t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ s,
      S.map x (stripParameter s,chordStart) ∈ lower (stripParameter s) ∧
        S.map x (stripParameter s,chordFinish) ∈ upper (stripParameter s)) :
    ∀ x ∈ S.region, ∀ t,
      S.map x (t,chordStart) ∈ lower t ∧ S.map x (t,chordFinish) ∈ upper t := by
  intro x hx t
  by_cases h₀ : t = chordStart
  · subst t
    rw [(hEnds x chordStart).1, (hEnds x chordFinish).1, ← u.atOutput chordStart,
      ← u.atOutput chordFinish]
    exact ⟨u.atLower _,u.atUpper _⟩
  by_cases h₁ : t = chordFinish
  · subst t
    rw [(hEnds x chordStart).2, (hEnds x chordFinish).2, ← u.atInput chordStart,
      ← u.atInput chordFinish]
    exact ⟨u.atLower _,u.atUpper _⟩
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne t.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  have hs := hSides x hx (finiteStripParameter t)
  rwa [stripParameter_finiteStripParameter t ht] at hs

omit [I.Boundaryless] in
/-- The selected full section yields the literal completed weak equation and
closed-edge compatibility inputs at the same parameter and physical map. -/
theorem continuation_selected_zero_weak_and_interior
    (hδ : 0 ≤ δ) (hMap : S.map 0 = u.map) {x : W} (hx : x ∈ S.region) (a : Λ)
    (hz : Ψ (x,a) = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ Cav.principal (a,Cav.background (z.re,z.im),v))
      (fun z v ↦ -Cav.zeroth (a,Cav.background (z.re,z.im),v))
      (fun z ↦ S.fullBoundedValue x (z.re,z.im)) ∧
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip := by
  have hz' := (congrFun Cav.section_eq (x,a)).symm.trans hz
  have hs : ContDiffOn ℝ ∞ (Cav.background : Point → Z) Floer.openStrip :=
    Cav.background_smooth.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)
  exact ⟨S.nativeContinuation_zero_isWeakCauchyRiemannOn family a₀ u hMap
    Cav.background Cav.domain Cav.domain_open Cav.principal Cav.zeroth Cav.principal_smooth
    Cav.zeroth_smooth Cav.background_mem Cav.principal_native Cav.zeroth_native hδ hx a hz',
    (S.nativeContinuation_zero_smooth_interior family a₀ u hMap Cav.background Cav.domain Cav.domain_open
      Cav.principal Cav.zeroth Cav.principal_smooth Cav.zeroth_smooth Cav.background_mem
      Cav.principal_native Cav.zeroth_native hδ hs hx a hz').2⟩

/-- Feed the exact selected weak equation into the actual track-specific
closed-edge argument, and produce a genuine finite-energy native strip. -/
theorem continuation_native_of_selected_completed_zero
    (hδ : 0 < δ) (hMap : S.map 0 = u.map) (hEnd : ContinuationStripFullEndJets u δ)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (normalize : A → M) {Oa : Set A} (hOa : IsOpen Oa)
    (hNormalize : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize Oa)
    (hImage : range i ⊆ Oa) (hLeft : LeftInverse normalize i)
    (feature : C(Square, Uχ)) (hFeature : ContDiffOn ℝ ∞ (stripMap feature) Floer.closedStrip)
    (readout : Uχ × E → A) (hReadout : ContDiff ℝ ∞ readout)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : E) S.radius,
      readout (stripMap feature z,v) = i (S.tube (z,v)))
    (B : ℝ) (hB : 0 ≤ B)
    (hBχ : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap feature) Floer.closedStrip z‖ ≤ B)
    (hCoreZero : ∀ x ∈ S.core, ∀ a, Ψ (x,a) = 0 ↔
      ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map x) z = 0)
    (hEnds : ∀ x t, S.map x (chordStart,t) = output t ∧ S.map x (chordFinish,t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ t,
      S.map x (t,chordStart) ∈ lower t ∧ S.map x (t,chordFinish) ∈ upper t)
    (hBoundary : ∀ x ∈ S.region, ∀ a,
      IsWeakCauchyRiemannOn 4 complexClosedStrip
        (fun z v ↦ Cav.principal (a,Cav.background (z.re,z.im),v))
        (fun z v ↦ -Cav.zeroth (a,Cav.background (z.re,z.im),v))
        (fun z ↦ S.fullBoundedValue x (z.re,z.im)) →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip) :
    ∀ x ∈ S.region, ∀ a, Ψ (x,a) = 0 →
      ∃ v : ContinuationStrip (family.data a) lower upper input output, v.map = S.map x := by
  intro x hx a hz
  obtain ⟨hWeak,hInterior⟩ := continuation_selected_zero_weak_and_interior u Cav hδ.le hMap hx a hz
  exact S.continuation_native_of_completed_zero i feature hFeature readout hReadout hRead family
    Ψ hCoreZero hEnds hSides normalize hOa hNormalize hImage hLeft hδ hx a hz
    (hBoundary x hx a hWeak hInterior) B hB hBχ a₀ u hMap hEnd hIn hOut

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
