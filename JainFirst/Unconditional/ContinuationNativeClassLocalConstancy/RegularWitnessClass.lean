module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessRegion
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.Floer.StripParameterInverse

/-! Local constancy around an actual represented regular solution in the
original retained native chart. The centre need not be the solution under
consideration. No chart or weight is selected again. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance regularWitnessClassFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval,M)}

/-- The actual fixed-parameter native fibre has a compact-open class
neighbourhood at each represented regular solution. Both full chords are
unchanged, and the two native tracks are read only in their given labels. -/
theorem exists_native_signedClass_neighborhood_of_regularAt
    {a : Λ} (u : ContinuationStrip (family.data a) lower upper input output)
    (hReg : NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output (a,u.map))
    {low high : Set M} (hLo : ∀ s, lower s ⊆ low) (hHi : ∀ s, upper s ⊆ high) :
    ∃ U : Set C(Square,M), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip (family.data a) lower upper input output, v.map ∈ U →
        signedSquareClass (stripLabels low high) false true u.map
            (fun s ↦ hLo s (u.atLower s)) (fun s ↦ hHi s (u.atUpper s)) =
          signedSquareClass (stripLabels low high) false true v.map
            (fun s ↦ hLo s (v.atLower s)) (fun s ↦ hHi s (v.atUpper s)) := by
  obtain ⟨C,x,hDom,hCore,hMap,hZero,_,_,_⟩ := hReg
  have hx := C.tube.core_subset_region hCore
  obtain ⟨U,hU,hCenter,hRecovery⟩ :=
    exists_native_neighborhood_of_retained_regular_witness C u hx hDom hZero hMap
  have hSides (y : StripW1p δ C.planes 4) (hy : y ∈ C.tube.region) (s : ChordInterval) :
      C.tube.map y (s,chordStart) ∈ lower s ∧ C.tube.map y (s,chordFinish) ∈ upper s := by
    by_cases h₀ : s = chordStart
    · subst s
      rw [(C.full_ends y chordStart).1,(C.full_ends y chordFinish).1,
        ← C.centre.atOutput chordStart,← C.centre.atOutput chordFinish]
      exact ⟨C.centre.atLower _,C.centre.atUpper _⟩
    by_cases h₁ : s = chordFinish
    · subst s
      rw [(C.full_ends y chordStart).2,(C.full_ends y chordFinish).2,
        ← C.centre.atInput chordStart,← C.centre.atInput chordFinish]
      exact ⟨C.centre.atLower _,C.centre.atUpper _⟩
    have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne s.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
        lt_of_le_of_ne s.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
    have hh := C.full_sides y hy (finiteStripParameter s)
    rwa [stripParameter_finiteStripParameter s hs] at hh
  have hClass {w : C(Square,M)} {y : StripW1p δ C.planes 4}
      (hy : y ∈ C.tube.region) (hMapY : C.tube.map y = w)
      (hw₀ : ∀ s, w (s,0) ∈ low) (hw₁ : ∀ s, w (s,1) ∈ high) :
      signedSquareClass (stripLabels low high) false true C.centre.map
          (fun s ↦ hLo s (C.centre.atLower s)) (fun s ↦ hHi s (C.centre.atUpper s)) =
        signedSquareClass (stripLabels low high) false true w hw₀ hw₁ :=
    signedSquareClass_eq_of_regional_native_readout C.tube hLo hHi C.full_ends hSides
      hy C.centre_map hMapY _ _ hw₀ hw₁
  refine ⟨U,hU,hCenter,fun v hv ↦ ?_⟩
  obtain ⟨y,hy,hY,_⟩ := hRecovery v hv
  exact (hClass hx hMap (fun s ↦ hLo s (u.atLower s)) (fun s ↦ hHi s (u.atUpper s))).symm.trans
    (hClass hy hY (fun s ↦ hLo s (v.atLower s)) (fun s ↦ hHi s (v.atUpper s)))

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_signedClass_neighborhood_of_regularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_signedClass_neighborhood_of_regularAt
