module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-!
# The breaking preglue with an exact collar on both ends, and the moving-boundary cylindrical data

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

`BreakingPreglues K lower upper Pm Pp …` is the conjunction of the negative and positive retained
preglues for EVERY matched breaking of a continuation datum `K` with boundary tracks `lower`,
`upper`, in coordinates chosen from the endpoint datum and the matched chord; `breakingPreglues`
proves it from the two exact collars (moving tracks allowed).

For the moving-boundary cylindrical comparisons (noncompact edge-first ambient, zero Hamiltonian)
`nonempty_movingCoordinates` gives chord-flow coordinates at every chord between a lower graph
brane and the upper brane from published transversality; `movingCollarCoordinates` chooses them at
the negative (`chordStart`) or positive (`chordFinish`) collar of the moving track, for both
directions, using `retained_outgoing_tangent_isCompl` and (for the incoming test curve, stages
with `edge ∉ s`) `retained_incoming_tangent_isCompl`. `BaselineCylindricalBreakingPreglues` /
`baselineCylindricalBreakingPreglues` cover the baseline family `CylindricalContinuationFamily`
of continuation-data class (3) for `edge ∉ s`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000

/-! ## Two exact collars -/

section Generic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Every negative and every positive breaking of the continuation datum `K` (boundary tracks
`lower`, `upper`; endpoint data `Pm` with sets `L₀m`, `L₁m` and `Pp` with `L₀p`, `L₁p`) has the
retained preglue, in the coordinates `Cm`, `Cp` chosen from the endpoint datum and the chord. -/
def BreakingPreglues (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set M)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval, M)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    ∃ R₀ : ℝ, NegativeBreakingPreglueAt (Cm x) w u R₀) ∧
  (∀ (output : C(ChordInterval, M)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    ∃ R₀ : ℝ, PositiveBreakingPreglueAt (Cp x) w u R₀)

/-- Two exact collars give the retained preglue of every breaking at both ends. -/
theorem breakingPreglues {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M}
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) :
    BreakingPreglues K lower upper Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  ⟨fun _ x _ w u ↦ exists_negativeBreakingPreglueAt (Cm x) w u hm,
    fun _ x _ w u ↦ exists_positiveBreakingPreglueAt (Cp x) w u hp⟩

end Generic

/-! ## Coordinates for the moving-boundary cylindrical data -/

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "Amb" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel (RemainingDart edge)))
local notation "MovingModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))

section Moving

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Chord-flow coordinates (identity flow) at every chord of a zero-Hamiltonian datum on the
edge-first cylindrical ambient between a lower graph brane and the upper brane, from
transversality of the two brane embeddings. -/
theorem nonempty_movingCoordinates
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (hH : ∀ t x, A.hamiltonian (t, x) = 0) (P : StripData (sphereProductForm (Dart E)))
    {profile : ℝ → ℝ} (hprof : ContDiff ℝ ∞ profile) (s : Finset E)
    (htrans : ∀ p q, lowerEmbedding G φ edge P hprof p = upperEmbedding edge hR s q →
      IsCompl (mfderiv ((𝓘(ℝ)).prod IV) IA (lowerEmbedding G φ edge P hprof) p).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
          (upperEmbedding edge hR s) q).range)
    {L₀ : Set Amb} (h₀ : (lowerBrane G φ edge P hprof).support = L₀)
    (x : HamiltonianChord A L₀ (upperBrane edge hR s).support) :
    Nonempty (ChordFlowCoordinates A L₀ (upperBrane edge hR s).support x.val MovingModel) := by
  have hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))
  have := lowerBrane_isManifold G φ edge P hprof
  have := upperBrane_isManifold edge hR s
  have : (lowerBrane G φ edge P hprof).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod IV).Boundaryless
  have : (upperBrane edge hR s).model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  exact nonempty_zeroHCoordinates hω A hH (lowerBrane_isLagrangian G φ edge P hprof)
    (upperBrane_isLagrangian edge hR s) (fun p q hpq ↦ htrans p q hpq) h₀ rfl x

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (W : NativeCylindricalTestWindow hR) (a : Dart E → Vec3)

local notation "Track" => movingLowerTrack G edge hRef upper hUpper W a

/-- Chord-flow coordinates at every chord of a zero-Hamiltonian datum between the moving track at
a compactified end `c` and the upper brane, whenever that track value is the lower brane of the
outgoing test curve, or of the incoming one at a stage with `edge ∉ s`. The end-data certificate
`hEnd` of the cylindrical height is the published one. -/
theorem nonempty_movingCollarCoordinates
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (hH : ∀ t x, A.hamiltonian (t, x) = 0) (s : Finset E) (he : edge ∉ s) (forward : Bool)
    (c : ChordInterval) (incoming : Bool)
    (hc : Track forward c = if incoming then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support)
    (x : HamiltonianChord A (Track forward c) (upperBrane edge hR s).support) :
    Nonempty (ChordFlowCoordinates A (Track forward c) (upperBrane edge hR s).support x.val
      MovingModel) := by
  cases incoming with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    exact nonempty_movingCoordinates G φ edge hR A hH _ _ s
      (fun p q hpq ↦ retained_outgoing_tangent_isCompl G φ edge hR W hRef upper hUpper a hEnd s
        p q hpq) hc.symm x
  | true =>
    simp only [↓reduceIte] at hc
    exact nonempty_movingCoordinates G φ edge hR A hH _ _ s
      (fun p q hpq ↦ retained_incoming_tangent_isCompl G φ edge hR W hRef upper hUpper a hEnd s he
        p q hpq) hc.symm x

/-- The coordinates chosen once at a chord of the moving problem's end datum at the compactified
end `c` of its track. -/
def movingCollarCoordinates
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (hH : ∀ t x, A.hamiltonian (t, x) = 0) (s : Finset E) (he : edge ∉ s) (forward : Bool)
    (c : ChordInterval) (incoming : Bool)
    (hc : Track forward c = if incoming then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support)
    (x : HamiltonianChord A (Track forward c) (upperBrane edge hR s).support) :
    ChordFlowCoordinates A (Track forward c) (upperBrane edge hR s).support x.val MovingModel :=
  Classical.choice (nonempty_movingCollarCoordinates G φ edge hR hRef upper hUpper W a hEnd A hH s
    he forward c incoming hc x)

private theorem bool_cases_swap {α : Sort*} (b : Bool) (x y : α) :
    (if b then x else y) = (if !b then y else x) := by
  cases b <;> rfl

omit [Fact (R < 1 / 8)] in
/-- The track value at the negative end is the outgoing curve's brane for `forward = true` and the
incoming curve's for `forward = false`, given the negative collar clause of the family. -/
theorem track_start_eq (forward : Bool)
    (hneg : ∀ c : ChordInterval, (c = chordStart ∨ ∃ r : ℝ, r ≤ 0 ∧ c = stripParameter r) →
      Track forward c = if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support) :
    Track forward chordStart = if !forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support := by
  exact (hneg chordStart (Or.inl rfl)).trans (bool_cases_swap forward _ _)

omit [Fact (R < 1 / 8)] in
/-- The track value at the positive end is the incoming curve's brane for `forward = true` and the
outgoing curve's for `forward = false`, given the positive collar clause of the family. -/
theorem track_finish_eq (forward : Bool)
    (hpos : ∀ c : ChordInterval, (c = chordFinish ∨ ∃ r : ℝ, 1 ≤ r ∧ c = stripParameter r) →
      Track forward c = if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support) :
    Track forward chordFinish = if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support :=
  hpos chordFinish (Or.inl rfl)

/-- The exact negative collar of a moving-boundary family whose lower track has the negative collar
clause and whose upper track is fixed. -/
theorem movingNegativeExactCollar {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)}
    {A : StripData (NativeCylindricalEdgeFirst.edgeForm RD)} (hK : K.ExactOnStripData A (Iic 0))
    (forward : Bool) (s : Finset E)
    (hneg : ∀ c : ChordInterval, (c = chordStart ∨ ∃ r : ℝ, r ≤ 0 ∧ c = stripParameter r) →
      Track forward c = if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support) :
    NegativeExactCollar K (Track forward) (fun _ ↦ (upperBrane edge hR s).support) A
      (Track forward chordStart) (upperBrane edge hR s).support :=
  ⟨hK, fun c hc ↦ (hneg c hc).trans (hneg chordStart (Or.inl rfl)).symm, fun _ _ ↦ rfl⟩

/-- The exact positive collar of a moving-boundary family whose lower track has the positive collar
clause and whose upper track is fixed. -/
theorem movingPositiveExactCollar {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)}
    {A : StripData (NativeCylindricalEdgeFirst.edgeForm RD)} (hK : K.ExactOnStripData A (Ici 1))
    (forward : Bool) (s : Finset E)
    (hpos : ∀ c : ChordInterval, (c = chordFinish ∨ ∃ r : ℝ, 1 ≤ r ∧ c = stripParameter r) →
      Track forward c = if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support) :
    PositiveExactCollar K (Track forward) (fun _ ↦ (upperBrane edge hR s).support) A
      (Track forward chordFinish) (upperBrane edge hR s).support :=
  ⟨hK, fun c hc ↦ (hpos c hc).trans (hpos chordFinish (Or.inl rfl)).symm, fun _ _ ↦ rfl⟩

/-! ## The baseline cylindrical family (continuation-data class (3)) -/

/-- The baseline moving-boundary comparison family over `actualSharedData`, member `b`, at a stage
with `edge ∉ s`: every breaking at both ends has the retained preglue. -/
def BaselineCylindricalBreakingPreglues (s : Finset E) (forward : Bool) (he : edge ∉ s)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a forward)
    (b : JainFirst.Analysis.HilbertParameters) : Prop :=
  BreakingPreglues (K.family.data b) (Track forward) (fun _ ↦ (upperBrane edge hR s).support)
    (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
    (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
    (Track forward chordStart) (upperBrane edge hR s).support
    (Track forward chordFinish) (upperBrane edge hR s).support
    (movingCollarCoordinates G φ edge hR hRef upper hUpper W a hEnd _
      (actualSharedData_hamiltonian edge hRef upper hUpper s a _) s he forward chordStart
      (!forward) (track_start_eq G φ edge hR hRef upper hUpper W a forward K.lower_negative_collar))
    (movingCollarCoordinates G φ edge hR hRef upper hUpper W a hEnd _
      (actualSharedData_hamiltonian edge hRef upper hUpper s a _) s he forward chordFinish
      forward (track_finish_eq G φ edge hR hRef upper hUpper W a forward K.lower_positive_collar))

/-- The baseline moving-boundary comparison family has the retained preglue at every member. -/
theorem baselineCylindricalBreakingPreglues (s : Finset E) (forward : Bool) (he : edge ∉ s)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a forward)
    (b : JainFirst.Analysis.HilbertParameters) :
    BaselineCylindricalBreakingPreglues G φ edge hR hRef upper hUpper W a s forward he hEnd K b :=
  breakingPreglues
    (movingNegativeExactCollar G φ edge hR hRef upper hUpper W a (K.family.exact_negative b)
      forward s K.lower_negative_collar)
    (movingPositiveExactCollar G φ edge hR hRef upper hUpper W a (K.family.exact_positive b)
      forward s K.lower_positive_collar) _ _

end Moving

end JainFirst.Unconditional.ContinuationBreakingPreglue
