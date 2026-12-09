module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces

/-!
# Boundary traces of the retained continuation preglue tubes: statement

Blueprint action `continuation-maps--breaking-boundary-traces` (lane `continuation_breaking_traces`):
"For each retained breaking tube, after a uniform radius restriction and an eventual neck threshold,
a point in either boundary tube slice lies on the actual K boundary brane at that source position if
and only if its inverse tube coordinate belongs to the retained trace plane."

`BreakingBoundaryTraces T` is the statement for ONE admissible retained family `T` of
`continuation-maps--breaking-uniform-frames` (`BreakingFrameFamily`, the common part of
`NegativeBreakingFrames` / `PositiveBreakingFrames` and of the class types), one field per clause:

* `radius` (`radius_pos`, `radius_le`): the uniform radius restriction, a number fixed with the
  family, i.e. independent of the neck length, at most the fixed tube radius;
* `start` (`start_le`): the eventual neck threshold (only thresholds may increase: `mono`);
* `lower_iff`: for every `R ≥ start`, every `s : ℝ` and every fibre vector `v` of the ball of radius
  `radius`, the point `tube.tube ((s, 0), v)` of the lower boundary slice of THE retained tube
  `(T.frames R _).tube` lies on `K`'s lower track at the source position `stripParameter s` (the
  actual lower brane there, `lower_support`) if and only if `v` (its inverse tube coordinate: the
  tube is injective on the ball) lies in the retained trace plane `(T.frames R _).planes false s`
  (the plane of the source `StripW1p δ planes 4`);
* `upper_iff`: the same on the upper boundary slice `(s, 1)` with `upper` and `planes true s`.

The forward implication is the frames field `lower_fibre` / `upper_fibre`; the reverse implication
is proved (Core.lean), never assumed. Corollaries for the consumer
`continuation-maps--breaking-nearby-coordinates`: `lower_iff_brane` / `upper_iff_brane` (the brane
form) and `lower_mem_planes` / `upper_mem_planes` (the literal inverse coordinate of a point on the
track lies in the plane).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]

/-- **The boundary traces of one admissible retained family** `T`: a radius fixed with the family
(independent of the neck length), an eventual neck threshold, and for every neck length beyond it
the two-sided identification of the boundary traces: a point of either boundary slice of the
retained tube lies on `K`'s track (the actual brane) at that source position if and only if its
fibre coordinate lies in the retained trace plane. -/
structure BreakingBoundaryTraces {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {input output : C(ChordInterval, M)}
    {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) where
  /-- The uniform radius restriction (fixed with the family, independent of the neck length). -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- It is at most the fixed tube radius. -/
  radius_le : radius ≤ T.coefficients.radius
  /-- The eventual neck threshold. -/
  start : ℝ
  start_le : T.start ≤ start
  /-- **Lower boundary slice**: on `K`'s lower track at the source position iff in the lower trace
  plane. -/
  lower_iff : ∀ (R : ℝ) (hR : start ≤ R) (s : ℝ) (v : X), v ∈ ball (0 : X) radius →
    ((T.frames R (start_le.trans hR)).tube.tube ((s, 0), v) ∈ lower (stripParameter s) ↔
      v ∈ (T.frames R (start_le.trans hR)).planes false s)
  /-- **Upper boundary slice**: on `K`'s upper track at the source position iff in the upper trace
  plane. -/
  upper_iff : ∀ (R : ℝ) (hR : start ≤ R) (s : ℝ) (v : X), v ∈ ball (0 : X) radius →
    ((T.frames R (start_le.trans hR)).tube.tube ((s, 1), v) ∈ upper (stripParameter s) ↔
      v ∈ (T.frames R (start_le.trans hR)).planes true s)

namespace BreakingBoundaryTraces

variable {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M} {input output : C(ChordInterval, M)}
  {preglue : ℝ → C(Square, M)}
  {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}

/-- Increasing the threshold keeps the radius and both identifications ("only thresholds may
increase"). -/
def mono (B : BreakingBoundaryTraces T) (R₁ : ℝ) (h : B.start ≤ R₁) : BreakingBoundaryTraces T where
  radius := B.radius
  radius_pos := B.radius_pos
  radius_le := B.radius_le
  start := R₁
  start_le := B.start_le.trans h
  lower_iff R hR := B.lower_iff R (h.trans hR)
  upper_iff R hR := B.upper_iff R (h.trans hR)

/-- The boundary traces of a family give those of the family with a raised start
(`BreakingFrameFamily.mono`), with the same radius. -/
def ofFamilyMono (B : BreakingBoundaryTraces T) (R₁ : ℝ) (h : T.start ≤ R₁) :
    BreakingBoundaryTraces (T.mono R₁ h) where
  radius := B.radius
  radius_pos := B.radius_pos
  radius_le := B.radius_le
  start := max B.start R₁
  start_le := le_max_right _ _
  lower_iff R hR := B.lower_iff R ((le_max_left _ _).trans hR)
  upper_iff R hR := B.upper_iff R ((le_max_left _ _).trans hR)

/-- **Brane form, lower side**: on the actual lower brane at the source position iff in the lower
trace plane. -/
theorem lower_iff_brane (B : BreakingBoundaryTraces T) (R : ℝ) (hR : B.start ≤ R) (s : ℝ) (v : X)
    (hv : v ∈ ball (0 : X) B.radius) :
    (T.frames R (B.start_le.trans hR)).tube.tube ((s, 0), v) ∈
        (lowerBrane (stripParameter s)).support ↔
      v ∈ (T.frames R (B.start_le.trans hR)).planes false s := by
  rw [(T.frames R (B.start_le.trans hR)).lower_support]
  exact B.lower_iff R hR s v hv

/-- **Brane form, upper side**: on the actual upper brane at the source position iff in the upper
trace plane. -/
theorem upper_iff_brane (B : BreakingBoundaryTraces T) (R : ℝ) (hR : B.start ≤ R) (s : ℝ) (v : X)
    (hv : v ∈ ball (0 : X) B.radius) :
    (T.frames R (B.start_le.trans hR)).tube.tube ((s, 1), v) ∈
        (upperBrane (stripParameter s)).support ↔
      v ∈ (T.frames R (B.start_le.trans hR)).planes true s := by
  rw [(T.frames R (B.start_le.trans hR)).upper_support]
  exact B.upper_iff R hR s v hv

/-- **The literal inverse coordinate, lower side** (consumer form): if the retained tube carries the
fibre coordinate `y` of the ball of the uniform radius at `(s, 0)` to a point `p` of `K`'s lower
track at that source position, then `y` lies in the lower trace plane. -/
theorem lower_mem_planes (B : BreakingBoundaryTraces T) (R : ℝ) (hR : B.start ≤ R) (s : ℝ)
    {y : X} (hy : y ∈ ball (0 : X) B.radius) {p : M} (hp : p ∈ lower (stripParameter s))
    (hyp : (T.frames R (B.start_le.trans hR)).tube.tube ((s, 0), y) = p) :
    y ∈ (T.frames R (B.start_le.trans hR)).planes false s :=
  (B.lower_iff R hR s y hy).1 (hyp ▸ hp)

/-- **The literal inverse coordinate, upper side** (consumer form). -/
theorem upper_mem_planes (B : BreakingBoundaryTraces T) (R : ℝ) (hR : B.start ≤ R) (s : ℝ)
    {y : X} (hy : y ∈ ball (0 : X) B.radius) {p : M} (hp : p ∈ upper (stripParameter s))
    (hyp : (T.frames R (B.start_le.trans hR)).tube.tube ((s, 1), y) = p) :
    y ∈ (T.frames R (B.start_le.trans hR)).planes true s :=
  (B.upper_iff R hR s y hy).1 (hyp ▸ hp)

end BreakingBoundaryTraces

end JainFirst.Unconditional.ContinuationBreakingTraces
