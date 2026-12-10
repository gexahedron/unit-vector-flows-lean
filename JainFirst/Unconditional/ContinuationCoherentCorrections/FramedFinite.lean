module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Framed
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Finite

/-!
# A single Newton family for all original continuation breakings

The finite index may include different selected continuation problems,
different endpoint pairs and both breaking signs.  The geometric model,
target manifold, continuation datum and feature space may vary with that
index.  The retained weight is shared, and every equation, inverse, phase,
frame, tube and boundary track is the original supplied one.

The residual estimates and nonlinear estimates are read from their actual
retained-frame theorems.  The finite Newton construction chooses common
constants before the breaking and neck, and selects the zeros once on the
dependent sum of all original admitted neck rays.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingNonlinear
open JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {ι : Type} {X H M Amb Feature : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, FiniteDimensional ℝ (X i)]
  [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (X i) (H i)}
  [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, NormedAddCommGroup (Amb i)] [∀ i, NormedSpace ℝ (Amb i)]
  [∀ i, NormedAddCommGroup (Feature i)] [∀ i, NormedSpace ℝ (Feature i)]
  [∀ i, ProperSpace (Feature i × (Point →L[ℝ] Feature i))]
  {form : ∀ i, SmoothTwoForm (I i) (M i)}
  {K : ∀ i, ContinuationData (form i)} {δ : ℝ}
  {lower upper : ∀ i, ChordInterval → Set (M i)}
  {lowerBrane upperBrane : ∀ i, ChordInterval → BraneData (I i) (M i)}
  {incl : ∀ i, SmoothEmbedding (I i) 𝓘(ℝ, Amb i) ∞ (M i) (Amb i)}
  {input output : ∀ i, C(ChordInterval, M i)}
  {preglue : ∀ i, ℝ → C(Square, M i)}
  (T : ∀ i, BreakingFrameFamily (incl i) (Feature i) (K i) δ
    (lower i) (upper i) (lowerBrane i) (upperBrane i) (input i) (output i) (preglue i))
  (phase : ∀ i, ∀ R : Ici (T i).start, framedSource (T i) R →L[ℝ] ℝ)
  (A : ∀ i, FramedSliceInverse (T i) (phase i))

/-- An original breaking together with an admitted original neck. -/
abbrev FramedFiniteParameter : Type := Σ i : ι, Ici (A i).neck

/-- The same neck in the original retained frame ray. -/
def framedFiniteRay (p : FramedFiniteParameter T phase A) : Ici (T p.1).start :=
  ⟨p.2.val, (A p.1).start_le.trans p.2.property⟩

/-- The original weighted source, with its member's actual trace planes. -/
abbrev framedFiniteSource (p : FramedFiniteParameter T phase A) :=
  framedSource (T p.1) (framedFiniteRay T phase A p)

/-- The original full-strip target of the same selected problem. -/
abbrev framedFiniteTarget (p : FramedFiniteParameter T phase A) := StripLp (E := X p.1) 4

/-- The literal original restored section. -/
def framedFiniteSection (p : FramedFiniteParameter T phase A) :
    framedFiniteSource T phase A p → framedFiniteTarget T phase A p :=
  ((T p.1).frames p.2.val ((A p.1).start_le.trans p.2.property)).sectionMap

/-- The centre derivative of that same section. -/
def framedFiniteDerivative (p : FramedFiniteParameter T phase A) :
    framedFiniteSource T phase A p →L[ℝ] framedFiniteTarget T phase A p :=
  fderiv ℝ (framedFiniteSection T phase A p) 0

/-- The preceding sliced inverse is retained without another choice. -/
def framedFiniteInverse (p : FramedFiniteParameter T phase A) :
    framedFiniteTarget T phase A p →L[ℝ] framedFiniteSource T phase A p :=
  (A p.1).inverse p.2

/-- The complete original coordinate region. -/
def framedFiniteRegion (p : FramedFiniteParameter T phase A) :
    Set (framedFiniteSource T phase A p) :=
  ((T p.1).frames p.2.val ((A p.1).start_le.trans p.2.property)).tube.region

variable (hδ : 0 ≤ δ)

/-- A single correction family on the heterogeneous original carrier.
Only scalar residual bounds and the newly constructed states are selected. -/
structure FiniteFramedCorrections where
  memberRate : ι → ℝ
  memberRate_pos : ∀ i, 0 < memberRate i
  memberStart : ι → ℝ
  inverse_neck_le : ∀ i, (A i).neck ≤ memberStart i
  family : FiniteSliceCorrections
    (fun p : FramedFiniteParameter T phase A ↦ p.1) (fun p ↦ p.2.val)
    (framedFiniteSection T phase A) (framedFiniteDerivative T phase A)
    (framedFiniteInverse T phase A) (framedFiniteRegion T phase A)
    (fun i ↦ (familyRemainderBound (T i) hδ).radius) memberRate memberStart

/-- Construct the common constants and zeros for all supplied original
breakings at once.  The finite carrier and the original sliced inverses are
the precise preceding action inputs; no zero-family existence is assumed. -/
theorem nonempty_finiteFramedCorrections [Finite ι]
    (hResidual : ∀ i, ResidualDecay (T i)) :
    Nonempty (FiniteFramedCorrections T phase A hδ) := by
  classical
  choose κ hκ C₀ hC₀ N₀ hN₀ hErr using fun i ↦ (hResidual i).centreEstimate
  let remainder (i : ι) := familyRemainderBound (T i) hδ
  let start (i : ι) := max (A i).neck (N₀ i)
  letI : ∀ p : FramedFiniteParameter T phase A,
      CompleteSpace (framedFiniteSource T phase A p) := fun p ↦
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨S⟩ := nonempty_finiteSliceCorrections
    (fun p : FramedFiniteParameter T phase A ↦ p.1) (fun p ↦ p.2.val)
    (framedFiniteSection T phase A) (framedFiniteDerivative T phase A)
    (framedFiniteInverse T phase A) (framedFiniteRegion T phase A)
    (fun i ↦ (remainder i).radius) (fun i ↦ (A i).bound)
    (fun i ↦ (remainder i).constant) κ C₀ start
    (fun i ↦ (remainder i).radius_pos) (fun i ↦ (A i).bound_pos)
    (fun i ↦ (remainder i).constant_nonneg) hκ hC₀
    (fun p ↦ ((remainder p.1).estimate p.2.val
      ((A p.1).start_le.trans p.2.property)).1)
    (fun p ↦ (A p.1).right_inverse p.2)
    (fun p ↦ (A p.1).norm_le p.2)
    (fun p ↦ ((remainder p.1).estimate p.2.val
      ((A p.1).start_le.trans p.2.property)).2)
    (fun p hp ↦ hErr p.1 p.2.val ((le_max_right _ _).trans hp)
      ((A p.1).start_le.trans p.2.property))
  exact ⟨{
    memberRate := κ
    memberRate_pos := hκ
    memberStart := start
    inverse_neck_le := fun i ↦ le_max_left _ _
    family := S }⟩

namespace FiniteFramedCorrections

variable {T phase A hδ} (S : FiniteFramedCorrections T phase A hδ)

/-- The common threshold is beyond every original inverse threshold. -/
theorem inverse_neck_le_threshold (i : ι) : (A i).neck ≤ S.family.threshold :=
  (S.inverse_neck_le i).trans (S.family.member_start_le i)

/-- The common threshold is beyond every original retained frame start. -/
theorem frames_start_le_threshold (i : ι) : (T i).start ≤ S.family.threshold :=
  (A i).start_le.trans (S.inverse_neck_le_threshold i)

/-- The selected correction lies in the same original physical phase kernel. -/
theorem correction_phase_zero (p : FramedFiniteParameter T phase A)
    (hp : S.family.threshold ≤ p.2.val) :
    phase p.1 (framedFiniteRay T phase A p) (S.family.correction p hp) = 0 := by
  obtain ⟨_, _, _, hRange, _, _, _, _⟩ := S.family.correction_spec p hp
  exact ((A p.1).range_eq p.2).le hRange

/-- The chosen state solves the original retained restored equation. -/
theorem correction_original_zero (p : FramedFiniteParameter T phase A)
    (hp : S.family.threshold ≤ p.2.val) :
    ((T p.1).frames p.2.val ((A p.1).start_le.trans p.2.property)).sectionMap
      (S.family.correction p hp) = 0 := by
  obtain ⟨_, _, _, _, hZero, _, _, _⟩ := S.family.correction_spec p hp
  exact hZero

/-- The uniqueness clause is on the original physical one-phase slice. -/
theorem correction_unique_on_phase (p : FramedFiniteParameter T phase A)
    (hp : S.family.threshold ≤ p.2.val) (y : framedFiniteSource T phase A p)
    (hy : y ∈ closedBall (0 : framedFiniteSource T phase A p) S.family.radius)
    (hPhase : phase p.1 (framedFiniteRay T phase A p) y = 0)
    (hZero : ((T p.1).frames p.2.val ((A p.1).start_le.trans p.2.property)).sectionMap y = 0) :
    y = S.family.correction p hp := by
  obtain ⟨_, _, _, _, _, _, _, hUnique⟩ := S.family.correction_spec p hp
  exact hUnique y hy (((A p.1).range_eq p.2).symm.le hPhase) hZero

end FiniteFramedCorrections

end JainFirst.Unconditional.ContinuationCoherentCorrections
