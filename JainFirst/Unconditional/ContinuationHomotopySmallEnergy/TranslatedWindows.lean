module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedParameters
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
import Mathlib.Tactic.Linarith

/-!
# Exact windows of the same relative moving homotopy

Every local ball of radius at most one quarter belongs to a single actual
one-way window once the neck is at least one.  The two windows overlap;
the decision is made at the source centre and applies to the whole ball.
At short necks the two original autonomous tails lie outside one common
bounded source interval.  The coefficients and the true moving track
are read in the identical translated source coordinates.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

private theorem longitudinal_distance_lt {z q : R2} {r : ℝ} (hq : q ∈ ball z r) :
    |q.1-z.1| < r := by
  have h := mem_ball.1 hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at h
  exact h.1

/-- The entire local ball is in the left window when its centre is left
of the fixed overlap midpoint. -/
theorem long_neck_left_ball {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    {z : R2} (hz : z.1 ≤ 1/2) : ∀ q ∈ ball z r, q.1 ≤ T := by
  intro q hq
  have h := (abs_lt.1 (longitudinal_distance_lt hq)).2
  linarith

/-- The entire local ball is in the right window for every remaining
centre.  No gap or unexamined joining region is left between the cases. -/
theorem long_neck_right_ball {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    {z : R2} (hz : 1/2 ≤ z.1) : ∀ q ∈ ball z r, 1-T ≤ q.1 := by
  intro q hq
  have h := (abs_lt.1 (longitudinal_distance_lt hq)).1
  linarith

/-- One of the two literal one-way readings covers the whole ball. -/
theorem long_neck_local_window {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    (z : R2) :
    (∀ q ∈ ball z r, q.1 ≤ T) ∨ (∀ q ∈ ball z r, 1-T ≤ q.1) := by
  rcases le_total z.1 (1/2) with h | h
  · exact Or.inl (long_neck_left_ball hT hr h)
  · exact Or.inr (long_neck_right_ball hT hr h)

/-- At necks in [0,1], a centre left of -5/4 has its entire local ball
inside the original autonomous negative tail. -/
theorem short_neck_negative_ball {T r : ℝ} (hT : T ≤ 1) (hr : r ≤ 1/4)
    {z : R2} (hz : z.1 ≤ -(5/4)) : ∀ q ∈ ball z r, q.1 ≤ -T := by
  intro q hq
  have h := (abs_lt.1 (longitudinal_distance_lt hq)).2
  linarith

/-- The corresponding original autonomous positive tail starts at T+1. -/
theorem short_neck_positive_ball {T r : ℝ} (hT : T ≤ 1) (hr : r ≤ 1/4)
    {z : R2} (hz : 9/4 ≤ z.1) : ∀ q ∈ ball z r, T+1 ≤ q.1 := by
  intro q hq
  have h := (abs_lt.1 (longitudinal_distance_lt hq)).1
  linarith

/-- Every remaining short-neck window stays inside one fixed compact
longitudinal interval, before the neck or the strip is chosen. -/
theorem short_neck_central_ball {r : ℝ} (hr : r ≤ 1/4)
    {z : R2} (hz : z.1 ∈ Icc (-(5/4) : ℝ) (9/4)) :
    ∀ q ∈ ball z r, q.1 ∈ Icc (-(3/2) : ℝ) (5/2) := by
  intro q hq
  have h := abs_lt.1 (longitudinal_distance_lt hq)
  constructor <;> linarith [hz.1,hz.2,h.1,h.2]

section Coefficients

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

/-- Uniform local exactness refers to the same selected members and the
same relative directions at their actual finite-neck multiplier. -/
theorem translatedData_long_neck_ball {T r : ℝ} (hT : 1 ≤ T)
    (hr : r ≤ 1/4) (z : R2) :
    (∀ q ∈ ball z r,
      AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
        (affineMember Kfirst bfirst c.1 (relativeScale T)) q (q.1+T,q.2)) ∨
    (∀ q ∈ ball z r,
      AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
        (affineMember Ksecond bsecond c.2 (relativeScale T)) q (q.1-T,q.2)) := by
  rcases long_neck_local_window hT hr z with hleft | hright
  · exact Or.inl (fun q hq ↦ translatedData_left_affineMember
      Kfirst Ksecond bfirst bsecond c hT (hleft q hq) q.2)
  · exact Or.inr (fun q hq ↦ translatedData_right_affineMember
      Kfirst Ksecond bfirst bsecond c hT (hright q hq) q.2)

/-- The true original datum is autonomous on both common short-neck tails. -/
theorem translatedData_short_neck_tails {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    (translatedData Kfirst Ksecond bfirst bsecond T c).ExactOnStripData A
      (Iic (-1) ∪ Ici 2) := by
  have h := translatedData_exact_tails Kfirst Ksecond bfirst bsecond hT.1 c
  have hsub : Iic (-1 : ℝ) ∪ Ici 2 ⊆ Iic (-T) ∪ Ici (T+1) := by
    intro s hs
    rcases hs with hs | hs
    · exact Or.inl (by change s ≤ -T; change s ≤ -1 at hs; linarith [hT.2])
    · exact Or.inr (by change T+1 ≤ s; change 2 ≤ s at hs; linarith [hT.2])
  exact ⟨fun s hs t x ↦ h.hamiltonian s (hsub hs) t x,
    fun s hs t x ↦ h.complexStructure s (hsub hs) t x⟩

end Coefficients

section Tracks

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (axes : Dart E → Vec3) (forward : Bool)

omit [Fintype V] in
/-- The physical lower boundary is read on the same left window as the
Hamiltonian, with the original full-dart support unchanged. -/
theorem translatedTrack_left_ball {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    {z : R2} (hz : z.1 ≤ 1/2) : ∀ q ∈ ball z r,
    lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter q.1) =
      movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter (q.1+T)) := by
  intro q hq
  exact lowerTrack_left G edge hRef upper hUpper W axes forward
    (long_neck_left_ball hT hr hz q hq)

omit [Fintype V] in
/-- The second reading uses the opposite original comparison direction. -/
theorem translatedTrack_right_ball {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    {z : R2} (hz : 1/2 ≤ z.1) : ∀ q ∈ ball z r,
    lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter q.1) =
      movingLowerTrack G edge hRef upper hUpper W axes (!forward) (stripParameter (q.1-T)) := by
  intro q hq
  exact lowerTrack_right G edge hRef upper hUpper W axes forward
    (long_neck_right_ball hT hr hz q hq)

end Tracks

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
