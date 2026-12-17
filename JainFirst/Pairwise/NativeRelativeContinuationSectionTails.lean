module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
import Mathlib.Tactic.Linarith
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Local common tails of the original relative continuation families

The support window is chosen around a fixed finite neck. The same window
works for every relative Hilbert parameter. This is the local tail input
for a completed parameter section; no uniform finite support window over
all necks is claimed.

The actual moving boundary clock and graph profile have the same local
tail constancy. This does not identify a fixed-map Hamiltonian variation
with the derivative of a moving-boundary chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Analysis
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

/-- A symmetric physical source tail; the same set is used for both ends. -/
def sourceTails (R : ℝ) : Set ℝ := Iic (-R) ∪ Ici R

/-- A neighborhood of one finite neck admits one common finite tail radius. -/
theorem abs_neck_add_one_le {T₀ T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) :
    |T| + 1 ≤ |T₀| + 2 := by
  have h : |T| ≤ |T₀| + 1 := abs_le.mpr
    ⟨by linarith [neg_abs_le T₀, hT.1], by linarith [le_abs_self T₀, hT.2]⟩
  linarith

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The autonomous datum agrees with its original strip on any source set. -/
theorem autonomous_exact (A : StripData form) (U : Set ℝ) :
    (ContinuationData.ofStripData A).ExactOnStripData A U :=
  ⟨fun _ _ _ _ ↦ rfl, fun s _ t x ↦ JainFirst.Pairwise.NativeRelativeContinuation.ofStripData_structure A (s,t) x⟩

/-- Exact native coefficients give equality of the literal residual for
every candidate map, with no equation or regularity assumption on it. -/
theorem residual_eq_of_exact {D D' : ContinuationData form}
    {A : StripData form} {U : Set ℝ}
    (hD : D.ExactOnStripData A U) (hD' : D'.ExactOnStripData A U)
    (u : C(ChordInterval × ChordInterval, M)) (z : R2) (hz : z.1 ∈ U) :
    continuationNativeResidual D u z = continuationNativeResidual D' u z := by
  rcases z with ⟨s,t⟩
  have hH : (fun x ↦ D.hamiltonian ((s,t),x)) =
      (fun x ↦ D'.hamiltonian ((s,t),x)) :=
    funext fun x ↦ (hD.hamiltonian s hz t x).trans
      (hD'.hamiltonian s hz t x).symm
  have hJ := (hD.complexStructure s hz t (stripMap u (s,t))).trans
    (hD'.complexStructure s hz t (stripMap u (s,t))).symm
  unfold continuationNativeResidual continuationTimeDerivative
  rw [hJ, hH]

end General

section Compact

variable {E : Type} [Fintype E]
  {A B : StripData (sphereProductForm (Dart E))}
  (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br : Λ)

/-- The smooth extension across the finite identity face is literally
autonomous at every nonpositive neck, for every relative parameter. -/
theorem compact_identity_of_nonpos {T : ℝ} (hT : T ≤ 0) (c : Λ) :
    selectedCompactRelativeData Qf Qr bf br T c = ContinuationData.ofStripData A := by
  rw [selectedCompactRelativeData, relativeData_eq_base_of_nonpos _ _ hT]
  exact compactRoundTrip_identity A (Qf.family.data bf) (Qr.family.data br) hT

/-- A common exact tail on every bounded-above neck range, retaining the
literal selected compact data and the entire relative parameter space. -/
theorem compact_exact_common_tails {R T : ℝ} (hTR : T + 1 ≤ R)
    (c : Λ) :
    (selectedCompactRelativeData Qf Qr bf br T c).ExactOnStripData A (sourceTails R) := by
  by_cases hT : T ≤ 0
  · rw [compact_identity_of_nonpos Qf Qr bf br hT c]
    exact autonomous_exact A _
  obtain ⟨hn,hp⟩ := selectedCompactRelativeData_ends Qf Qr bf br c (le_of_not_ge hT)
  constructor
  · intro s hs t x
    rcases hs with hs | hs
    · exact hn.hamiltonian s (show s ∈ Iic (-T) by
        change s ≤ -R at hs
        change s ≤ -T
        linarith) t x
    · exact hp.hamiltonian s (show s ∈ Ici (T+1) by
        change R ≤ s at hs
        change T+1 ≤ s
        linarith) t x
  · intro s hs t x
    rcases hs with hs | hs
    · exact hn.complexStructure s (show s ∈ Iic (-T) by
        change s ≤ -R at hs
        change s ≤ -T
        linarith) t x
    · exact hp.complexStructure s (show s ∈ Ici (T+1) by
        change R ≤ s at hs
        change T+1 ≤ s
        linarith) t x

/-- The window radius depends on the fixed center neck and is independent
of both the nearby neck and the full relative Hilbert parameter. -/
theorem compact_exact_local_tails (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (c : Λ) :
    (selectedCompactRelativeData Qf Qr bf br T c).ExactOnStripData A
      (sourceTails (|T₀| + 2)) := by
  apply compact_exact_common_tails Qf Qr bf br
  linarith [abs_neck_add_one_le hT, le_abs_self T]

/-- Every candidate map has the same native residual on the local common
tails, simultaneously for nearby geometric neck and arbitrary relative
Hamiltonian parameters. -/
theorem compact_residual_local_tails (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (c : Λ)
    (u : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
    (z : R2) (hz : z.1 ∈ sourceTails (|T₀| + 2)) :
    continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br T c) u z =
      continuationNativeResidual (ContinuationData.ofStripData A) u z :=
  residual_eq_of_exact (compact_exact_local_tails Qf Qr bf br T₀ hT c)
    (autonomous_exact A _) u z hz

end Compact

section Moving

open JainFirst.Pairwise.NativeRelativeContinuationMoving

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The same original translated Hamiltonians have exact common tails
whenever the absolute neck is bounded; negative necks are included. -/
theorem moving_exact_common_tails {R T : ℝ} (hTR : |T| + 1 ≤ R)
    (c : Λ × Λ) :
    (translatedData Kplus Kminus bplus bminus T c).ExactOnStripData A
      (sourceTails R) := by
  constructor
  · intro s hs t x
    change (data Kplus Kminus (shiftedParameter bplus T c.1)
      (shiftedParameter bminus T c.2) T).hamiltonian ((s,t),x) = _
    rw [data_hamiltonian]
    rcases hs with hs | hs
    · change s ≤ -R at hs
      rw [perturbation_zero_negative Kplus _ (show s+T ≤ 0 by
          linarith [le_abs_self T]),
        perturbation_zero_negative Kminus _ (show s-T ≤ 0 by
          linarith [neg_abs_le T]),
        add_zero, mul_zero, sub_zero]
    · change R ≤ s at hs
      rw [perturbation_zero_positive Kplus _ (show 1 ≤ s+T by
          linarith [neg_abs_le T]),
        perturbation_zero_positive Kminus _ (show 1 ≤ s-T by
          linarith [le_abs_self T]),
        add_zero, mul_zero, sub_zero]
  · intro s _ t x
    exact data_structure Kplus Kminus _ _ T s t x

theorem moving_exact_local_tails (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (c : Λ × Λ) :
    (translatedData Kplus Kminus bplus bminus T c).ExactOnStripData A
      (sourceTails (|T₀| + 2)) :=
  moving_exact_common_tails Kplus Kminus bplus bminus (abs_neck_add_one_le hT) c

theorem moving_residual_local_tails (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (c : Λ × Λ)
    (u : C(ChordInterval × ChordInterval, M))
    (z : R2) (hz : z.1 ∈ sourceTails (|T₀| + 2)) :
    continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) u z =
      continuationNativeResidual (ContinuationData.ofStripData A) u z :=
  residual_eq_of_exact (moving_exact_local_tails Kplus Kminus bplus bminus T₀ hT c)
    (autonomous_exact A _) u z hz

end Moving

section MovingTracks

open JainFirst.Pairwise.NativeRelativeContinuationMoving

/-- The actual two-cutoff clock is zero on both common tails, for all real
neck parameters satisfying the same bound as the Hamiltonian family. -/
theorem moving_clock_common_tails {R T s : ℝ} (hTR : |T| + 1 ≤ R)
    (hs : s ∈ sourceTails R) : clock T s = 0 := by
  rw [clock_apply]
  rcases hs with hs | hs
  · change s ≤ -R at hs
    rw [Real.smoothTransition.zero_of_nonpos (show s+T ≤ 0 by
        linarith [le_abs_self T]),
      Real.smoothTransition.zero_of_nonpos (show s-T ≤ 0 by
        linarith [neg_abs_le T]), sub_self]
  · change R ≤ s at hs
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ s+T by
        linarith [neg_abs_le T]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ s-T by
        linarith [le_abs_self T]), sub_self]

theorem moving_compactClock_local_tails (forward : Bool) (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2)) :
    compactClock forward T (stripParameter s) = if forward then 0 else 1 := by
  rw [compactClock_stripParameter,
    moving_clock_common_tails (abs_neck_add_one_le hT) hs]
  cases forward <;> simp

/-- The literal original graph height, including the boundary movement,
is fixed on the same local common tails. -/
theorem moving_profile_local_tails {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (forward : Bool) (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2)) :
    profile W forward T (stripParameter s) =
      profile W forward 0 (stripParameter s) := by
  unfold profile
  rw [moving_compactClock_local_tails forward T₀ hT hs, compactClock_zero]

end MovingTracks

end JainFirst.Pairwise.NativeRelativeContinuationSection
