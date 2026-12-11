module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout

/-!
# Joint continuity of the original compactified relative gauge

The finite smooth clock alone does not establish continuity at the two
compactified ends. A locally common bounded source clock gives a continuous
presentation on the entire compactified interval. Both necks and the whole
physical map may then vary jointly in the original compact-open topology.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open Floer Floer.V4 NativeInterface.V2 NativeCylindricalSelectedComparison
  NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem compactClock_at_boundedLength_local
    (forward : Bool) (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (s : ℝ) :
    compactClock forward T (stripParameter (continuationBoundedLength (|T₀| + 2) s)) =
      compactClock forward T (stripParameter s) := by
  by_cases hleft : s ≤ -(|T₀| + 2)
  · rw [moving_compactClock_local_tails forward T₀ hT
        (Or.inl (continuationBoundedLength_le_left (by positivity) hleft)),
      moving_compactClock_local_tails forward T₀ hT (Or.inl hleft)]
  by_cases hright : |T₀| + 2 ≤ s
  · rw [moving_compactClock_local_tails forward T₀ hT
        (Or.inr (le_continuationBoundedLength_right (by positivity) hright)),
      moving_compactClock_local_tails forward T₀ hT (Or.inr hright)]
  · rw [continuationBoundedLength_eq_of_mem ⟨le_of_not_ge hleft, le_of_not_ge hright⟩]

/-- The original clock is jointly continuous in the finite neck and the
whole compactified longitudinal interval, including both full end faces. -/
theorem continuous_compactClock_joint (forward : Bool) :
    Continuous (fun p : ℝ × ChordInterval ↦ compactClock forward p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  intro q
  obtain ⟨c, hc, h₀, h₁⟩ :=
    exists_continuationBoundedLength_compactification (R := |q.1| + 2) (by positivity)
  let f : ℝ × ChordInterval → ℝ := fun p ↦
    compactClock forward p.1 (stripParameter (c p.2))
  have hf : Continuous f :=
    (contDiff_compactClock_stripParameter forward).continuous.comp
      (continuous_fst.prodMk (c.continuous.comp continuous_snd))
  apply hf.continuousAt.congr_of_eventuallyEq
  have hN : Ioo (q.1 - 1) (q.1 + 1) ∈ 𝓝 q.1 :=
    isOpen_Ioo.mem_nhds (by constructor <;> linarith)
  filter_upwards [(continuous_fst.tendsto q).eventually hN] with p hp
  change compactClock forward p.1 p.2 =
    compactClock forward p.1 (stripParameter (c p.2))
  by_cases hp₀ : (p.2 : ℝ) = 0
  · have hpoint : p.2 = chordStart := Subtype.ext hp₀
    rw [hpoint, h₀, compactClock_chordStart,
      moving_compactClock_local_tails forward q.1 hp (Or.inl (by linarith))]
  by_cases hp₁ : (p.2 : ℝ) = 1
  · have hpoint : p.2 = chordFinish := Subtype.ext hp₁
    rw [hpoint, h₁, compactClock_chordFinish,
      moving_compactClock_local_tails forward q.1 hp (Or.inr (by linarith))]
  · have hi : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne p.2.property.1 (Ne.symm hp₀),
        lt_of_le_of_ne p.2.property.2 hp₁⟩
    have hpoint := stripParameter_finiteStripParameter p.2 hi
    rw [← hpoint, hc]
    exact (compactClock_at_boundedLength_local forward q.1 hp _).symm

/-- Both necks in the literal relative clock vary jointly with every
point of the compactified strip. -/
theorem continuous_sectionGaugeClock_joint (forward : Bool) :
    Continuous (fun p : (ℝ × ℝ) × (ChordInterval × ChordInterval) ↦
      sectionGaugeClock forward p.1.1 p.1.2 p.2) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_snd.snd)).mul
    (((continuous_compactClock_joint forward).comp
      (continuous_fst.snd.prodMk continuous_snd.fst)).sub
      ((continuous_compactClock_joint forward).comp
        (continuous_fst.fst.prodMk continuous_snd.fst)))

variable {D : Type} [Fintype D]
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)

/-- The actual gauge acts jointly continuously on both necks and the
entire compactified physical map in the original compact-open topology. -/
theorem continuous_sectionGaugePhysicalMap_joint :
    Continuous (fun p : (ℝ × ℝ) × C(Square, Target) ↦
      sectionGaugePhysicalMap W forward p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (contMDiff_planarGaugeMotion W).continuous.comp
    (((continuous_sectionGaugeClock_joint forward).comp
      (continuous_fst.fst.prodMk continuous_snd)).prodMk
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))

end JainFirst.Pairwise.NativeRelativeContinuationMoving
