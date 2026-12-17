module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock

/-!
# Continuity of the change of neck on the compactified strip

Work near a fixed real neck, where the clock is constant beyond a common
pair of cuts. This also handles variable maps and both full end paths.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => ChordInterval × ChordInterval

/-- Continuity at the chord faces is uniform in a neighbourhood of
each finite neck, including the identity parameter. -/
theorem continuous_compactClock_joint (forward : Bool) :
    Continuous (fun p : ℝ × ChordInterval ↦ compactClock forward p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨T₀, x⟩
  let R := |T₀| + 2
  obtain ⟨c,hc,h₀,h₁⟩ := exists_continuationBoundedLength_compactification
    (R := R) (by unfold R; positivity)
  have heq (T : ℝ) (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (y : ChordInterval) :
      compactClock forward T (stripParameter (c y)) = compactClock forward T y := by
    have ht {s : ℝ} (hs : s ∈ sourceTails R) :=
      moving_compactClock_local_tails forward T₀ hT hs
    by_cases hmin : (y : ℝ) = 0
    · have h : y = chordStart := Subtype.ext hmin
      rw [h,h₀,ht (Or.inl (show -(R + 1) ≤ -R by linarith)),compactClock_chordStart]
    by_cases hmax : (y : ℝ) = 1
    · have h : y = chordFinish := Subtype.ext hmax
      rw [h,h₁,ht (Or.inr (show R ≤ R + 1 by linarith)),compactClock_chordFinish]
    have hi : (y : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne y.property.1 (Ne.symm hmin),lt_of_le_of_ne y.property.2 hmax⟩
    obtain ⟨s,rfl⟩ : ∃ s, stripParameter s = y :=
      ⟨_,stripParameter_finiteStripParameter y hi⟩
    rw [hc]
    by_cases hl : s ≤ -R
    · rw [ht (Or.inl (continuationBoundedLength_le_left (by unfold R; positivity) hl)),
        ht (Or.inl hl)]
    by_cases hr : R ≤ s
    · rw [ht (Or.inr (le_continuationBoundedLength_right (by unfold R; positivity) hr)),
        ht (Or.inr hr)]
    rw [continuationBoundedLength_eq_of_mem ⟨le_of_not_ge hl,le_of_not_ge hr⟩]
  have h : Continuous (fun p : ℝ × ChordInterval ↦
      compactClock forward p.1 (stripParameter (c p.2))) :=
    (contDiff_compactClock_stripParameter forward).continuous.comp
      (continuous_fst.prodMk (c.continuous.comp continuous_snd))
  apply h.continuousAt.congr
  have hmem : ∀ᶠ p : ℝ × ChordInterval in 𝓝 (T₀,x), p.1 ∈ Ioo (T₀ - 1) (T₀ + 1) :=
    continuousAt_fst.eventually (Ioo_mem_nhds (by dsimp; linarith) (by dsimp; linarith))
  exact hmem.mono fun p hp ↦ heq _ hp _

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- Joint continuity for two varying necks and a varying physical map.
Swapping the first two arguments gives continuity of the inverse. -/
theorem continuous_sectionGaugePhysicalMap_joint :
    Continuous (fun p : (ℝ × ℝ) × C(Square, Target) ↦
      sectionGaugePhysicalMap W forward p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := ((ℝ × ℝ) × C(Square, Target)) × Square
  have hc : Continuous (fun p : X ↦ sectionGaugeClock forward p.1.1.1 p.1.1.2 p.2) :=
    (continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
      (((continuous_compactClock_joint forward).comp
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_snd))).sub
        ((continuous_compactClock_joint forward).comp
          ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_snd))))
  have hu : Continuous (fun p : X ↦ p.1.2 p.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact (contMDiff_planarGaugeMotion W).continuous.comp (hc.prodMk hu)

end JainFirst.Pairwise.NativeRelativeContinuationMoving
