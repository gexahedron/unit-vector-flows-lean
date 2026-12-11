module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingClock
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# Literal original tracks for both moving round trips

The compactified lower track follows the paper's two-cutoff clock, starting
at either original graph. Both full endpoints are the same original start
graph. The separated windows are literally the two original comparison
tracks, in the chosen order. Every intermediate slice uses the actual smooth
proper Lagrangian lower embedding. No endpoint, graph or target is reselected.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Floer.V4
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The oriented clock on the full compactified source. The two endpoints
are both the chosen starting graph. Physical round trips use T ≥ 0. -/
def compactClock (forward : Bool) (T : ℝ) (c : ChordInterval) : ℝ :=
  if (c : ℝ) ∈ Ioo (0 : ℝ) 1 then
    if forward then clock T (finiteStripParameter (c : ℝ))
    else 1 - clock T (finiteStripParameter (c : ℝ))
  else if forward then 0 else 1

theorem compactClock_stripParameter (forward : Bool) (T s : ℝ) :
    compactClock forward T (stripParameter s) =
      if forward then clock T s else 1 - clock T s := by
  rw [compactClock, ite_eq_left (stripParameter_val_mem_Ioo s),
    finiteStripParameter_stripParameter]

theorem compactClock_chordStart (forward : Bool) (T : ℝ) :
    compactClock forward T chordStart = if forward then 0 else 1 := by
  have hnot : (chordStart : ℝ) ∉ Ioo (0 : ℝ) 1 := by
    change (0 : ℝ) ∉ Ioo (0 : ℝ) 1
    simp
  rw [compactClock, ite_eq_right hnot]

theorem compactClock_chordFinish (forward : Bool) (T : ℝ) :
    compactClock forward T chordFinish = if forward then 0 else 1 := by
  have hnot : (chordFinish : ℝ) ∉ Ioo (0 : ℝ) 1 := by
    change (1 : ℝ) ∉ Ioo (0 : ℝ) 1
    simp
  rw [compactClock, ite_eq_right hnot]

theorem compactClock_zero (forward : Bool) (c : ChordInterval) :
    compactClock forward 0 c = if forward then 0 else 1 := by
  unfold compactClock
  split_ifs <;> simp [clock_zero]

theorem compactClock_mem_Icc (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : ChordInterval) : compactClock forward T c ∈ Icc (0 : ℝ) 1 := by
  unfold compactClock
  have h := clock_mem_Icc hT (finiteStripParameter (c : ℝ))
  split_ifs
  · exact h
  · constructor <;> linarith [h.1, h.2]
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The left half is exactly the original chosen-direction comparison. -/
theorem compactClock_left (forward : Bool) {T s : ℝ} (hs : s ≤ T) :
    compactClock forward T (stripParameter s) =
      movingBoundaryClock forward (stripParameter (s + T)) := by
  rw [compactClock_stripParameter, clock_left hs, movingBoundaryClock_stripParameter]

/-- The right half is exactly the original opposite-direction comparison. -/
theorem compactClock_right (forward : Bool) {T s : ℝ} (hs : 1 - T ≤ s) :
    compactClock forward T (stripParameter s) =
      movingBoundaryClock (!forward) (stripParameter (s - T)) := by
  rw [compactClock_stripParameter, clock_right hs, movingBoundaryClock_stripParameter]
  cases forward <;> simp

theorem compactClock_middle (forward : Bool) {T s : ℝ}
    (hs : s ∈ Icc (1 - T) T) :
    compactClock forward T (stripParameter s) =
      movingBoundaryClock forward chordFinish := by
  rw [compactClock_stripParameter, clock_middle hs, movingBoundaryClock_chordFinish]
  cases forward <;> norm_num

theorem contDiff_compactClock_stripParameter (forward : Bool) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ compactClock forward q.1 (stripParameter q.2)) := by
  have heq : (fun q : ℝ × ℝ ↦ compactClock forward q.1 (stripParameter q.2)) =
      fun q : ℝ × ℝ ↦ if forward then clock q.1 q.2 else 1 - clock q.1 q.2 :=
    funext fun q ↦ compactClock_stripParameter forward q.1 q.2
  rw [heq]
  cases forward
  · simpa using contDiff_const.sub contDiff_clock
  · simpa using contDiff_clock

section Profiles

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The literal original affine graph interpolation at the round-trip clock. -/
def profile (forward : Bool) (T : ℝ) (c : ChordInterval) : ℝ → ℝ :=
  PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
    (compactClock forward T c)

theorem profile_smooth (forward : Bool) (T : ℝ) (c : ChordInterval) :
    ContDiff ℝ ∞ (profile W forward T c) :=
  contDiff_cylindricalTestProfiles_moving W.C W.H (compactClock forward T c)

theorem profile_jointSmooth (forward : Bool) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
      profile W forward q.1.1 (stripParameter q.1.2) q.2) := by
  have h0 : ContDiff ℝ ∞ W.outgoingProfile :=
    contDiff_cylindricalTestProfile W.H (W.C + 1)
  have h1 : ContDiff ℝ ∞ W.incomingProfile :=
    contDiff_cylindricalTestProfile W.H (-W.C - 2)
  have hc := (contDiff_compactClock_stripParameter forward).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ))
  exact (h0.comp contDiff_snd).add
    (hc.mul ((h1.comp contDiff_snd).sub (h0.comp contDiff_snd)))

theorem profile_bound (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : ChordInterval) (x : ℝ) : |profile W forward T c x| ≤ W.H :=
  cylindricalTestProfiles_moving_bounds W.Hpos.le W.C
    (compactClock_mem_Icc forward hT c) x

theorem profile_horizontal_tails (forward : Bool) (T : ℝ) (c : ChordInterval) :
    (∀ x : ℝ, x ≤ -W.C - 2 → profile W forward T c x = W.H) ∧
    (∀ x : ℝ, W.C + 2 ≤ x → profile W forward T c x = -W.H) := by
  constructor
  · intro x hx
    exact (cylindricalTestProfiles_moving_tails W.Cpos W.H
      (compactClock forward T c)).1 x (by linarith)
  · intro x hx
    exact (cylindricalTestProfiles_moving_tails W.Cpos W.H
      (compactClock forward T c)).2 x (by linarith)

/-- The full ambient graph shear realizes the exact intermediate profile. -/
theorem profile_eq_shear (forward : Bool) (T : ℝ) (c : ChordInterval) (x : ℝ) :
    cylindricalTestComplexShear W.C W.H (compactClock forward T c)
        (cobordismFixedPlanarParam W.outgoingProfile x) =
      cobordismFixedPlanarParam (profile W forward T c) x := rfl

end Profiles

section Lower

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (a : Dart E → Vec3)

local notation "RD" => RemainingDart edge
local notation "Medge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Iedge" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD)

/-- The actual full-product lower boundary label, with the original compact factor. -/
def lowerTrack (forward : Bool) (T : ℝ) (c : ChordInterval) : Set Medge :=
  cobordismFixedBoundaryLower (profile W forward T c)
    (compactSupport edge (originalMovedLower G hRef upper hUpper a))

/-- The original smooth proper Lagrangian embedding of this exact slice. -/
def lowerSlice (forward : Bool) (T : ℝ) (c : ChordInterval) :=
  lowerBrane G φ edge (originalHeightData hRef upper hUpper a (∅, false))
    (profile_smooth W forward T c)

theorem lowerTrack_eq_support (forward : Bool) (T : ℝ) (c : ChordInterval) :
    lowerTrack G edge hRef upper hUpper W a forward T c =
      (lowerSlice G φ edge hRef upper hUpper W a forward T c).support := by
  rw [lowerSlice, lowerBrane_support]
  rfl

theorem lowerSlice_isProperMap (forward : Bool) (T : ℝ) (c : ChordInterval) :
    IsProperMap (lowerSlice G φ edge hRef upper hUpper W a forward T c).embedding :=
  lowerBrane_isProperMap G φ edge _ (profile_smooth W forward T c)

theorem lowerSlice_isLagrangian (forward : Bool) (T : ℝ) (c : ChordInterval) :
    (SmoothTwoForm.IsSymplectic.isNondegenerate
      (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
        (sphereProductForm_isSymplectic RD))).IsLagrangianEmbedding
      (lowerSlice G φ edge hRef upper hUpper W a forward T c).model
      (lowerSlice G φ edge hRef upper hUpper W a forward T c).embedding :=
  lowerBrane_isLagrangian G φ edge _ (profile_smooth W forward T c)

omit [Fintype V] in
theorem lowerTrack_zero (forward : Bool) (c : ChordInterval) :
    lowerTrack G edge hRef upper hUpper W a forward 0 c =
      movingLowerTrack G edge hRef upper hUpper W a forward chordStart := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_zero, movingBoundaryClock_chordStart]

omit [Fintype V] in
theorem lowerTrack_chordStart (forward : Bool) (T : ℝ) :
    lowerTrack G edge hRef upper hUpper W a forward T chordStart =
      movingLowerTrack G edge hRef upper hUpper W a forward chordStart := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_chordStart, movingBoundaryClock_chordStart]

omit [Fintype V] in
theorem lowerTrack_chordFinish (forward : Bool) (T : ℝ) :
    lowerTrack G edge hRef upper hUpper W a forward T chordFinish =
      movingLowerTrack G edge hRef upper hUpper W a forward chordStart := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_chordFinish, movingBoundaryClock_chordStart]

omit [Fintype V] in
theorem lowerTrack_left (forward : Bool) {T s : ℝ} (hs : s ≤ T) :
    lowerTrack G edge hRef upper hUpper W a forward T (stripParameter s) =
      movingLowerTrack G edge hRef upper hUpper W a forward (stripParameter (s + T)) := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_left forward hs]

omit [Fintype V] in
theorem lowerTrack_right (forward : Bool) {T s : ℝ} (hs : 1 - T ≤ s) :
    lowerTrack G edge hRef upper hUpper W a forward T (stripParameter s) =
      movingLowerTrack G edge hRef upper hUpper W a (!forward) (stripParameter (s - T)) := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_right forward hs]

omit [Fintype V] in
theorem lowerTrack_middle (forward : Bool) {T s : ℝ} (hs : s ∈ Icc (1 - T) T) :
    lowerTrack G edge hRef upper hUpper W a forward T (stripParameter s) =
      movingLowerTrack G edge hRef upper hUpper W a forward chordFinish := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_middle forward hs]

end Lower

end JainFirst.Pairwise.NativeRelativeContinuationMoving
