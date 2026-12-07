module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSelected
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Native.StripAnalysis.StripPlateauCompactification
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
import all JainFirst.Pairwise.NativeRelativeContinuationMovingTracks

/-!
# Collars of the actual translated relative comparison family

The datum is precisely translatedData at the two originally supplied selected
comparison members and the same pair of relative parameters. Its lower track
is the original oriented round-trip clock. The construction covers every
nonnegative neck and both starting directions. No central-only family is used.
The fixed reference for the geometric band is the outgoing graph in both cases.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer Floer.V4 GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalSelectedComparison NativeCylindricalReindex
  NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeRelativeContinuationMoving JainFirst.Native.StripAnalysis
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- At each finite nonnegative neck the literal oriented round-trip clock
is continuous on the original compactified source, including both ends. -/
theorem continuous_relativeCompactClock (forward : Bool) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (compactClock forward T) := by
  let f (s : ℝ) := compactClock forward T (stripParameter s)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨c, hc, h₀, h₁⟩ :=
    exists_stripPlateauCompactification f hf.continuous
      (if forward then 0 else 1) (if forward then 0 else 1) (T + 1)
      (fun s hs ↦ by
        dsimp only [f]
        rw [compactClock_stripParameter, clock_negative_tail hT (by linarith)]
        cases forward <;> norm_num)
      (fun s hs ↦ by
        dsimp only [f]
        rw [compactClock_stripParameter, clock_positive_tail hT hs]
        cases forward <;> norm_num)
  have heq : (c : ChordInterval → ℝ) = compactClock forward T := by
    funext q
    by_cases hq₀ : (q : ℝ) = 0
    · have hq : q = chordStart := Subtype.ext hq₀
      rw [hq, h₀, compactClock_chordStart]
    by_cases hq₁ : (q : ℝ) = 1
    · have hq : q = chordFinish := Subtype.ext hq₁
      rw [hq, h₁, compactClock_chordFinish]
    · have hi : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne q.property.1 (Ne.symm hq₀),
          lt_of_le_of_ne q.property.2 hq₁⟩
      exact (congrArg c (stripParameter_finiteStripParameter q hi)).symm.trans
        ((hc _).trans (congrArg (compactClock forward T)
          (stripParameter_finiteStripParameter q hi)))
  rw [← heq]
  exact c.continuous

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {W : NativeCylindricalTestWindow hR} {s : Finset E}
  {axes : Dart E → Vec3}
  {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {forward : Bool}
  {Kfirst : Family G φ edge hRef upper hUpper hR W s axes A forward}
  {Ksecond : Family G φ edge hRef upper hUpper hR W s axes A (!forward)}
  {bfirst bsecond : HilbertParameters} {T : ℝ}
  {c : HilbertParameters × HilbertParameters}
  {input output : HamiltonianChord A
    (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
    (lowerTrack G edge hRef upper hUpper W axes forward T)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- Literal full-product collar of the same actual translated relative strip. -/
def relativeCollar (q : ChordInterval × ℝ) :
    CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere) :=
  collar W.outgoingProfile W.incomingProfile (compactClock forward T)
    (fun d ↦ u.map (d, chordStart)) q

/-- Every finite-neck seam is the complete original lower boundary point. -/
theorem relativeCollar_one (d : ChordInterval) :
    relativeCollar u (d, 1) = u.map (d, chordStart) := by
  apply collar_one W.outgoingProfile W.incomingProfile (compactClock forward T)
    (fun e ↦ u.map (e, chordStart))
    (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) d
  exact u.atLower d

/-- The outer side has the specified fixed outgoing lower support. -/
theorem relativeCollar_zero_mem (d : ChordInterval) :
    relativeCollar u (d, 0) ∈
      cobordismFixedBoundaryLower W.outgoingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
  apply collar_zero_mem W.outgoingProfile W.incomingProfile (compactClock forward T)
    (fun e ↦ u.map (e, chordStart))
    (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) d
  exact u.atLower d

/-- The fixed support is the original genuine Lagrangian lower brane. -/
theorem relativeCollar_zero_mem_branes (d : ChordInterval) :
    relativeCollar u (d, 0) ∈
      (lowerBrane G φ edge (originalHeightData hRef upper hUpper axes (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1))).support := by
  rw [lowerBrane_support]
  exact relativeCollar_zero_mem u d

/-- Every compact coordinate belongs to the identical original strip. -/
theorem relativeCollar_compactFactor (q : ChordInterval × ℝ) :
    ((relativeCollar u q).1.2, (relativeCollar u q).2) =
      ((u.map (q.1, chordStart)).1.2, (u.map (q.1, chordStart)).2) := rfl

theorem relativeCollar_planar_re (q : ChordInterval × ℝ) :
    (relativeCollar u q).1.1.re = (u.map (q.1, chordStart)).1.1.re := rfl

/-- The exact original interpolation label is retained at all band parameters. -/
theorem relativeCollar_mem_lower (d : ChordInterval) (t : ℝ) :
    relativeCollar u (d, t) ∈
      cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
          (t * compactClock forward T d))
        (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
  apply collar_mem_lower
  exact (u.atLower d).2

/-- Explicit physical clock readback for both starting directions. -/
theorem relativeCollar_physical (q : ℝ × ℝ) :
    relativeCollar u (stripParameter q.1, q.2) =
      collar W.outgoingProfile W.incomingProfile
        (fun r ↦ if forward then clock T r else 1 - clock T r)
        (fun r ↦ u.map (stripParameter r, chordStart)) q := by
  simp only [relativeCollar, collar, compactClock_stripParameter]

/-- The negative band endpoint is built from the same complete output path. -/
theorem relativeCollar_chordStart (t : ℝ) :
    relativeCollar u (chordStart, t) =
      ((cobordismFixedPlanarParam
          (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
            (t * (if forward then 0 else 1)))
          (output.val chordStart).1.1.re,
        (output.val chordStart).1.2), (output.val chordStart).2) := by
  simp only [relativeCollar, collar, compactClock_chordStart, u.atOutput]

/-- The positive band endpoint uses the same complete input path. -/
theorem relativeCollar_chordFinish (t : ℝ) :
    relativeCollar u (chordFinish, t) =
      ((cobordismFixedPlanarParam
          (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
            (t * (if forward then 0 else 1)))
          (input.val chordStart).1.1.re,
        (input.val chordStart).1.2), (input.val chordStart).2) := by
  simp only [relativeCollar, collar, compactClock_chordFinish, u.atInput]

/-- Every nonnegative neck has the literal compactified continuous band. -/
theorem continuous_relativeCollar (hT : 0 ≤ T) : Continuous (relativeCollar u) :=
  continuous_collar
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    (continuous_relativeCompactClock forward hT)
    (u.map.continuous.comp (continuous_id.prodMk continuous_const))


/-- The actual translated-family band is the native collar of the same u. -/
theorem relativeCollar_eq_native (q : ChordInterval × ℝ) :
    relativeCollar u q =
      nativeCollar W.outgoingProfile W.incomingProfile
        (compactClock forward T) u q := rfl

/-- Smoothness is established at every physical finite-neck strip point,
without imposing smoothness at the compactified asymptotic ends. -/
theorem contMDiff_relativeCollar :
    ContMDiff 𝓘(ℝ, ℝ × ℝ)
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod
        (sphereProductModel (RemainingDart edge))) ∞
      (fun q : ℝ × ℝ ↦ relativeCollar u (stripParameter q.1, q.2)) := by
  have heq : (fun q : ℝ × ℝ ↦ relativeCollar u (stripParameter q.1, q.2)) =
      physicalCollar W.outgoingProfile W.incomingProfile (compactClock forward T) u := by
    funext q
    exact (physicalCollar_eq_native W.outgoingProfile W.incomingProfile
      (compactClock forward T) u q).symm
  rw [heq]
  exact contMDiff_physicalCollar
    (contDiff_cylindricalTestProfile W.H (W.C + 1))
    (contDiff_cylindricalTestProfile W.H (-W.C - 2))
    ((contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_id)) u


/-- The actual translated relative-family strip has an adjoined continuous
square on the specified fixed lower brane at every nonnegative neck.
The entire original strip and both full end paths are retained literally. -/
theorem exists_relativeCollaredSquare (hT : 0 ≤ T) :
    ∃ v : C(ChordInterval × ChordInterval,
        CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)),
      (∀ d, v (d, chordStart) ∈
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper axes (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support) ∧
      (∀ d, v (d, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ d t, v (d, upperHalf t) = u.map (d, t)) ∧
      (∀ d t, v (d, lowerHalf t) = relativeCollar u (d, (t : ℝ))) ∧
      (∀ t, v (chordStart, upperHalf t) = output.val t) ∧
      (∀ t, v (chordFinish, upperHalf t) = input.val t) := by
  obtain ⟨v, hLower, hUpper, hOriginal, hCollar, hOutput, hInput⟩ :=
    exists_nativeCollaredSquare
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
      (continuous_relativeCompactClock forward hT) u
      (compactSupport edge (originalMovedLower G hRef upper hUpper axes))
      (fun _ ↦ rfl)
  refine ⟨v, ?_, hUpper, hOriginal, hCollar, hOutput, hInput⟩
  intro d
  rw [lowerBrane_support]
  exact hLower d

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
