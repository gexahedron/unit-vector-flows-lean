module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSourceReading
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedTracks

/-!
# Four compact families cover every original homotopy window

The two affine one-way families cover long necks. The short-neck family
uses the two fixed source patches 0 and 1. Homogeneous collars are recentered
by exact coefficient and boundary-label identities, so these four families
cover all source centres, including arbitrarily far ends and long middles.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeCylindricalSelectedComparison Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type}

local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)

variable (P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere)))
  (forward : Bool)

def affineLowerLabel (s : ℝ) : Set M :=
  cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) P

def roundTripLowerLabel (T s : ℝ) : Set M :=
  cobordismFixedBoundaryLower (profile W forward T (stripParameter s)) P

theorem affineLowerLabel_negative {s : ℝ} (hs : s ≤ 0) :
    affineLowerLabel W P forward s =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) P := by
  unfold affineLowerLabel movingProfile
  rw [movingBoundaryClock_nonpos forward hs,movingBoundaryClock_chordStart]

theorem affineLowerLabel_positive {s : ℝ} (hs : 1 ≤ s) :
    affineLowerLabel W P forward s =
      cobordismFixedBoundaryLower (movingProfile W forward chordFinish) P := by
  unfold affineLowerLabel movingProfile
  rw [movingBoundaryClock_one_le forward hs,movingBoundaryClock_chordFinish]

theorem roundTripLowerLabel_negative {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ -T) :
    roundTripLowerLabel W P forward T s =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) P := by
  unfold roundTripLowerLabel profile movingProfile
  rw [compactClock_stripParameter,clock_negative_tail hT hs,movingBoundaryClock_chordStart]
  cases forward <;> simp

theorem roundTripLowerLabel_positive {T s : ℝ} (hT : 0 ≤ T) (hs : T+1 ≤ s) :
    roundTripLowerLabel W P forward T s =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) P := by
  unfold roundTripLowerLabel profile movingProfile
  rw [compactClock_stripParameter,clock_positive_tail hT hs,movingBoundaryClock_chordStart]
  cases forward <;> simp

variable [Fintype F]

variable {Dbase : Floer.StripData (nativeLiftedCollarForm.prod (sphereProductForm F))}
variable {O K : Set (CobordismFixedBoundaryAmbient (F → UnitSphere))}
variable (Kfirst Ksecond : AdmissibleContinuationFamily
  (ContinuationData.ofStripData Dbase) Dbase Dbase O K)
variable (bfirst bsecond : Λ) (c : Λ × Λ)

/-- The left one-way window is an exact reading of the original round trip. -/
theorem original_left_source_reading {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    (z : R2) (hz : z.1 ≤ 1/2) :
    SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
      (affineMember Kfirst bfirst c.1 (relativeScale T))
      (roundTripLowerLabel W P forward T) (affineLowerLabel W P forward)
      z (z+(T,0)) (-T) r := by
  have hc : (z+(T,0))+(-T,0) = z := by ext <;> simp [add_assoc]
  have hqT (q : R2) (hq : q ∈ ball (z+(T,0)) r) : q.1-T ≤ T := by
    have h := long_neck_left_ball hT hr hz _ (sourceShift_mem_ball hc hq)
    simpa only [Prod.fst_add,sub_eq_add_neg] using h
  refine ⟨hc,?_,?_⟩
  · intro q hq
    exact translatedData_left_source_reading Kfirst Ksecond bfirst bsecond c hT q
      (by have h := hqT q hq; linarith)
  · intro q hq
    have hs : q.1+(-T) ≤ T := by simpa only [sub_eq_add_neg] using hqT q hq
    change cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
          (compactClock forward T (stripParameter (q.1+(-T))))) P =
      cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
          (movingBoundaryClock forward (stripParameter q.1))) P
    rw [compactClock_left forward hs]
    simp only [add_assoc,neg_add_cancel,add_zero]

/-- The opposite one-way window retains the original second parameter. -/
theorem original_right_source_reading {T r : ℝ} (hT : 1 ≤ T) (hr : r ≤ 1/4)
    (z : R2) (hz : 1/2 ≤ z.1) :
    SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
      (affineMember Ksecond bsecond c.2 (relativeScale T))
      (roundTripLowerLabel W P forward T) (affineLowerLabel W P (!forward))
      z (z-(T,0)) T r := by
  have hc : (z-(T,0))+(T,0) = z := sub_add_cancel _ _
  have hqT (q : R2) (hq : q ∈ ball (z-(T,0)) r) : 1-T ≤ q.1+T := by
    have h := long_neck_right_ball hT hr hz _ (sourceShift_mem_ball hc hq)
    simpa only [Prod.fst_add] using h
  refine ⟨hc,?_,?_⟩
  · intro q hq
    exact translatedData_right_source_reading Kfirst Ksecond bfirst bsecond c hT q
      (by have h := hqT q hq; linarith)
  · intro q hq
    change cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
          (compactClock forward T (stripParameter (q.1+T)))) P =
      cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
          (movingBoundaryClock (!forward) (stripParameter q.1))) P
    rw [compactClock_right forward (hqT q hq),add_sub_cancel_right]

/-- Every affine one-way source window has a central representative in
the same member, with its exact original lower label. -/
theorem affine_member_central_reading
    (Kmember : AdmissibleContinuationFamily (ContinuationData.ofStripData Dbase) Dbase Dbase O K)
    (b d : Λ) (a : ℝ) (z : R2) {r : ℝ} (hr : r ≤ 1/4) :
    ∃ (z' : R2) (shift : ℝ), |z'.1| ≤ 5/4 ∧
      SourceReading (affineMember Kmember b d a) (affineMember Kmember b d a)
        (affineLowerLabel W P forward) (affineLowerLabel W P forward) z z' shift r := by
  obtain ⟨z',shift,hz',hread⟩ := exists_collar_source_reading
    (affineMember Kmember b d a) (affineLowerLabel W P forward) Dbase Dbase
    (cobordismFixedBoundaryLower (movingProfile W forward chordStart) P)
    (cobordismFixedBoundaryLower (movingProfile W forward chordFinish) P)
    0 1 (by norm_num) (Kmember.exact_negative _) (Kmember.exact_positive _)
    (fun s hs ↦ affineLowerLabel_negative W P forward hs)
    (fun s hs ↦ affineLowerLabel_positive W P forward hs) z hr
  refine ⟨z',shift,abs_le.2 ⟨?_,?_⟩,hread⟩ <;> linarith [hz'.1,hz'.2]

/-- The two compact affine families cover every long-neck local window,
including far collars and the arbitrarily long homogeneous middle. -/
theorem original_long_neck_central_reading {T r : ℝ} (hT : 1 ≤ T)
    (hr : r ≤ 1/4) (z : R2) :
    (∃ (z' : R2) (shift : ℝ), |z'.1| ≤ 5/4 ∧
      SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
        ((affineSmoothFamily Kfirst bfirst c.1).data (relativeScale T))
        (roundTripLowerLabel W P forward T) (affineLowerLabel W P forward) z z' shift r) ∨
    (∃ (z' : R2) (shift : ℝ), |z'.1| ≤ 5/4 ∧
      SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
        ((affineSmoothFamily Ksecond bsecond c.2).data (relativeScale T))
        (roundTripLowerLabel W P forward T) (affineLowerLabel W P (!forward)) z z' shift r) := by
  rcases le_total z.1 (1/2) with hz | hz
  · have hleft := original_left_source_reading W P forward Kfirst Ksecond bfirst bsecond c hT hr z hz
    obtain ⟨z',shift,hs,hread⟩ := affine_member_central_reading W P forward
      Kfirst bfirst c.1 (relativeScale T) (z+(T,0)) hr
    left
    refine ⟨z',shift+(-T),hs,?_⟩
    rw [affineSmoothFamily_data]
    exact hleft.trans hread
  · have hright := original_right_source_reading W P forward Kfirst Ksecond bfirst bsecond c hT hr z hz
    obtain ⟨z',shift,hs,hread⟩ := affine_member_central_reading W P (!forward)
      Ksecond bsecond c.2 (relativeScale T) (z-(T,0)) hr
    right
    refine ⟨z',shift+T,hs,?_⟩
    rw [affineSmoothFamily_data]
    exact hright.trans hread

/-- The original short-neck datum is first recentered within its common
autonomous collars, with its true round-trip label retained. -/
theorem original_short_neck_collar_reading {T r : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    (hr : r ≤ 1/4) (z : R2) :
    ∃ (z' : R2) (shift : ℝ), z'.1 ∈ Icc (-(5/4) : ℝ) (9/4) ∧
      SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
        (translatedData Kfirst Ksecond bfirst bsecond T c)
        (roundTripLowerLabel W P forward T) (roundTripLowerLabel W P forward T)
        z z' shift r := by
  have htail := translatedData_short_neck_tails Kfirst Ksecond bfirst bsecond c hT
  have hn : (translatedData Kfirst Ksecond bfirst bsecond T c).ExactOnStripData Dbase (Iic (-1)) :=
    ⟨fun s hs t x ↦ htail.hamiltonian s (Or.inl hs) t x,
      fun s hs t x ↦ htail.complexStructure s (Or.inl hs) t x⟩
  have hp : (translatedData Kfirst Ksecond bfirst bsecond T c).ExactOnStripData Dbase (Ici 2) :=
    ⟨fun s hs t x ↦ htail.hamiltonian s (Or.inr hs) t x,
      fun s hs t x ↦ htail.complexStructure s (Or.inr hs) t x⟩
  have hln (s : ℝ) (hs : s ≤ -1) := roundTripLowerLabel_negative W P forward hT.1
    (show s ≤ -T by linarith [hT.2])
  have hlp (s : ℝ) (hs : 2 ≤ s) := roundTripLowerLabel_positive W P forward hT.1
    (show T+1 ≤ s by linarith [hT.2])
  obtain ⟨z',shift,hz',hread⟩ := exists_collar_source_reading
    (translatedData Kfirst Ksecond bfirst bsecond T c) (roundTripLowerLabel W P forward T) Dbase Dbase
    (cobordismFixedBoundaryLower (movingProfile W forward chordStart) P)
    (cobordismFixedBoundaryLower (movingProfile W forward chordStart) P)
    (-1) 2 (by norm_num) hn hp hln hlp z hr
  exact ⟨z',shift,⟨by linarith [hz'.1],by linarith [hz'.2]⟩,hread⟩

/-- The two fixed source patches cover the whole short-neck family,
including all source centres outside the common transition interval. -/
theorem original_short_neck_central_reading {T r : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    (hr : r ≤ 1/4) (z : R2) :
    (∃ (z' : R2) (shift : ℝ), |z'.1| ≤ 5/4 ∧
      SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
        ((sourceShiftSmoothFamily (translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c) 0).data T)
        (roundTripLowerLabel W P forward T) (fun s ↦ roundTripLowerLabel W P forward T (s+0))
        z z' shift r) ∨
    (∃ (z' : R2) (shift : ℝ), |z'.1| ≤ 5/4 ∧
      SourceReading (translatedData Kfirst Ksecond bfirst bsecond T c)
        ((sourceShiftSmoothFamily (translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c) 1).data T)
        (roundTripLowerLabel W P forward T) (fun s ↦ roundTripLowerLabel W P forward T (s+1))
        z z' shift r) := by
  obtain ⟨zc,shift,hzc,hread⟩ := original_short_neck_collar_reading
    W P forward Kfirst Ksecond bfirst bsecond c hT hr z
  rcases short_neck_two_patch_cover hzc with hzero | hone
  · have hp := sourceShiftSmoothFamily_reading
      (translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c)
      (roundTripLowerLabel W P forward T) T 0 zc r
    rw [translatedMovingSmoothFamily_data] at hp
    exact Or.inl ⟨zc-(0,0),0+shift,by simpa using hzero,hread.trans hp⟩
  · have hp := sourceShiftSmoothFamily_reading
      (translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c)
      (roundTripLowerLabel W P forward T) T 1 zc r
    rw [translatedMovingSmoothFamily_data] at hp
    exact Or.inr ⟨zc-(1,0),1+shift,by simpa using hone,hread.trans hp⟩

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
