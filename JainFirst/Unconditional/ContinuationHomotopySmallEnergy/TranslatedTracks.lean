module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedWindows
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-!
# Original boundary labels and source readings at the homogeneous collars

The two ends of the relative round trip return to the same original starting
brane.  The affine one-way readings retain their exact finite-neck parameter
and their explicit longitudinal shift. These statements concern the actual
full-dart boundary support and the originally supplied continuation data.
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
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

section Clocks

/-- The literal round-trip clock with a fixed source-patch offset, tapered
only in the transverse coordinate so the original upper trace is fixed. -/
def translatedClockExtended (forward : Bool) (k : ℝ) (p : ℝ × R2) : ℝ :=
  (1-p.2.2) * compactClock forward p.1 (stripParameter (p.2.1+k))

theorem translatedClockExtended_smooth (forward : Bool) (k : ℝ) :
    ContDiff ℝ ∞ (translatedClockExtended forward k) := by
  exact (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).mul
    ((contDiff_compactClock_stripParameter forward).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).add contDiff_const)))

theorem translatedClockExtended_lower (forward : Bool) (k T : ℝ)
    {z : R2} (hz : z.2 = 0) :
    translatedClockExtended forward k (T,z) =
      compactClock forward T (stripParameter (z.1+k)) := by
  simp [translatedClockExtended,hz]

theorem translatedClockExtended_upper (forward : Bool) (k T : ℝ)
    {z : R2} (hz : z.2 = 1) : translatedClockExtended forward k (T,z) = 0 := by
  simp [translatedClockExtended,hz]

/-- The original one-way clock, independent of the affine perturbation
parameter. That parameter changes the Hamiltonian, not the physical brane. -/
def affineClockExtended (forward : Bool) (p : ℝ × R2) : ℝ :=
  (1-p.2.2) * movingBoundaryClock forward (stripParameter p.2.1)

theorem affineClockExtended_smooth (forward : Bool) :
    ContDiff ℝ ∞ (affineClockExtended forward) := by
  exact (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).mul
    ((contDiff_movingBoundaryClock_stripParameter forward).comp
      (contDiff_fst.comp contDiff_snd))

theorem affineClockExtended_lower (forward : Bool) (a : ℝ)
    {z : R2} (hz : z.2 = 0) :
    affineClockExtended forward (a,z) = movingBoundaryClock forward (stripParameter z.1) := by
  simp [affineClockExtended,hz]

theorem affineClockExtended_upper (forward : Bool) (a : ℝ)
    {z : R2} (hz : z.2 = 1) : affineClockExtended forward (a,z) = 0 := by
  simp [affineClockExtended,hz]

end Clocks

section GenericSupport

variable {F : Type} {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

/-- The actual full-product lower support is the image of the original
outgoing support under the literal paper shear, for every real clock value.
The compact factor P is unchanged. -/
theorem planarGaugeMotion_lower_image (r : ℝ)
    (P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))) :
    cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) P =
      planarGaugeMotion W r '' cobordismFixedBoundaryLower W.outgoingProfile P := by
  ext x
  constructor
  · intro hx
    change (x.1.1 ∈ range (cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r)) ∧
      (x.1.2,x.2) ∈ P) at hx
    obtain ⟨⟨a,ha⟩,hp⟩ := hx
    refine ⟨((cobordismFixedPlanarParam W.outgoingProfile a,x.1.2),x.2),
      ⟨⟨a,rfl⟩,hp⟩,?_⟩
    change ((cylindricalTestComplexShear W.C W.H r
      (cobordismFixedPlanarParam W.outgoingProfile a),x.1.2),x.2) = x
    apply Prod.ext
    · apply Prod.ext
      · exact (cylindricalTestComplexShear_graph W.C W.H r a).trans ha
      · rfl
    · rfl
  · rintro ⟨x,hx,rfl⟩
    change (x.1.1 ∈ range (cobordismFixedPlanarParam W.outgoingProfile) ∧
      (x.1.2,x.2) ∈ P) at hx
    obtain ⟨⟨a,ha⟩,hp⟩ := hx
    change (cylindricalTestComplexShear W.C W.H r x.1.1 ∈
      range (cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r)) ∧
      (x.1.2,x.2) ∈ P)
    exact ⟨⟨a,(cylindricalTestComplexShear_graph W.C W.H r a).symm.trans
      (congrArg (cylindricalTestComplexShear W.C W.H r) ha)⟩,hp⟩

end GenericSupport

section Coefficients

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

/-- In the translated left source coordinate the original map is shifted
by -T. The retained affine coefficient is relativeScale T, not its limit. -/
theorem translatedData_left_source_reading {T : ℝ} (hT : 1 ≤ T)
    (z : R2) (hz : z.1 ≤ 2*T) :
    AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
      (affineMember Kfirst bfirst c.1 (relativeScale T)) (z+(-T,0)) z := by
  have hs : z.1-T ≤ T := by linarith
  have h := translatedData_left_affineMember Kfirst Ksecond bfirst bsecond c hT hs z.2
  have hp : (z.1-T,z.2) = z+(-T,0) := by ext <;> simp [sub_eq_add_neg]
  have hz' : (z.1-T+T,z.2) = z := by ext <;> simp
  rw [hp,hz'] at h
  exact h

/-- In the right source coordinate the identical original map is shifted
by T and uses the original opposite-direction one-way coefficient. -/
theorem translatedData_right_source_reading {T : ℝ} (hT : 1 ≤ T)
    (z : R2) (hz : 1-2*T ≤ z.1) :
    AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
      (affineMember Ksecond bsecond c.2 (relativeScale T)) (z+(T,0)) z := by
  have hs : 1-T ≤ z.1+T := by linarith
  have h := translatedData_right_affineMember Kfirst Ksecond bfirst bsecond c hT hs z.2
  have hp : (z.1+T,z.2) = z+(T,0) := by ext <;> simp
  have hz' : (z.1+T-T,z.2) = z := by ext <;> simp
  rw [hp,hz'] at h
  exact h

end Coefficients

section Tracks

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (axes : Dart E → Vec3) (forward : Bool)

/-- The true short-neck lower trace is the image of one fixed outgoing
support under the actual jointly smooth clock, including either source patch. -/
theorem translatedTrack_gauge_image (T k : ℝ) {z : R2} (hz : z.2 = 0) :
    lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter (z.1+k)) =
      planarGaugeMotion W (translatedClockExtended forward k (T,z)) ''
        cobordismFixedBoundaryLower W.outgoingProfile
          (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
  rw [translatedClockExtended_lower forward k T hz]
  exact planarGaugeMotion_lower_image W _ _

/-- The same outgoing support straightens every affine member; the moving
track has no dependence on that member's perturbation parameter. -/
theorem affineTrack_gauge_image (a : ℝ) {z : R2} (hz : z.2 = 0) :
    movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter z.1) =
      planarGaugeMotion W (affineClockExtended forward (a,z)) ''
        cobordismFixedBoundaryLower W.outgoingProfile
          (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
  rw [affineClockExtended_lower forward a hz]
  exact planarGaugeMotion_lower_image W _ _

/-- The negative collar has exactly the original starting lower brane. -/
theorem translatedTrack_negative_tail {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ -T) :
    lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter s) =
      movingLowerTrack G edge hRef upper hUpper W axes forward chordStart := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_stripParameter,clock_negative_tail hT hs,
    movingBoundaryClock_chordStart]
  cases forward <;> simp

/-- The positive collar returns to that same brane; the opposite one-way
orientation does not change the final round-trip boundary label. -/
theorem translatedTrack_positive_tail {T s : ℝ} (hT : 0 ≤ T) (hs : T+1 ≤ s) :
    lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter s) =
      movingLowerTrack G edge hRef upper hUpper W axes forward chordStart := by
  unfold lowerTrack movingLowerTrack profile movingProfile
  rw [compactClock_stripParameter,clock_positive_tail hT hs,
    movingBoundaryClock_chordStart]
  cases forward <;> simp

/-- One unchanged original label covers both common short-neck collars. -/
theorem translatedTrack_short_neck_tails {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Iic (-1 : ℝ) ∪ Ici 2) :
    lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter s) =
      movingLowerTrack G edge hRef upper hUpper W axes forward chordStart := by
  rcases hs with hs | hs
  · apply translatedTrack_negative_tail G edge hRef upper hUpper W axes forward hT.1
    change s ≤ -1 at hs
    linarith [hT.2]
  · apply translatedTrack_positive_tail G edge hRef upper hUpper W axes forward hT.1
    change 2 ≤ s at hs
    linarith [hT.2]

end Tracks

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
