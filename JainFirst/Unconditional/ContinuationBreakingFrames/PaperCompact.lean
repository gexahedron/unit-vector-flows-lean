module

public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
public import JainFirst.Unconditional.ContinuationBreakingFrames.Admissible

/-!
# The retained frames for the eight compact required continuation problems (roadmap R4c)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`,
agent `cbf-c`).

For each of the eight compact constructors of `NativeSelectedContinuationRegularity.PaperContinuation`
(`ordinary`, `compactPhysical`, `compactFinal`, `ordinaryToIncoming`, `incomingToOrdinary`,
`selectedCompact`, `ordinaryToSelectedIncoming`, `selectedIncomingToOrdinary`), every member `b`,
both sides and every matched pair `(w, u)`, the corresponding branch of the strengthened statement
`PaperAdmissibleFrames` (Admissible.lean: the admissible families `NegativeCompactFrames` /
`PositiveCompactFrames`, hence the recorded `PaperBreakingFrames`) holds at every weight `δ ≥ 0`.
The only hypotheses are the parameters of `PaperContinuation` (`hQ`, `W`, the problem) and `0 ≤ δ`;
everything else is published:

* the coordinates are literally those of `PaperBreakingPreglue` (the statement fixes them);
* the brane pairs, supports and Lagrangian facts, and the end nondegeneracy, are the
  `NondegenerateEnd`s of ClassEnds.lean (`OrderedLevels.stageNondegenerate`, the retained
  cylindrical certificate `paperEnd hQ i` / `(hQ p i).2.2.2.2.2.1` through
  `cylEnd_nondegeneratePair`, `nondegeneratePair_chordFinalFrame`);
* the ends of every `K`-strip are chords by the published `paperLimitLevelsComplete` per constructor
  (`ordinary_levels`, `cylCompact_levels`, `compactFinal_levels`, `ordinaryToCyl_levels`,
  `cylToOrdinary_levels`);
* the rotation flows of the coordinates: `nonempty_stageRotationFlow` (every stage),
  `nonempty_heightRotationFlow` (round height `a`: physical ends literally, selected members by the
  `EndMembers` field `(hQ p i).1`), `nonempty_finalRotationFlow` (final frames);
* the collars `exact_negative` / `exact_positive` of the stored family.

`paperAdmissibleFrames_compact` covers the eight compact branches (`PaperContinuationCompact`);
`paperAdmissibleFrames_of_moving` reduces the full statement for every problem to the ninth
(`selectedMoving`) branch, which is NOT proved here.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}

/-! ## One theorem per compact constructor -/

/-- **Constructor `ordinary`.** Both ends ordinary-stage members at the same stage `s` (base stage
included): every member, both sides, every matched pair, at every weight `δ ≥ 0`. -/
theorem paperAdmissibleFrames_ordinary (Pm Pp : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Pm.data s) (Pp.data s)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.ordinary Pm Pp s Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b (stageNondegenerateEnd G φ Pm s rfl)
    (stageNondegenerateEnd G φ Pm s rfl) (stageNondegenerateEnd G φ Pp s rfl)
    (ContinuationChordEnds.ordinary_levels Pm Pp s Kf b)
    (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)
    (fun _ ↦ nonempty_stageRotationFlow G φ Pm s _) (fun _ ↦ nonempty_stageRotationFlow G φ Pp s _)
    hδ

/-- **Constructor `compactPhysical`.** Both ends the physical cylindrical end `Physical i`. -/
theorem paperAdmissibleFrames_compactPhysical (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Physical i) (Physical i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.compactPhysical i Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (ContinuationChordEnds.cylCompact_levels i (paperEnd hQ i) (paperEnd hQ i) Kf b)
    (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
    (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
    (fun _ ↦ nonempty_heightRotationFlow (A := Physical i) a rfl _)
    (fun _ ↦ nonempty_heightRotationFlow (A := Physical i) a rfl _) hδ

/-- **Constructor `compactFinal`.** Both ends the final-time frame `Final i` of the physical end. -/
theorem paperAdmissibleFrames_compactFinal (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Final i) (Final i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.compactFinal i Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (ContinuationChordEnds.compactFinal_levels hQ i Kf b)
    (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
    (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
    (fun _ ↦ nonempty_finalRotationFlow (Physical i) _)
    (fun _ ↦ nonempty_finalRotationFlow (Physical i) _) hδ

/-- **Constructor `ordinaryToIncoming`.** Ordinary member at stage `s` to the physical incoming end
`Physical (s, false)`. -/
theorem paperAdmissibleFrames_ordinaryToIncoming (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Pord.data s) (Physical (s, false))) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.ordinaryToIncoming Pord s Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b
    (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false)))
    (stageNondegenerateEnd G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false)))
    (ContinuationChordEnds.ordinaryToCyl_levels Pord s (paperEnd hQ (s, false)) Kf b)
    (stageCoordinatesOn G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
    (fun _ ↦ nonempty_stageRotationFlow G φ Pord s _)
    (fun _ ↦ nonempty_heightRotationFlow (A := Physical (s, false)) a rfl _) hδ

/-- **Constructor `incomingToOrdinary`.** The physical incoming end `Physical (s, false)` to the
ordinary member at stage `s`. -/
theorem paperAdmissibleFrames_incomingToOrdinary (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Physical (s, false)) (Pord.data s)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.incomingToOrdinary Pord s Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b
    (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false)))
    (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false)))
    (stageNondegenerateEnd G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (ContinuationChordEnds.cylToOrdinary_levels Pord s (paperEnd hQ (s, false)) Kf b)
    (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
    (stageCoordinatesOn G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (fun _ ↦ nonempty_heightRotationFlow (A := Physical (s, false)) a rfl _)
    (fun _ ↦ nonempty_stageRotationFlow G φ Pord s _) hδ

/-- **Constructor `selectedCompact`.** Two members `Q.data pminus i`, `Q.data pplus i` of the
retained end family; their Hamiltonian is the physical round height (`EndMembers`, first field). -/
theorem paperAdmissibleFrames_selectedCompact (pminus pplus : Λ) (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.selectedCompact pminus pplus i Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b
    (cylNondegenerateEnd G φ hR edge _ i (hQ pminus i).2.2.2.2.2.1)
    (cylNondegenerateEnd G φ hR edge _ i (hQ pminus i).2.2.2.2.2.1)
    (cylNondegenerateEnd G φ hR edge _ i (hQ pplus i).2.2.2.2.2.1)
    (ContinuationChordEnds.cylCompact_levels i (hQ pminus i).2.2.2.2.2.1
      (hQ pplus i).2.2.2.2.2.1 Kf b)
    (cylCompactCoordinates G φ hR small edge _ i (hQ pminus i).2.2.2.2.2.1)
    (cylCompactCoordinates G φ hR small edge _ i (hQ pplus i).2.2.2.2.2.1)
    (fun _ ↦ nonempty_heightRotationFlow a (hQ pminus i).1 _)
    (fun _ ↦ nonempty_heightRotationFlow a (hQ pplus i).1 _) hδ

/-- **Constructor `ordinaryToSelectedIncoming`.** Ordinary member at stage `s` to the selected
compact incoming member `Q.data p (s, false)`. -/
theorem paperAdmissibleFrames_ordinaryToSelectedIncoming
    (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
    (Kf : CompactContinuationFamily (Pord.data s) (Q.data p (s, false))) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.ordinaryToSelectedIncoming Pord s p Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b
    (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (stageNondegenerateEnd G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (ContinuationChordEnds.ordinaryToCyl_levels Pord s (hQ p (s, false)).2.2.2.2.2.1 Kf b)
    (stageCoordinatesOn G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (fun _ ↦ nonempty_stageRotationFlow G φ Pord s _)
    (fun _ ↦ nonempty_heightRotationFlow a (hQ p (s, false)).1 _) hδ

/-- **Constructor `selectedIncomingToOrdinary`.** The selected compact incoming member
`Q.data p (s, false)` to the ordinary member at stage `s`. -/
theorem paperAdmissibleFrames_selectedIncomingToOrdinary
    (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
    (Kf : CompactContinuationFamily (Q.data p (s, false)) (Pord.data s)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.selectedIncomingToOrdinary Pord s p Kf) := by
  intro b
  exact compactFamilyBreakingFrames Kf b
    (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (stageNondegenerateEnd G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (ContinuationChordEnds.cylToOrdinary_levels Pord s (hQ p (s, false)).2.2.2.2.2.1 Kf b)
    (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (stageCoordinatesOn G φ Pord s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (fun _ ↦ nonempty_heightRotationFlow a (hQ p (s, false)).1 _)
    (fun _ ↦ nonempty_stageRotationFlow G φ Pord s _) hδ

/-! ## The eight compact branches together -/

variable (ordinaryAxes F aL) in
/-- The compact required continuation problems: every constructor of `PaperContinuation` except
the noncompact `selectedMoving`. -/
def PaperContinuationCompact (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .selectedMoving _ _ _ _ _ _ => False
  | _ => True

/-- **The eight compact branches of `PaperAdmissibleFrames`.** For every compact required
continuation problem (the eight constructors other than `selectedMoving`), every member of its
stored family, both sides and every matched pair, the admissible retained families of the compact
class exist at every weight `δ ≥ 0`. No hypothesis beyond the parameters of `PaperContinuation` and `0 ≤ δ`. -/
theorem paperAdmissibleFrames_compact (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (hc : PaperContinuationCompact hQ W ordinaryAxes F aL problem) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact paperAdmissibleFrames_ordinary hQ W Pm Pp s Kf hδ
  | compactPhysical i Kf => exact paperAdmissibleFrames_compactPhysical hQ W i Kf hδ
  | compactFinal i Kf => exact paperAdmissibleFrames_compactFinal hQ W i Kf hδ
  | ordinaryToIncoming Pord s Kf => exact paperAdmissibleFrames_ordinaryToIncoming hQ W Pord s Kf hδ
  | incomingToOrdinary Pord s Kf => exact paperAdmissibleFrames_incomingToOrdinary hQ W Pord s Kf hδ
  | selectedCompact pminus pplus i Kf =>
      exact paperAdmissibleFrames_selectedCompact hQ W pminus pplus i Kf hδ
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact paperAdmissibleFrames_ordinaryToSelectedIncoming hQ W Pord s p Kf hδ
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact paperAdmissibleFrames_selectedIncomingToOrdinary hQ W Pord s p Kf hδ
  | selectedMoving s he p bCyl forward Kf => exact (hc : False).elim

/-- **Reduction to the moving branch.** If the `selectedMoving` branch of `PaperAdmissibleFrames`
holds at `δ` for every moving problem, the recorded statement holds at `δ` for EVERY required
selected continuation problem (the eight compact branches by `paperAdmissibleFrames_compact`). This
does not prove the moving branch. -/
theorem paperAdmissibleFrames_of_moving {δ : ℝ} (hδ : 0 ≤ δ)
    (hMoving : ∀ (s : Finset E) (he : edge ∉ s) (p bCyl : Λ) (forward : Bool)
      (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR
        (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s bCyl) forward),
      PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.selectedMoving s he p bCyl forward Kf))
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | selectedMoving s he p bCyl forward Kf => exact hMoving s he p bCyl forward Kf
  | _ => exact paperAdmissibleFrames_compact hQ W _ (by exact trivial) hδ

end JainFirst.Unconditional.ContinuationBreakingFrames
