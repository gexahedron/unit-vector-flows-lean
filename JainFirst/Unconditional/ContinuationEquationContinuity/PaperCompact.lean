module

public import JainFirst.Unconditional.ContinuationEquationContinuity.PaperStatement
public import JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact

/-!
# The eight compact paper cases, with full neck continuity

Each proof uses exactly the published original end, chord, brane and rotation
facts used by the original compact-frame theorem. The strengthened producer
constructs the actual full physical jet continuity, source gauges, original
restored equation and compactified native map on a single local source ball.
No additional hypothesis is imposed on a paper continuation problem.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Unconditional.ContinuationBreakingFrames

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
theorem paperContinuousFrames_ordinary (Pm Pp : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Pm.data s) (Pp.data s)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.ordinary Pm Pp s Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b (stageNondegenerateEnd G φ Pm s rfl)
    (stageNondegenerateEnd G φ Pm s rfl) (stageNondegenerateEnd G φ Pp s rfl)
    (ContinuationChordEnds.ordinary_levels Pm Pp s Kf b)
    (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)
    (fun _ ↦ nonempty_stageRotationFlow G φ Pm s _) (fun _ ↦ nonempty_stageRotationFlow G φ Pp s _)
    hδ

/-- **Constructor `compactPhysical`.** Both ends the physical cylindrical end `Physical i`. -/
theorem paperContinuousFrames_compactPhysical (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Physical i) (Physical i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.compactPhysical i Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (ContinuationChordEnds.cylCompact_levels i (paperEnd hQ i) (paperEnd hQ i) Kf b)
    (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
    (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
    (fun _ ↦ nonempty_heightRotationFlow (A := Physical i) a rfl _)
    (fun _ ↦ nonempty_heightRotationFlow (A := Physical i) a rfl _) hδ

/-- **Constructor `compactFinal`.** Both ends the final-time frame `Final i` of the physical end. -/
theorem paperContinuousFrames_compactFinal (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Final i) (Final i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.compactFinal i Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i))
    (ContinuationChordEnds.compactFinal_levels hQ i Kf b)
    (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
    (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
    (fun _ ↦ nonempty_finalRotationFlow (Physical i) _)
    (fun _ ↦ nonempty_finalRotationFlow (Physical i) _) hδ

/-- **Constructor `ordinaryToIncoming`.** Ordinary member at stage `s` to the physical incoming end
`Physical (s, false)`. -/
theorem paperContinuousFrames_ordinaryToIncoming (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Pord.data s) (Physical (s, false))) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.ordinaryToIncoming Pord s Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b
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
theorem paperContinuousFrames_incomingToOrdinary (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Physical (s, false)) (Pord.data s)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.incomingToOrdinary Pord s Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b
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
theorem paperContinuousFrames_selectedCompact (pminus pplus : Λ) (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.selectedCompact pminus pplus i Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b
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
theorem paperContinuousFrames_ordinaryToSelectedIncoming
    (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
    (Kf : CompactContinuationFamily (Pord.data s) (Q.data p (s, false))) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.ordinaryToSelectedIncoming Pord s p Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b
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
theorem paperContinuousFrames_selectedIncomingToOrdinary
    (Pord : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
    (Kf : CompactContinuationFamily (Q.data p (s, false)) (Pord.data s)) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ (.selectedIncomingToOrdinary Pord s p Kf) := by
  intro b
  exact compactFamilyContinuousFrames Kf b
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


/-- **The eight compact branches of `PaperContinuousFrames`.** For every compact required
continuation problem (the eight constructors other than `selectedMoving`), every member of its
stored family, both sides and every matched pair, the admissible retained families of the compact
class exist at every weight `δ ≥ 0`. No hypothesis beyond the parameters of `PaperContinuation` and `0 ≤ δ`. -/
theorem paperContinuousFrames_compact (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (hc : PaperContinuationCompact hQ W ordinaryAxes F aL problem) {δ : ℝ} (hδ : 0 ≤ δ) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact paperContinuousFrames_ordinary hQ W Pm Pp s Kf hδ
  | compactPhysical i Kf => exact paperContinuousFrames_compactPhysical hQ W i Kf hδ
  | compactFinal i Kf => exact paperContinuousFrames_compactFinal hQ W i Kf hδ
  | ordinaryToIncoming Pord s Kf => exact paperContinuousFrames_ordinaryToIncoming hQ W Pord s Kf hδ
  | incomingToOrdinary Pord s Kf => exact paperContinuousFrames_incomingToOrdinary hQ W Pord s Kf hδ
  | selectedCompact pminus pplus i Kf =>
      exact paperContinuousFrames_selectedCompact hQ W pminus pplus i Kf hδ
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact paperContinuousFrames_ordinaryToSelectedIncoming hQ W Pord s p Kf hδ
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact paperContinuousFrames_selectedIncomingToOrdinary hQ W Pord s p Kf hδ
  | selectedMoving s he p bCyl forward Kf => exact (hc : False).elim

/-- **Reduction to the moving branch.** If the `selectedMoving` branch of `PaperContinuousFrames`
holds at `δ` for every moving problem, the recorded statement holds at `δ` for EVERY required
selected continuation problem (the eight compact branches by `paperContinuousFrames_compact`). This
does not prove the moving branch. -/
theorem paperContinuousFrames_of_moving {δ : ℝ} (hδ : 0 ≤ δ)
    (hMoving : ∀ (s : Finset E) (he : edge ∉ s) (p bCyl : Λ) (forward : Bool)
      (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR
        (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s bCyl) forward),
      PaperContinuousFrames hQ W ordinaryAxes F aL δ (.selectedMoving s he p bCyl forward Kf))
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | selectedMoving s he p bCyl forward Kf => exact hMoving s he p bCyl forward Kf
  | _ => exact paperContinuousFrames_compact hQ W _ (by exact trivial) hδ

end JainFirst.Unconditional.ContinuationEquationContinuity
