module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Main
public import JainFirst.Pairwise.NativeRestoredStageNative

/-!
# The retained all-stage correction family (package R0 of the recovery lane `rcs`)

Survey: `research/agents/stage_gluing/recovery/PLAN.md`. The action `strip-gluing--stage-completed-correction`
(`BaseCorrection/Main.lean`, `stageCompletedCorrection`) concludes `CommonCorrection P hw hreg`
(`BaseCorrection/InterfacesBase.lean:193`): one rate, inverse bound, constant, radius and neck threshold `R₀` for the
complete finite carrier `AllStageBrokenConfigurations G φ P` of matching broken pairs at all stages (`∅` included),
and for every member and every `R ≥ R₀` a right inverse and a zero of the literal restored-offset completed equation
of the retained restored preglue `(retainedFrames G φ hw b.left.val b.right.val).restored R hR`; at `s ≠ ∅` these are
literally the retained corrections `retainedCorrection` of `strip-gluing--stage-pair-correction`.

`AllStageCorrectionFamily` is exactly a retained choice of that conclusion and nothing more: the constants, the
action's threshold `R₀` (`threshold`, with the bound on the starts of the retained framed families), and for every
member and every `R ≥ threshold` one right inverse `inverse b R _` and one zero `correction b R _` with `IsCorrection`
(at `s ≠ ∅` literally `retainedCorrection … .inverse/.correction`, field `proper`; at `∅` one choice of the action's
`∃ Q x`). The retained family `allStageCorrectionFamily` depends only on the completed correction
(`stageCompletedCorrection`); it is one `Classical.choice` depending only on `P`, `hw`, `hreg`
(`allStageCorrectionFamily_congr`). No class, energy or nonstationarity statement enters its construction (this
module does not import `NativeBaseStagePreglueClass` / `NativeBaseStagePreglueEnergy`).

The literal native recovery of the retained zero is `nativeStrip`, i.e. `retainedFrames_nativeStrip`
(`NativeRestoredStageNative.lean:133`) at that zero; its map is literally the restored-offset map (`nativeStrip_map`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection retainedCorrection)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations CommonCorrection stageCompletedCorrection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryFamilyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The literal native recovery of a corrected zero**: `retainedFrames_nativeStrip`
(`NativeRestoredStageNative.lean:133`) of the retained framed family `W` at the zero `x` of an `IsCorrection`, with its
region membership and its equation read off from that `IsCorrection`. Its map is literally
`(W.restored R hR).nativeChart.map x` (`correctedNativeStrip_map`). -/
def correctedNativeStrip {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) {hR : W.frames.start ≤ R} {M r bound : ℝ}
    {Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R hR).nativeChart.planes 4}
    {x : StripW1p δ (W.restored R hR).nativeChart.planes 4}
    (h : IsCorrection (W.restored R hR) M r bound Q x) : Strip (P.data stage) input output :=
  NativeRestoredStage.retainedFrames_nativeStrip G φ W R hR x h.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- The recovered strip has exactly the literal restored-offset map of the zero. -/
theorem correctedNativeStrip_map {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) {hR : W.frames.start ≤ R} {M r bound : ℝ}
    {Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R hR).nativeChart.planes 4}
    {x : StripW1p δ (W.restored R hR).nativeChart.planes 4}
    (h : IsCorrection (W.restored R hR) M r bound Q x) :
    (correctedNativeStrip W R h).map = (W.restored R hR).nativeChart.map x := rfl

/-- **The retained all-stage correction family** of a member `P` with weight `hw` and regular retained sections
`hreg`: exactly a retained choice of the conclusion of `strip-gluing--stage-completed-correction`
(`CommonCorrection`) — the common constants, the action's threshold `R₀`, and for every member `b` of the complete
finite carrier and every `R ≥ R₀` one right inverse and one zero of the literal restored-offset completed equation of
`(retainedFrames G φ hw b.left.val b.right.val).restored R _` with `IsCorrection` and these constants (literally
`retainedCorrection` at `s ≠ ∅`). -/
structure AllStageCorrectionFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) where
  /-- The common rate `κ`. -/
  rate : ℝ
  rate_pos : 0 < rate
  /-- The common right-inverse bound `M`. -/
  inverseBound : ℝ
  inverseBound_pos : 0 < inverseBound
  /-- The common constant `C` of the size bound `C e^{-κR}`. -/
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  /-- The common radius `r`. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The action's common neck threshold `R₀`. -/
  threshold : ℝ
  /-- Every retained framed family of the carrier starts before the threshold. -/
  frames_start_le : ∀ b : AllStageBrokenConfigurations G φ P,
    (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ threshold
  /-- The retained right inverse at every `R ≥ threshold`. -/
  inverse : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R),
    StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R
        ((frames_start_le b).trans hR)).nativeChart.planes 4
  /-- The retained zero at every `R ≥ threshold`. -/
  correction : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R),
    StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R
      ((frames_start_le b).trans hR)).nativeChart.planes 4
  /-- The Newton conclusion of the action with the common constants. -/
  isCorrection : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R),
    IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R ((frames_start_le b).trans hR))
      inverseBound radius (constant * Real.exp (-(rate * R))) (inverse b R hR) (correction b R hR)
  /-- At the stages `s ≠ ∅`: literally the retained corrections of `strip-gluing--stage-pair-correction`. -/
  proper : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R) (hs : b.stage ≠ ∅),
    ∃ hle : (retainedCorrection hw hreg hs b.left.val b.right.val).start ≤ R,
      inverse b R hR = (retainedCorrection hw hreg hs b.left.val b.right.val).inverse R hle ∧
        correction b R hR = (retainedCorrection hw hreg hs b.left.val b.right.val).correction R hle

/-- **Existence of the family** from the conclusion of the action (`CommonCorrection`) alone: the constants and the
threshold are the action's, the inverses and zeros are the action's own (`choose`). -/
theorem nonempty_allStageCorrectionFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) (h : CommonCorrection P hw hreg) :
    Nonempty (AllStageCorrectionFamily P hw hreg) := by
  obtain ⟨κ, hκ, M, hM, K, hK, r, hr, R₀, hstart, hcorr⟩ := h
  choose Q x hQx hprop using fun (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : R₀ ≤ R) ↦
    hcorr b R hR ((hstart b).trans hR)
  exact ⟨{
    rate := κ
    rate_pos := hκ
    inverseBound := M
    inverseBound_pos := hM
    constant := K
    constant_nonneg := hK
    radius := r
    radius_pos := hr
    threshold := R₀
    frames_start_le := hstart
    inverse := Q
    correction := x
    isCorrection := hQx
    proper := hprop }⟩

/-- **The retained all-stage correction family**, chosen once. It depends only on the completed correction
(`stageCompletedCorrection`, `BaseCorrection/Main.lean:54`); its hypotheses are exactly those of
`StageCompletedCorrection` (original local packet at `δ`, base model cap, `δ < cap`, member, weight, regular retained
sections). -/
def allStageCorrectionFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) : AllStageCorrectionFamily P hw hreg :=
  Classical.choice (nonempty_allStageCorrectionFamily P hw hreg
    (stageCompletedCorrection G φ hε hπ hPacket hcap hd P hw hreg))

/-- **One family per member, weight and regularity**: the retained family does not depend on the packet, the cap,
their rate or the proofs passed (proof irrelevance of the `Nonempty` witness). -/
theorem allStageCorrectionFamily_congr {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε hε' : 0 < εL) (hπ hπ' : εL < Real.pi) {rate rate' δ cap cap' : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hPacket' : OriginalLocalPacket εL hε' hπ' rate' δ F aL)
    (hcap : BaseModelWeightCap G φ εL cap) (hcap' : BaseModelWeightCap G φ εL cap')
    (hd : δ < cap) (hd' : δ < cap') (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) :
    allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg =
      allStageCorrectionFamily G φ hε' hπ' hPacket' hcap' hd' P hw hreg := rfl

namespace AllStageCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {hreg : AllStripsRegular G φ P hw}

/-- The retained restored preglue of a member at a neck length `R ≥ threshold`. -/
abbrev preglue (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : A.threshold ≤ R) :=
  (retainedFrames G φ hw b.left.val b.right.val).restored R ((A.frames_start_le b).trans hR)

/-- The retained zero lies in the coordinate region of the tube. -/
theorem correction_mem_region (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) : A.correction b R hR ∈ (A.preglue b R hR).nativeChart.region :=
  (A.isCorrection b R hR).2.2.2.2.1

/-- The retained zero solves the literal restored-offset completed equation. -/
theorem sectionMap_correction (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) : (A.preglue b R hR).nativeChart.sectionMap (A.correction b R hR) = 0 :=
  (A.isCorrection b R hR).2.2.2.2.2.2.1

/-- The exponential size bound with the common constants. -/
theorem correction_norm_le (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) : ‖A.correction b R hR‖ ≤ A.constant * Real.exp (-(A.rate * R)) :=
  (A.isCorrection b R hR).2.2.2.2.2.2.2.1

/-- **The literal native recovery** of the retained zero (`retainedFrames_nativeStrip`), for every `R ≥ threshold`. -/
def nativeStrip (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : A.threshold ≤ R) : Strip (P.data b.stage) b.input b.output :=
  correctedNativeStrip (retainedFrames G φ hw b.left.val b.right.val) R (A.isCorrection b R hR)

/-- The recovered strip has exactly the literal restored-offset map of the retained zero. -/
theorem nativeStrip_map (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) :
    (A.nativeStrip b R hR).map = (A.preglue b R hR).nativeChart.map (A.correction b R hR) := rfl

/-- The recovered strip is `retainedFrames_nativeStrip` of the retained zero. -/
theorem nativeStrip_eq (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) :
    A.nativeStrip b R hR = NativeRestoredStage.retainedFrames_nativeStrip G φ
      (retainedFrames G φ hw b.left.val b.right.val) R ((A.frames_start_le b).trans hR) (A.correction b R hR)
      (A.correction_mem_region b R hR) (A.sectionMap_correction b R hR) := rfl

/-- **The family witnesses the action's conclusion** (`CommonCorrection`) with its constants and its threshold. -/
theorem commonCorrection (A : AllStageCorrectionFamily P hw hreg) : CommonCorrection P hw hreg :=
  ⟨A.rate, A.rate_pos, A.inverseBound, A.inverseBound_pos, A.constant, A.constant_nonneg, A.radius, A.radius_pos,
    A.threshold, A.frames_start_le, fun b R hR _ ↦
      ⟨A.inverse b R hR, A.correction b R hR, A.isCorrection b R hR, A.proper b R hR⟩⟩

end AllStageCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery
