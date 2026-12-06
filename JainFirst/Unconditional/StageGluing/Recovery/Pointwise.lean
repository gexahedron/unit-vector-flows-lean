module

public import JainFirst.Unconditional.StageGluing.Recovery.Interfaces

/-!
# Actions 1–3 of the recovery lane: smooth recovery, physical equation, finite energy

The proved supplied-zero theorems of Codex's restored-stage recovery

* `retainedFrames_zero_smooth` (`Pairwise/NativeRestoredStageRecovery.lean:198`),
* `retainedFrames_zero_physical_equation` (`Pairwise/NativeRestoredStageEquation.lean:72`),
* `retainedFrames_zero_finiteEnergy` (`Pairwise/NativeRestoredStageEnergy.lean:189`),
* `retainedFrames_nativeStrip` (`Pairwise/NativeRestoredStageNative.lean:133`)

hold for every regional zero of every restored preglue of every retained framed family, at every stage (`∅`
included). Hence:

* **universal form** — for EVERY right inverse `Q` and zero `x` with an `IsCorrection` (any constants), in particular
  for every `(Q, x)` satisfying the completed-correction action's clause with the action's constants
  (`pointwise_at_action_zeros`, the referee's `bcref_consumers_at_action_zeros`): smoothness, the physical equation,
  finite energy and an actual native strip with the literal map. This makes the choice at `∅` irrelevant for actions
  1–3;
* **retained form** — for every family `A`, every member and every `R ≥ A.threshold`: actions 1–3 at the retained zero.

Nothing here uses a class, energy-addition or nonstationarity statement (no import of `Invariants.lean`).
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
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations stageCompletedCorrection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryPointwiseFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Universal form: every corrected zero of every retained restored preglue -/

/-- **Smoothness of every corrected zero**: for every retained framed family `W` (any stage, `∅` included), every
`R`, and every `(Q, x)` with `IsCorrection (W.restored R hR) M r bound Q x`, the literal restored-offset map of `x` is
smooth on the closed strip. -/
theorem isCorrection_smooth {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) (hR : W.frames.start ≤ R) {M r bound : ℝ}
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (x : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (h : IsCorrection (W.restored R hR) M r bound Q x) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
      (stripMap ((W.restored R hR).nativeChart.map x)) Floer.closedStrip :=
  NativeRestoredStage.retainedFrames_zero_smooth G φ W R hR x h.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- **The physical equation for every corrected zero** (same quantifiers as `isCorrection_smooth`). -/
theorem isCorrection_physicalEquation {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) (hR : W.frames.start ≤ R) {M r bound : ℝ}
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (x : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (h : IsCorrection (W.restored R hR) M r bound Q x) :
    ∀ z ∈ Floer.openStrip, stripResidual (P.data stage) ((W.restored R hR).nativeChart.map x) z = 0 :=
  NativeRestoredStage.retainedFrames_zero_physical_equation G φ W R hR x h.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- **Finite energy of every corrected zero** (same quantifiers as `isCorrection_smooth`). -/
theorem isCorrection_finiteEnergy {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) (hR : W.frames.start ≤ R) {M r bound : ℝ}
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (x : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (h : IsCorrection (W.restored R hR) M r bound Q x) :
    IntegrableOn (stripDensity (P.data stage) ((W.restored R hR).nativeChart.map x)) Floer.openStrip :=
  NativeRestoredStage.retainedFrames_zero_finiteEnergy G φ W R hR x h.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- **Every corrected zero is an actual native strip** with the literal restored-offset map (same quantifiers as
`isCorrection_smooth`). -/
theorem isCorrection_nativeStrip {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) (hR : W.frames.start ≤ R) {M r bound : ℝ}
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (x : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (h : IsCorrection (W.restored R hR) M r bound Q x) :
    ∃ w : Strip (P.data stage) input output, w.map = (W.restored R hR).nativeChart.map x :=
  ⟨correctedNativeStrip W R h, rfl⟩

/-- **Actions 1–3 at every zero of the completed-correction action** (the referee's form,
`bcref_consumers_at_action_zeros`): for the hypotheses of `StageCompletedCorrection`, with one set of constants
`κ M C r R₀` of the action's conclusion, for every member `b` of the complete carrier (every stage, `∅` included), every
`R ≥ R₀` and every `hR`: the action's own clause holds, and for EVERY `(Q, x)` with
`IsCorrection … M r (C e^{-κR}) Q x` (so for the action's zero, and at `∅` for whichever zero is chosen) the literal
restored map of `x` is smooth on the closed strip, satisfies the original equation on the open strip, has integrable
original `stripDensity`, and is the map of an actual native strip of `P(b.stage)` from `b.input` to `b.output`. -/
theorem pointwise_at_action_zeros {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) :
    ∃ κ > (0 : ℝ), ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∃ R₀ : ℝ,
      (∀ b : AllStageBrokenConfigurations G φ P,
        (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ R₀) ∧
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), R₀ ≤ R →
        ∀ hR : (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ R,
          (∃ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
              StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4)
            (x : StripW1p δ
              ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4),
            IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R hR) M r
              (C * Real.exp (-(κ * R))) Q x ∧
            ∀ hs : b.stage ≠ ∅,
              ∃ hle : (retainedCorrection hw hreg hs b.left.val b.right.val).start ≤ R,
                Q = (retainedCorrection hw hreg hs b.left.val b.right.val).inverse R hle ∧
                  x = (retainedCorrection hw hreg hs b.left.val b.right.val).correction R hle) ∧
          ∀ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
              StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4)
            (x : StripW1p δ
              ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4),
            IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R hR) M r
              (C * Real.exp (-(κ * R))) Q x →
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
                (stripMap (((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.map x))
                Floer.closedStrip ∧
              (∀ z ∈ Floer.openStrip, stripResidual (P.data b.stage)
                (((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.map x) z = 0) ∧
              IntegrableOn (stripDensity (P.data b.stage)
                (((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.map x))
                Floer.openStrip ∧
              ∃ w : Strip (P.data b.stage) b.input b.output,
                w.map = ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.map x := by
  obtain ⟨κ, hκ, M, hM, C, hC, r, hr, R₀, hStart, hAll⟩ :=
    stageCompletedCorrection G φ hε hπ hPacket hcap hd P hw hreg
  refine ⟨κ, hκ, M, hM, C, hC, r, hr, R₀, hStart, fun b R hR hRs ↦ ⟨hAll b R hR hRs, ?_⟩⟩
  intro Q x hQx
  exact ⟨isCorrection_smooth _ R hRs Q x hQx, isCorrection_physicalEquation _ R hRs Q x hQx,
    isCorrection_finiteEnergy _ R hRs Q x hQx, isCorrection_nativeStrip _ R hRs Q x hQx⟩

/-! ## Retained form: actions 1–3 for every family -/

namespace AllStageCorrectionFamily

/-- Actions 1–3 for every `(Q, x)` with the family's constants at every member and every `R ≥ threshold` (in
particular for the retained ones). -/
theorem pointwise_of_isCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R)
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (A.preglue b R hR).nativeChart.planes 4)
    (x : StripW1p δ (A.preglue b R hR).nativeChart.planes 4)
    (h : IsCorrection (A.preglue b R hR) A.inverseBound A.radius (A.constant * Real.exp (-(A.rate * R))) Q x) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
        (stripMap ((A.preglue b R hR).nativeChart.map x)) Floer.closedStrip ∧
      (∀ z ∈ Floer.openStrip, stripResidual (P.data b.stage) ((A.preglue b R hR).nativeChart.map x) z = 0) ∧
      IntegrableOn (stripDensity (P.data b.stage) ((A.preglue b R hR).nativeChart.map x)) Floer.openStrip ∧
      ∃ w : Strip (P.data b.stage) b.input b.output, w.map = (A.preglue b R hR).nativeChart.map x :=
  ⟨isCorrection_smooth _ R _ Q x h, isCorrection_physicalEquation _ R _ Q x h, isCorrection_finiteEnergy _ R _ Q x h,
    isCorrection_nativeStrip _ R _ Q x h⟩

/-- **Action 1 on every family** (`strip-gluing--stage-smooth-recovery`). -/
theorem smoothRecoveryAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : SmoothRecoveryAt A :=
  fun b R hR ↦ ⟨rfl, isCorrection_smooth _ R _ _ _ (A.isCorrection b R hR)⟩

/-- **Action 2 on every family** (`strip-gluing--stage-physical-equation`). -/
theorem physicalEquationAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : PhysicalEquationAt A :=
  fun b R hR ↦ isCorrection_physicalEquation _ R _ _ _ (A.isCorrection b R hR)

/-- **Action 3 on every family** (`strip-gluing--stage-finite-energy`). -/
theorem finiteEnergyAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : FiniteEnergyAt A :=
  fun b R hR ↦ isCorrection_finiteEnergy _ R _ _ _ (A.isCorrection b R hR)

/-- The recovered native strip's own smoothness field concerns exactly the literal map. -/
theorem nativeStrip_smooth {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap (A.nativeStrip b R hR).map)
      Floer.closedStrip :=
  (A.nativeStrip b R hR).smooth

end AllStageCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery
