module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.InterfacesBase
public import JainFirst.Pairwise.NativeBaseStageRetainedInverse
public import JainFirst.Pairwise.NativeBaseStageRetainedExterior
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseSelection
public import JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.StageGluing.Nonlinear.ConsumerFit
public import JainFirst.Unconditional.StageGluing.RightInverse.Assembly
public import JainFirst.Unconditional.StageGluing.BaseCorrection.PairCorrection

/-!
# Base stage of `strip-gluing--stage-completed-correction`: checked implications between the frozen statements

Campaign `bcc`. Everything here is proved from proved theorems and the frozen package statements
(`Interfaces.lean`, `InterfacesBase.lean`) taken as explicit hypotheses; nothing is assumed otherwise.

* `surjective_baseExteriorLeft_of_onto`, `surjective_baseExteriorRight_of_onto`: O5 gives the two premises of
  `exists_baseRetainedRightInverse_of_exteriorOnto` for every `Mo : ExteriorModels W` at `∅`.
* `baseRetainedRightInverse_of_onto`: O5 gives the base right inverse on the retained framed family, with the bound
  fixed before the neck length.
* `basePairCorrection_of`: O5 and C1 give C2 (the Newton step of `exists_correction_threshold` at `∅`).
* `commonCorrection_of_finite`: finiteness of the carrier, the base pair corrections and the proper-stage retained
  corrections give the common-constants conclusion of the action (this is package C3's assembly).
* `finite_allStageBrokenConfigurations`: the carrier is finite (proved nodes `ordinary-stage-data--chord-finiteness`
  and `strip-compactness`).
* `stageCompletedCorrection_of`: C2 gives the action (hypothesis form); `stageCompletedCorrectionOrder_of`: the
  hypothesis form gives the order-of-choices form (joint initial selector and `mixed-regularity`).
* `stageCompletedCorrection_of_packages`: O5 and C1 give the action.

Not here: O4 ⇒ O5 (instantiation of the ambient data at the base; left to the O5 agent, `Onto/Base.lean`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap
  exists_baseRetainedRightInverse_of_exteriorOnto nonempty_baseExteriorModels
  selectedWeightOrder_with_originalPacket_baseModels)
open JainFirst.Pairwise.NativeRestoredStage (ProperStageBrokenConfigurations
  properStageBrokenConfigurations_finite)
open JainFirst.Pairwise.NativeSelectedStageCompactness
  (originalPacket_retainedRegular_allStage_isolated_finite)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames
  retainedFrames_remainderEstimate)
open JainFirst.Unconditional.StageGluing.RightInverse (HasRightInverseLE spliceDerivative
  spliceDerivative_hasFDerivAt)
open JainFirst.Unconditional.StageGluing.RightInverse.Retained (ExteriorModels)
open JainFirst.Unconditional.StageGluing.Nonlinear (exists_zero_of_remainderEstimateAt)
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection CorrectedAt RetainedCorrection
  retainedCorrection correctionRate)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseCorrectionAssemblyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## O5 ⇒ the two premises ⇒ the base right inverse -/

/-- **O5 gives the left premise** of `exists_baseRetainedRightInverse_of_exteriorOnto`. -/
theorem surjective_baseExteriorLeft_of_onto {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hO5 : BaseSectionOnto G φ)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    Surjective Mo.left.linearization :=
  hO5 hε hπ hPacket hcap hd P u W.axes W.hamiltonian_eq Mo.left (fun d ↦ by
    rw [Mo.left_frame]
    exact W.left_certified d)

/-- **O5 gives the right premise** of `exists_baseRetainedRightInverse_of_exteriorOnto`. -/
theorem surjective_baseExteriorRight_of_onto {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hO5 : BaseSectionOnto G φ)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    Surjective Mo.right.linearization :=
  hO5 hε hπ hPacket hcap hd P v W.axes W.hamiltonian_eq Mo.right (fun d ↦ by
    rw [Mo.right_frame]
    exact W.right_certified d)

/-- **The base right inverse on the retained framed family**, from O5: a bound `M > 0`, fixed before the neck
length, such that for all large `R` the splice derivative of `(retainedFrames G φ hw u v).restored R hR` has a right
inverse of norm at most `M`. -/
theorem baseRetainedRightInverse_of_onto {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hO5 : BaseSectionOnto G φ)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
      HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M := by
  obtain ⟨Mo⟩ := nonempty_baseExteriorModels G φ P hw (retainedFrames G φ hw u v)
  exact exists_baseRetainedRightInverse_of_exteriorOnto G φ P hw hcap hd _ Mo
    (surjective_baseExteriorLeft_of_onto G φ hO5 hε hπ hPacket hcap hd P hw _ Mo)
    (surjective_baseExteriorRight_of_onto G φ hO5 hε hπ hPacket hcap hd P hw _ Mo)

/-! ## (O5 + C1) ⇒ C2 -/

/-- **(O5 + C1) ⇒ C2.** The base pair correction from the base right inverse (`baseRetainedRightInverse_of_onto`).
The Newton step is `basePairCorrection_of_rightInverse` (`PairCorrection.lean`): the copy at the base stage of
`exists_correction_threshold` (`Correction/Main.lean:129`) with the stage-generic nonlinear estimate
(`retainedFrames_remainderEstimate`) and the base error bound for every restored preglue (C1, used there through the
proved `baseErrorForEvery`; the hypothesis `_hC1` is kept so that the package list of the closing theorem is
explicit). -/
theorem basePairCorrection_of {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hO5 : BaseSectionOnto G φ)
    (_hC1 : BaseErrorForEvery G φ) : BasePairCorrection G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw input middle output
  exact basePairCorrection_of_rightInverse G φ P hw input middle output fun u v ↦
    baseRetainedRightInverse_of_onto G φ hO5 hε hπ hPacket hcap hd P hw u v

/-! ## Finite bounds -/

/-- A positive lower bound of finitely many positive reals. -/
theorem exists_pos_le_of_finite {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > (0 : ℝ), ∀ i, c ≤ f i := by
  classical
  cases nonempty_fintype ι
  have hS : 0 ≤ ∑ j, 1 / f j := Finset.sum_nonneg fun j _ ↦ (one_div_pos.2 (hf j)).le
  refine ⟨1 / (∑ j, 1 / f j + 1), by positivity, fun i ↦ ?_⟩
  have hi : 1 / f i ≤ ∑ j, 1 / f j :=
    Finset.single_le_sum (fun j _ ↦ (one_div_pos.2 (hf j)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ (by positivity)]
  have h1 : f i * (1 / f i) = 1 := by field_simp [(hf i).ne']
  calc (1 : ℝ) = f i * (1 / f i) := h1.symm
    _ ≤ f i * (∑ j, 1 / f j + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (hf i).le

/-- An upper bound of finitely many reals. -/
theorem exists_ge_of_finite {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ C : ℝ, ∀ i, f i ≤ C := by
  classical
  cases nonempty_fintype ι
  exact ⟨∑ j, |f j|, fun i ↦ (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i))⟩

/-! ## The carrier -/

/-- **The carrier is finite**: chords by `chordFiniteness` (`ordinary-stage-data--chord-finiteness`), isolated
fibres at every stage, `∅` included, by `originalPacket_retainedRegular_allStage_isolated_finite`
(`strip-compactness`). -/
theorem finite_allStageBrokenConfigurations {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} {hε : 0 < εL} {hπ : εL < Real.pi} {rate δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) :
    Finite (AllStageBrokenConfigurations G φ P) := by
  have hIso : ∀ (s : Finset E) (i o : mixedStageChord G (P.data s) s), Finite (IsolatedStrip i o) :=
    fun s i o ↦ originalPacket_retainedRegular_allStage_isolated_finite G φ P hw
      (fun s hs i o u _ ↦ hreg s hs i o u) hPacket s i o
  have : Finite (ProperStageBrokenConfigurations G φ P) :=
    properStageBrokenConfigurations_finite G φ P (fun s _ i o ↦ hIso s i o)
  have : Finite (mixedStageChord G (P.data ∅) ∅) := chordFiniteness G φ axes F aL P ∅
  have : ∀ i o : mixedStageChord G (P.data ∅) ∅, Finite (IsolatedStrip i o) := hIso ∅
  infer_instance

/-! ## C3: the common constants -/

/-- The per-member data of the carrier: a rate, an inverse bound, a constant, a radius and a threshold past the
start of the retained family, with the correction for every larger neck length; at `s ≠ ∅` the retained correction. -/
theorem exists_member_correction {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    (hBase : ∀ (input middle output : mixedStageChord G (P.data ∅) ∅),
      ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
        ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
          ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
            CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r (C * Real.exp (-(κ * R))))
    (b : AllStageBrokenConfigurations G φ P) :
    ∃ κ > (0 : ℝ), ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∃ T : ℝ,
      (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ T ∧
      ∀ R : ℝ, T ≤ R → ∀ hR : (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ R,
        ∃ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
            StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4)
          (x : StripW1p δ
            ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4),
          IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R hR) M r
            (C * Real.exp (-(κ * R))) Q x ∧
          ∀ hs : b.stage ≠ ∅,
            ∃ hle : (retainedCorrection hw hreg hs b.left.val b.right.val).start ≤ R,
              Q = (retainedCorrection hw hreg hs b.left.val b.right.val).inverse R hle ∧
                x = (retainedCorrection hw hreg hs b.left.val b.right.val).correction R hle := by
  cases b with
  | inl b =>
    let W := retainedCorrection hw hreg b.1.property b.leftRepresentative.val
      b.rightRepresentative.val
    refine ⟨correctionRate hw b.1.property b.2.1 b.2.2.2.1 b.2.2.1,
      Correction.correctionRate_pos hw b.1.property b.2.1 b.2.2.2.1 b.2.2.1,
      W.inverseBound, W.inverseBound_pos, W.constant, W.constant_nonneg, W.radius, W.radius_pos,
      W.start, W.frames_start_le, fun R hRT hR ↦ ⟨W.inverse R hRT, W.correction R hRT,
        W.isCorrection R hRT, fun _ ↦ ⟨hRT, rfl, rfl⟩⟩⟩
  | inr b =>
    obtain ⟨κ, hκ, hPairs⟩ := hBase b.1 b.2.2.1 b.2.1
    obtain ⟨M, hM, C, hC, r, hr, hEv⟩ := hPairs (Quotient.out b.2.2.2.1.val).val
      (Quotient.out b.2.2.2.2.val).val
    obtain ⟨T, hT⟩ := eventually_atTop.1 hEv
    refine ⟨κ, hκ, M, hM, C, hC, r, hr,
      max T (retainedFrames G φ hw (Quotient.out b.2.2.2.1.val).val
        (Quotient.out b.2.2.2.2.val).val).frames.start, le_max_right _ _, fun R hRT hR ↦ ?_⟩
    obtain ⟨Q, x, hQx⟩ := hT R ((le_max_left _ _).trans hRT) hR
    exact ⟨Q, x, hQx, fun hs ↦ (hs rfl).elim⟩

/-- **C3: the common constants over the finite carrier.** From finiteness of the carrier, the base pair corrections
(the conclusion of C2 for `P`, `hw`) and the proper-stage retained corrections. -/
theorem commonCorrection_of_finite {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    (hFinite : Finite (AllStageBrokenConfigurations G φ P))
    (hBase : ∀ (input middle output : mixedStageChord G (P.data ∅) ∅),
      ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
        ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
          ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
            CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r (C * Real.exp (-(κ * R)))) :
    CommonCorrection P hw hreg := by
  have := hFinite
  choose κ hκ M hM C hC r hr T hT hCorr using exists_member_correction P hw hreg hBase
  obtain ⟨κ₀, hκ₀, hκ₀b⟩ := exists_pos_le_of_finite κ hκ
  obtain ⟨r₀, hr₀, hr₀b⟩ := exists_pos_le_of_finite r hr
  obtain ⟨Mu, hMu⟩ := exists_ge_of_finite M
  obtain ⟨Cu, hCu⟩ := exists_ge_of_finite C
  -- per member: past `T₂ b` the size bound is below the common radius
  have hSmall : ∀ b, ∃ T₂ : ℝ, ∀ R : ℝ, T₂ ≤ R → C b * Real.exp (-(κ b * R)) ≤ r₀ := by
    intro b
    have hLim : Tendsto (fun R : ℝ ↦ C b * Real.exp (-(κ b * R))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (hκ b))).const_mul (C b)
      simpa [Function.comp_def] using h
    exact eventually_atTop.1 ((hLim.eventually (gt_mem_nhds hr₀)).mono fun _ h ↦ h.le)
  choose T₂ hT₂ using hSmall
  obtain ⟨Ru, hRu⟩ := exists_ge_of_finite fun b ↦ max (T b) (max (T₂ b) 0)
  refine ⟨κ₀, hκ₀, max Mu 1, lt_of_lt_of_le one_pos (le_max_right _ _), max Cu 0,
    le_max_right _ _, r₀, hr₀, max Ru 0, fun b ↦ ?_, fun b R hR hRs ↦ ?_⟩
  · exact (hT b).trans ((le_max_left _ _).trans ((hRu b).trans (le_max_left _ _)))
  · have hRb : max (T b) (max (T₂ b) 0) ≤ R := (hRu b).trans ((le_max_left _ _).trans hR)
    have hTR : T b ≤ R := (le_max_left _ _).trans hRb
    have hT₂R : T₂ b ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hRb)
    have hR0 : 0 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hRb)
    obtain ⟨Q, x, ⟨hball, hDQ, hQ, -, hxR, hxQ, hx0, hxn, hxu⟩, hId⟩ := hCorr b R hTR hRs
    refine ⟨Q, x, ⟨(closedBall_subset_closedBall (hr₀b b)).trans hball, hDQ,
      hQ.trans ((hMu b).trans (le_max_left _ _)), ?_, hxR, hxQ, hx0, ?_,
      fun y hy hyQ hy0 ↦ hxu y (closedBall_subset_closedBall (hr₀b b) hy) hyQ hy0⟩, hId⟩
    · exact mem_closedBall_zero_iff.2 (hxn.trans (hT₂ b R hT₂R))
    · have hexp : Real.exp (-(κ b * R)) ≤ Real.exp (-(κ₀ * R)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hκ₀b b) hR0))
      calc ‖x‖ ≤ C b * Real.exp (-(κ b * R)) := hxn
        _ ≤ max Cu 0 * Real.exp (-(κ b * R)) :=
            mul_le_mul_of_nonneg_right ((hCu b).trans (le_max_left _ _)) (Real.exp_nonneg _)
        _ ≤ max Cu 0 * Real.exp (-(κ₀ * R)) :=
            mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

/-! ## C2 ⇒ C4 -/

/-- **C2 ⇒ the action, hypothesis form.** -/
theorem stageCompletedCorrection_of {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hC2 : BasePairCorrection G φ) :
    StageCompletedCorrection G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact commonCorrection_of_finite P hw hreg
    (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)
    (hC2 hε hπ hPacket hcap hd P hw)

/-- **The action, order-of-choices form, from the hypothesis form**: the joint initial selector
(`selectedWeightOrder_with_originalPacket_baseModels`) and the member of `mixed-regularity` (`mixedRegularityAll`). -/
theorem stageCompletedCorrectionOrder_of {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (h : StageCompletedCorrection G φ) :
    StageCompletedCorrectionOrder G φ := by
  intro axes ha
  obtain ⟨cap, hcap, hsel⟩ := selectedWeightOrder_with_originalPacket_baseModels G φ axes ha
  refine ⟨cap, hcap, fun {εL} hε hπ ↦ ?_⟩
  obtain ⟨rate, hrate, δ, hδ, hδc, F, aL, hPacket, ⟨baseCap, hBase, hdb⟩, hW, -⟩ := hsel hε hπ
  refine ⟨rate, hrate, δ, hδ, hδc, F, aL, hPacket, ⟨baseCap, hBase, hdb⟩, hW, fun P₀ ↦ ?_⟩
  obtain ⟨P, hP, hreg⟩ := mixedRegularityAll G φ axes ha F aL δ hW P₀
  exact ⟨P, hP, fun hw ↦ ⟨hreg hw, h hε hπ hPacket hBase hdb P hw (hreg hw)⟩⟩

/-- **The closing step**: O5 and C1 give the action in both forms. -/
theorem stageCompletedCorrection_of_packages {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hO5 : BaseSectionOnto G φ)
    (hC1 : BaseErrorForEvery G φ) :
    StageCompletedCorrection G φ ∧ StageCompletedCorrectionOrder G φ :=
  ⟨stageCompletedCorrection_of G φ (basePairCorrection_of G φ hO5 hC1),
    stageCompletedCorrectionOrder_of G φ (stageCompletedCorrection_of G φ (basePairCorrection_of G φ hO5 hC1))⟩

end JainFirst.Unconditional.StageGluing.BaseCorrection

/-! ## Audit: enforced axiom guards (frozen statements of `InterfacesBase.lean` and the implications above) -/

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.BaseSectionOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.BaseSectionOnto

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.BasePairCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.BasePairCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.CommonCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.CommonCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.StageCompletedCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.StageCompletedCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.StageCompletedCorrectionOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.StageCompletedCorrectionOrder

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorLeft_of_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorLeft_of_onto

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorRight_of_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorRight_of_onto

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseRetainedRightInverse_of_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseRetainedRightInverse_of_onto

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.basePairCorrection_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.basePairCorrection_of

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.exists_pos_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.exists_pos_le_of_finite

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.exists_ge_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.exists_ge_of_finite

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.finite_allStageBrokenConfigurations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.finite_allStageBrokenConfigurations

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.exists_member_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.exists_member_correction

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.commonCorrection_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.commonCorrection_of_finite

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrection_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrection_of

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrectionOrder_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrectionOrder_of

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrection_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrection_of_packages
