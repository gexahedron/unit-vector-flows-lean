module

public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice

/-!
# Formula certificates for the original compact continuation splice

The existing existence proof chooses an admissible bounded frame family but
forgets its explicit formula.  Here that same construction retains the actual
`splicedMatrix` formula and both alignments.  Continuity can then be proved
from the physical preglue family by `FramesSplice`, rather than assumed for
an arbitrary admissible rotation field.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish lengthShift_stripParameter)
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip

section Negative

variable {D : Type} [Fintype D] {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}


/-- The actual canonical matrix formula retained by a negative splice. -/
structure NegativeSplicedFormula
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    {F : ChordRotationFlow C} (T : NegativeSplicedFrames C w u F) : Prop where
  fixed : ∀ d, SpliceFixed (T.Tu d) (T.Tw d) (x.val chordStart d)
    (unitOrtho (x.val chordStart d))
  neck : ∀ R, T.start ≤ R → NeckSplice (C.straightC (negativeBreakingPreglue C w u R))
    (C.straightC u.map) (C.straightC w.map) R (-(R / 2))
  good : ∀ R (hR : T.start ≤ R) d,
    (neckSpliceData (neck R hR) d).Good (T.Tu d) (T.Tw d) (x.val chordStart d)
      (unitOrtho (x.val chordStart d))
  matrix_eq : ∀ R (hR : T.start ≤ R) d, (T.field R hR).matrix d =
    splicedMatrix F.toRotationFamily (neck R hR) fixed (good R hR) d
  left_eq : ∀ R (hR : T.start ≤ R) d, T.leftAlign R hR d =
    ContinuationBreakingFrames.leftAlign F.toRotationFamily (neck R hR) fixed (good R hR) d
  right_eq : ∀ R (hR : T.start ≤ R) d, T.rightAlign R hR d =
    ContinuationBreakingFrames.rightAlign F.toRotationFamily (neck R hR) fixed (good R hR) d

theorem exists_negativeSplicedFormula [FiniteDimensional ℝ V]
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) (F : ChordRotationFlow C)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ T : NegativeSplicedFrames C w u F, NegativeSplicedFormula T := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨Bu, hBu⟩ := hBu
  obtain ⟨Bw, hBw⟩ := hBw
  obtain ⟨Bu', hBu'⟩ := F.exists_straight_bound u.map u.smooth hBu
  obtain ⟨Bw', hBw'⟩ := F.exists_straight_bound w.map w.smooth hBw
  obtain ⟨B₁, hB₁⟩ := exists_negative_straight_fderiv_bound C w u incl hcol hBu' hBw'
  have hTuEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC u.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C u.map u.smooth d)
  have hTwEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC w.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC w.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C w.map w.smooth d)
  choose Tu hTuC using hTuEx
  choose Tw hTwC using hTwEx
  have hπ := rawProjBound_nonneg D
  have hTuB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tu d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTuC d).exists_globalFirstJetBound (B := rawProjBound D * max Bu' 0)
      (raw_straightC_coordinate_smooth C u.map u.smooth d) (Tu d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C u.map u.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBu' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hTwB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tw d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTwC d).exists_globalFirstJetBound (B := rawProjBound D * max Bw' 0)
      (raw_straightC_coordinate_smooth C w.map w.smooth d) (Tw d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C w.map w.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBw' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hF (d : D) : SpliceFixed (Tu d) (Tw d) (x.val chordStart d)
      (unitOrtho (x.val chordStart d)) := by
    refine spliceFixed_of_ends (Tu d) (Tw d) (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (u.map (chordFinish, t)) d = _
      rw [u.atInput t, C.back_chord]
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (w.map (chordStart, t)) d = _
      rw [w.atOutput t, C.back_chord]
  obtain ⟨Cspl, hCspl0, hCspl⟩ := exists_splicedRotationField_bound F.toRotationFamily hTuB hTwB hF
  obtain ⟨Cun, hCun0, hCun⟩ := F.exists_unstraight_bound
  choose η hη R₁ hW using fun d : D ↦ exists_window_control (hF d) one_pos
  have hclose : ∀ᶠ R : ℝ in atTop, ∀ d, ∀ z ∈ S₀, |z.1 + R / 2| ≤ 1 →
      dist (stripMap (C.straightC (negativeBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η d :=
    eventually_all.2 fun d ↦ eventually_negative_neck_close C w u hcol (hη d)
  have hR₁ : ∀ᶠ R : ℝ in atTop, ∀ d, R₁ d ≤ R / 2 :=
    eventually_all.2 fun d ↦ (eventually_ge_atTop (2 * R₁ d)).mono fun R hR ↦ by linarith
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((eventually_ge_atTop R₀).and (hB₁.and (hclose.and hR₁)))
  let start := max S R₀
  have hst (R : ℝ) (hR : start ≤ R) := hS R ((le_max_left _ _).trans hR)
  have hAt : NegativeBreakingPreglueAt C w u start := hR₀.mono (le_max_right _ _)
  have hN (R : ℝ) (hR : start ≤ R) : NeckSplice (C.straightC (negativeBreakingPreglue C w u R))
      (C.straightC u.map) (C.straightC w.map) R (-(R / 2)) := by
    have hA := hAt.at_length R hR
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun d ↦ ?_⟩
    · change C.back (q.2 : ℝ) (negativeBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (u.map (lengthShift (R / 2 - -(R / 2)) q.1, q.2))
      rw [hA.beyond_compact q hq, compactStripShift_apply,
        show R / 2 - -(R / 2) = R by ring]
    · change C.back (q.2 : ℝ) (negativeBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (w.map (lengthShift (-(R / 2) - -(R / 2)) q.1, q.2))
      rw [hA.central_compact q hq, sub_self, lengthShift_zero]
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ hA.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, incl, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  have hG (R : ℝ) (hR : start ≤ R) (d : D) :
      (neckSpliceData (hN R hR) d).Good (Tu d) (Tw d) (x.val chordStart d)
        (unitOrtho (x.val chordStart d)) := by
    refine (hW d (neckSpliceData (hN R hR) d) ?_ ?_).1
    · rw [neckSpliceData_R]
      exact (hst R hR).2.2.2 d
    · refine neckSpliceData_close (hN R hR) d (fun z hz hz1 ↦ ?_)
      rw [sub_neg_eq_add] at hz1
      exact (hst R hR).2.2.1 d z hz hz1
  let ρ := F.toRotationFamily
  let field : ∀ R, start ≤ R → RotationField (negativeBreakingPreglue C w u R) :=
    fun R hR ↦ splicedRotationField ρ (hN R hR) hF (hG R hR) (F.raw_straightC _)
  have hYbound (R : ℝ) (hR : start ≤ R) (d : D) (z : Point) (hz : z ∈ S₀) :
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (C.straightC (negativeBreakingPreglue C w u R)) z d))
        S₀ z‖ ≤ rawProjBound D * max B₁ 0 :=
    (norm_fderivWithin_straightC_raw_le C _ (hAt.at_length R hR).smooth d hz).trans
      (mul_le_mul (norm_rawProj_le d) (((hst R hR).2.1 z hz).trans (le_max_left _ _))
        (norm_nonneg _) hπ)
  refine ⟨{
    Tu := Tu
    Tw := Tw
    start := start
    start_at := hAt
    mapBound := Cun * (1 + max B₁ 0)
    map_bound := fun R hR z hz ↦ ?_
    field := field
    frameBound := Cspl * (rawProjBound D * max B₁ 0 + 1)
    field_bound := fun R hR z hz ↦ hCspl _ _ R _ (hN R hR) (hG R hR) (F.raw_straightC _) z hz _
      (by positivity) fun d ↦ hYbound R hR d z hz
    leftAlign := fun R hR ↦ ContinuationBreakingFrames.leftAlign ρ (hN R hR) hF (hG R hR)
    leftAlign_mem := fun R hR d ↦ ContinuationBreakingFrames.leftAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_left := fun R hR d z hz hzl ↦ ?_
    rightAlign := fun R hR ↦ ContinuationBreakingFrames.rightAlign ρ (hN R hR) hF (hG R hR)
    rightAlign_mem := fun R hR d ↦
      ContinuationBreakingFrames.rightAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_right := fun R hR d z hz hzr ↦ ?_
    Tu_certified := hTuC
    Tw_certified := hTwC }, ?_⟩
  · have hd : DifferentiableWithinAt ℝ (fun z ↦ incl (C.straight (negativeBreakingPreglue C w u R) z))
        S₀ z := ((contDiffOn_straight_ambient C incl _ (hAt.at_length R hR).smooth).differentiableOn
          (by simp)) z hz
    refine (hCun _ z hz hd).trans (mul_le_mul_of_nonneg_left ?_ hCun0)
    linarith [((hst R hR).2.1 z hz).trans (le_max_left B₁ 0)]
  · have h := splicedRotationField_matrix_left ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show R / 2 - -(R / 2) = R by ring] at h
  · have h := splicedRotationField_matrix_right ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show z.1 + (-(R / 2) - -(R / 2)) = z.1 by ring, Prod.mk.eta] at h

  · exact ⟨hF, hN, hG, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Negative

section Positive

variable {D : Type} [Fintype D] {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}


/-- The actual canonical matrix formula retained by a positive splice. -/
structure PositiveSplicedFormula
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    {F : ChordRotationFlow C} (T : PositiveSplicedFrames C w u F) : Prop where
  fixed : ∀ d, SpliceFixed (T.Tw d) (T.Tu d) (x.val chordStart d)
    (unitOrtho (x.val chordStart d))
  neck : ∀ R, T.start ≤ R → NeckSplice (C.straightC (positiveBreakingPreglue C w u R))
    (C.straightC w.map) (C.straightC u.map) R (R / 2)
  good : ∀ R (hR : T.start ≤ R) d,
    (neckSpliceData (neck R hR) d).Good (T.Tw d) (T.Tu d) (x.val chordStart d)
      (unitOrtho (x.val chordStart d))
  matrix_eq : ∀ R (hR : T.start ≤ R) d, (T.field R hR).matrix d =
    splicedMatrix F.toRotationFamily (neck R hR) fixed (good R hR) d
  left_eq : ∀ R (hR : T.start ≤ R) d, T.leftAlign R hR d =
    ContinuationBreakingFrames.leftAlign F.toRotationFamily (neck R hR) fixed (good R hR) d
  right_eq : ∀ R (hR : T.start ≤ R) d, T.rightAlign R hR d =
    ContinuationBreakingFrames.rightAlign F.toRotationFamily (neck R hR) fixed (good R hR) d

theorem exists_positiveSplicedFormula [FiniteDimensional ℝ V]
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) (F : ChordRotationFlow C)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap w.map z)) S₀ z‖ ≤ B) :
    ∃ T : PositiveSplicedFrames C w u F, PositiveSplicedFormula T := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨Bu, hBu⟩ := hBu
  obtain ⟨Bw, hBw⟩ := hBw
  obtain ⟨Bu', hBu'⟩ := F.exists_straight_bound u.map u.smooth hBu
  obtain ⟨Bw', hBw'⟩ := F.exists_straight_bound w.map w.smooth hBw
  obtain ⟨B₁, hB₁⟩ := exists_positive_straight_fderiv_bound C w u incl hcol hBu' hBw'
  have hTuEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC u.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C u.map u.smooth d)
  have hTwEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC w.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC w.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C w.map w.smooth d)
  choose Tu hTuC using hTuEx
  choose Tw hTwC using hTwEx
  have hπ := rawProjBound_nonneg D
  have hTuB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tu d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTuC d).exists_globalFirstJetBound (B := rawProjBound D * max Bu' 0)
      (raw_straightC_coordinate_smooth C u.map u.smooth d) (Tu d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C u.map u.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBu' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hTwB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tw d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTwC d).exists_globalFirstJetBound (B := rawProjBound D * max Bw' 0)
      (raw_straightC_coordinate_smooth C w.map w.smooth d) (Tw d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C w.map w.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBw' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hF (d : D) : SpliceFixed (Tw d) (Tu d) (x.val chordStart d)
      (unitOrtho (x.val chordStart d)) := by
    refine spliceFixed_of_ends (Tw d) (Tu d) (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (w.map (chordFinish, t)) d = _
      rw [w.atInput t, C.back_chord]
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (u.map (chordStart, t)) d = _
      rw [u.atOutput t, C.back_chord]
  obtain ⟨Cspl, hCspl0, hCspl⟩ := exists_splicedRotationField_bound F.toRotationFamily hTwB hTuB hF
  obtain ⟨Cun, hCun0, hCun⟩ := F.exists_unstraight_bound
  choose η hη R₁ hW using fun d : D ↦ exists_window_control (hF d) one_pos
  have hclose : ∀ᶠ R : ℝ in atTop, ∀ d, ∀ z ∈ S₀, |z.1 - R / 2| ≤ 1 →
      dist (stripMap (C.straightC (positiveBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η d :=
    eventually_all.2 fun d ↦ eventually_positive_neck_close C w u hcol (hη d)
  have hR₁ : ∀ᶠ R : ℝ in atTop, ∀ d, R₁ d ≤ R / 2 :=
    eventually_all.2 fun d ↦ (eventually_ge_atTop (2 * R₁ d)).mono fun R hR ↦ by linarith
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((eventually_ge_atTop R₀).and (hB₁.and (hclose.and hR₁)))
  let start := max S R₀
  have hst (R : ℝ) (hR : start ≤ R) := hS R ((le_max_left _ _).trans hR)
  have hAt : PositiveBreakingPreglueAt C w u start := hR₀.mono (le_max_right _ _)
  have hN (R : ℝ) (hR : start ≤ R) : NeckSplice (C.straightC (positiveBreakingPreglue C w u R))
      (C.straightC w.map) (C.straightC u.map) R (R / 2) := by
    have hA := hAt.at_length R hR
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun d ↦ ?_⟩
    · change C.back (q.2 : ℝ) (positiveBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (w.map (lengthShift (R / 2 - R / 2) q.1, q.2))
      rw [hA.central_compact q hq, sub_self, lengthShift_zero]
    · change C.back (q.2 : ℝ) (positiveBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (u.map (lengthShift (-(R / 2) - R / 2) q.1, q.2))
      rw [hA.beyond_compact q hq, compactStripShift_apply,
        show -(R / 2) - R / 2 = -R by ring]
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ hA.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, incl, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  have hG (R : ℝ) (hR : start ≤ R) (d : D) :
      (neckSpliceData (hN R hR) d).Good (Tw d) (Tu d) (x.val chordStart d)
        (unitOrtho (x.val chordStart d)) := by
    refine (hW d (neckSpliceData (hN R hR) d) ?_ ?_).1
    · rw [neckSpliceData_R]
      exact (hst R hR).2.2.2 d
    · exact neckSpliceData_close (hN R hR) d (fun z hz hz1 ↦ (hst R hR).2.2.1 d z hz hz1)
  let ρ := F.toRotationFamily
  let field : ∀ R, start ≤ R → RotationField (positiveBreakingPreglue C w u R) :=
    fun R hR ↦ splicedRotationField ρ (hN R hR) hF (hG R hR) (F.raw_straightC _)
  have hYbound (R : ℝ) (hR : start ≤ R) (d : D) (z : Point) (hz : z ∈ S₀) :
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (C.straightC (positiveBreakingPreglue C w u R)) z d))
        S₀ z‖ ≤ rawProjBound D * max B₁ 0 :=
    (norm_fderivWithin_straightC_raw_le C _ (hAt.at_length R hR).smooth d hz).trans
      (mul_le_mul (norm_rawProj_le d) (((hst R hR).2.1 z hz).trans (le_max_left _ _))
        (norm_nonneg _) hπ)
  refine ⟨{
    Tw := Tw
    Tu := Tu
    start := start
    start_at := hAt
    mapBound := Cun * (1 + max B₁ 0)
    map_bound := fun R hR z hz ↦ ?_
    field := field
    frameBound := Cspl * (rawProjBound D * max B₁ 0 + 1)
    field_bound := fun R hR z hz ↦ hCspl _ _ R _ (hN R hR) (hG R hR) (F.raw_straightC _) z hz _
      (by positivity) fun d ↦ hYbound R hR d z hz
    leftAlign := fun R hR ↦ ContinuationBreakingFrames.leftAlign ρ (hN R hR) hF (hG R hR)
    leftAlign_mem := fun R hR d ↦ ContinuationBreakingFrames.leftAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_left := fun R hR d z hz hzl ↦ ?_
    rightAlign := fun R hR ↦ ContinuationBreakingFrames.rightAlign ρ (hN R hR) hF (hG R hR)
    rightAlign_mem := fun R hR d ↦
      ContinuationBreakingFrames.rightAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_right := fun R hR d z hz hzr ↦ ?_
    Tu_certified := hTuC
    Tw_certified := hTwC }, ?_⟩
  · have hd : DifferentiableWithinAt ℝ (fun z ↦ incl (C.straight (positiveBreakingPreglue C w u R) z))
        S₀ z := ((contDiffOn_straight_ambient C incl _ (hAt.at_length R hR).smooth).differentiableOn
          (by simp)) z hz
    refine (hCun _ z hz hd).trans (mul_le_mul_of_nonneg_left ?_ hCun0)
    linarith [((hst R hR).2.1 z hz).trans (le_max_left B₁ 0)]
  · have h := splicedRotationField_matrix_left ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show z.1 + (R / 2 - R / 2) = z.1 by ring, Prod.mk.eta] at h
  · have h := splicedRotationField_matrix_right ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show z.1 + (-(R / 2) - R / 2) = z.1 - R by ring] at h

  · exact ⟨hF, hN, hG, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
