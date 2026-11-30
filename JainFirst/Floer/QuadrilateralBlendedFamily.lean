module

public import JainFirst.Floer.QuadrilateralCommonRetreat
public import JainFirst.Floer.PolygonDataInterpolation
public import JainFirst.Floer.FirstInputOuterRestrictions
public import JainFirst.Floer.QuadrilateralBaselineHamiltonians
public import JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.Floer.CayleyEndRetreat
import all JainFirst.Floer.PolygonDataInterpolation
import all JainFirst.Floer.QuadrilateralCayleyBaseline
import all JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# One quadrilateral perturbation interpolating the two sewings

Each inherited end first retreats to its common baseline radius, without
changing the coefficients. Only then do the two forms interpolate on the
now-shared end coordinates. Both of the original sewing ranges remain exact.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds CommonOutputSewing

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def changeDomain {d e : PolygonDomain 3} (h : d = e) (D : PolygonData d form) : PolygonData e form :=
  h ▸ D

private theorem changeDomain_heq {d e : PolygonDomain 3} (h : d = e) (D : PolygonData d form) :
    HEq (changeDomain h D) D := by
  cases h
  rfl

private theorem changeDomain_chart {d e : PolygonDomain 3} (h : d = e) (D : PolygonData d form)
    (i : Fin 4) (q : ℝ × ℝ) :
    ((changeDomain h D).endChart i).toFun q = (D.endChart i).toFun q := by
  cases h
  rfl

private theorem changeDomain_form {d e : PolygonDomain 3} (h : d = e) (D : PolygonData d form)
    (z : ℂ) (x : M) : (changeDomain h D).hamiltonianForm z x = D.hamiltonianForm z x := by
  cases h
  rfl

private theorem changeDomain_structure {d e : PolygonDomain 3} (h : d = e) (D : PolygonData d form)
    (z : ℂ) : (changeDomain h D).complexStructure z = D.complexStructure z := by
  cases h
  rfl

private def baseline (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3) :
    PolygonData d.val form :=
  quadrilateralBaselinePolygonData d quadrilateralBaselineScale quadrilateralBaselineScale_pos
    quadrilateralBaselineScale_le_one (pathStripData P Z) J hJ

private def firstRaw (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : oneNodeNormalizedScale d < 1 / 3) : PolygonData d.val form :=
  changeDomain (oneNodeRawParentDomain_recover d h)
    (twoInputRawFirstParentPolygonData P Z J hJ (oneNodeNormalizedScale d) (oneNodeNormalizedScale_pos d) h)

private def secondRaw (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter) : PolygonData d.val form :=
  let r := secondInputRecoveredParameter d
  let hr := secondInputRecoveredParameter_pos d
  let hr' := h.trans_le secondInputOuterParameter_le_half
  changeDomain (congrArg Subtype.val (secondInputParent_recover d hr'))
    (secondInputParentPolygonData P Z J hJ r hr hr' (secondInputDilation_lt_of_outer hr h))

private def firstRetreat (d : NormalizedDomain 3) (i : Fin 4) : ℝ :=
  polygonIntervalTransition (1 / 4) (7 / 24) (oneNodeNormalizedScale d) *
    radiusRetreat (decide (i = 0)) (firstParentCayleyRadius (oneNodeNormalizedScale d) i)
      (quadrilateralCayleyRadius d quadrilateralBaselineScale i)

private def firstWeight (d : NormalizedDomain 3) : ℝ :=
  polygonIntervalTransition (7 / 24) (5 / 16) (oneNodeNormalizedScale d)

private theorem firstRetreat_nonneg (d : NormalizedDomain 3) (i : Fin 4) :
    0 ≤ firstRetreat d i := by
  apply mul_nonneg (polygonIntervalTransition_nonneg _ _ _)
  apply radiusRetreat_nonneg _ (firstParentCayleyRadius_pos (oneNodeNormalizedScale_pos d) i)
    (cayleyRadius_pos d quadrilateralBaselineScale_pos i)
  have hh := quadrilateralBaseline_first_radius_le d i
  by_cases hi : i = 0 <;> simpa [hi] using hh

private def secondRetreatEnd : ℝ := (2 * (1 / 32) + secondInputOuterParameter) / 3
private def secondBlendEnd : ℝ := ((1 / 32) + 2 * secondInputOuterParameter) / 3

private theorem secondRetreat_end_gt_inner : (1 / 32 : ℝ) < secondRetreatEnd := by
  unfold secondRetreatEnd
  linarith [secondInputInnerRadius_lt_outer]

private theorem secondBlend_end_gt_retreat : secondRetreatEnd < secondBlendEnd := by
  unfold secondRetreatEnd secondBlendEnd
  linarith [secondInputInnerRadius_lt_outer]

private theorem secondBlend_end_lt_outer : secondBlendEnd < secondInputOuterParameter := by
  unfold secondBlendEnd
  linarith [secondInputInnerRadius_lt_outer]

private def secondRetreat (d : NormalizedDomain 3) (i : Fin 4) : ℝ :=
  let r := secondInputRecoveredParameter d
  polygonIntervalTransition (1 / 32) secondRetreatEnd r *
    radiusRetreat (decide (i = 0)) (secondParentCayleyRadius (secondInputDilationLinear r) i)
      (quadrilateralCayleyRadius d quadrilateralBaselineScale i)

private def secondWeight (d : NormalizedDomain 3) : ℝ :=
  polygonIntervalTransition secondRetreatEnd secondBlendEnd (secondInputRecoveredParameter d)

private theorem secondRetreat_nonneg (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter) (i : Fin 4) :
    0 ≤ secondRetreat d i := by
  let r := secondInputRecoveredParameter d
  let hr := secondInputRecoveredParameter_pos d
  have hs₀ := secondInputDilation_pos r hr
  have hs₁ := secondInputDilation_lt_of_outer hr h
  rw [secondInputDilation_eq_linear] at hs₀ hs₁
  apply mul_nonneg (polygonIntervalTransition_nonneg _ _ _)
  apply radiusRetreat_nonneg _ (secondParentCayleyRadius_pos hs₀ i)
    (cayleyRadius_pos d quadrilateralBaselineScale_pos i)
  have hh := quadrilateralBaseline_second_radius_le d (hs₁.le.trans (by norm_num)) i
  by_cases hi : i = 0 <;> simpa [hi] using hh

private theorem firstRaw_chart_centered (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : oneNodeNormalizedScale d < 1 / 3) (i : Fin 4) :
    EqOn ((firstRaw P Z J hJ d h).endChart i).toFun
      (centeredStrip (quadrilateralCayleyCenter d i) (firstParentCayleyRadius (oneNodeNormalizedScale d) i))
      (endHalfStrip (decide (i = 0))) := by
  intro q hq
  unfold firstRaw
  rw [changeDomain_chart, twoInputRawFirstParentPolygonData_endChart, quadrilateralCayleyCenter_first]
  exact firstParentEndChart_centeredStrip _ _ h i hq

private theorem secondRaw_chart_centered (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter) (i : Fin 4) :
    EqOn ((secondRaw P Z J hJ d h).endChart i).toFun
      (centeredStrip (quadrilateralCayleyCenter d i)
        (secondParentCayleyRadius (secondInputDilationLinear (secondInputRecoveredParameter d)) i))
      (endHalfStrip (decide (i = 0))) := by
  intro q hq
  let r := secondInputRecoveredParameter d
  let hr := secondInputRecoveredParameter_pos d
  let hr' := h.trans_le secondInputOuterParameter_le_half
  have he := secondInputParent_recover d hr'
  have hc := quadrilateralCayleyCenter_second r hr hr' i
  change quadrilateralCayleyCenter (secondInputParent (secondInputRecoveredParameter d) hr hr') i = _ at hc
  rw [he, secondInputDilation_eq_linear] at hc
  unfold secondRaw
  dsimp only
  rw [changeDomain_chart, secondInputParentPolygonData_endChart]
  exact (secondParentEndChart_centeredStrip r hr hr' (secondInputDilation_lt_of_outer hr h) i hq).trans
    (by rw [secondInputDilation_eq_linear, hc])

private def firstBlended (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : oneNodeNormalizedScale d < 1 / 3) : PolygonData d.val form :=
  interpolateShortenedPolygonData (firstRaw P Z J hJ d h) (baseline P Z J hJ d)
    (firstWeight d) (firstRetreat d) (firstRetreat_nonneg d)

private def secondBlended (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter) : PolygonData d.val form :=
  interpolateShortenedPolygonData (secondRaw P Z J hJ d h) (baseline P Z J hJ d)
    (secondWeight d) (secondRetreat d) (secondRetreat_nonneg d h)

/-- An actual baseline perturbation joined to both exact sewing collars. -/
def twoInputBlendedNormalizedPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3) :
    PolygonData d.val form :=
  if h₁ : oneNodeNormalizedScale d < 1 / 3 then firstBlended P Z J hJ d h₁
  else if h₂ : secondInputRecoveredParameter d < secondInputOuterParameter then secondBlended P Z J hJ d h₂
  else baseline P Z J hJ d

private theorem firstWeight_zero {d : NormalizedDomain 3} (h : oneNodeNormalizedScale d ≤ 1 / 4) :
    firstWeight d = 0 := polygonIntervalTransition_zero (by norm_num) (h.trans (by norm_num))

private theorem firstRetreat_zero {d : NormalizedDomain 3} (h : oneNodeNormalizedScale d ≤ 1 / 4) :
    firstRetreat d = 0 := by
  funext i
  unfold firstRetreat
  rw [polygonIntervalTransition_zero (by norm_num) h, zero_mul]
  rfl

private theorem secondWeight_zero {d : NormalizedDomain 3} (h : secondInputRecoveredParameter d ≤ 1 / 32) :
    secondWeight d = 0 :=
  polygonIntervalTransition_zero secondBlend_end_gt_retreat (h.trans secondRetreat_end_gt_inner.le)

private theorem secondRetreat_zero {d : NormalizedDomain 3} (h : secondInputRecoveredParameter d ≤ 1 / 32) :
    secondRetreat d = 0 := by
  funext i
  unfold secondRetreat
  dsimp only
  rw [polygonIntervalTransition_zero secondRetreat_end_gt_inner h, zero_mul]
  rfl

private theorem firstBlended_eq_raw (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : oneNodeNormalizedScale d ≤ 1 / 4) (h₁ : oneNodeNormalizedScale d < 1 / 3) :
    firstBlended P Z J hJ d h₁ = firstRaw P Z J hJ d h₁ := by
  unfold firstBlended
  generalize_proofs hR
  generalize he : firstRetreat d = δ at hR ⊢
  have hδ : δ = 0 := he.symm.trans (firstRetreat_zero h)
  clear he
  subst δ
  rw [firstWeight_zero h]
  exact interpolateShortenedPolygonData_zero _ _ _

private theorem secondBlended_eq_raw (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d ≤ 1 / 32) (h₂ : secondInputRecoveredParameter d < secondInputOuterParameter) :
    secondBlended P Z J hJ d h₂ = secondRaw P Z J hJ d h₂ := by
  unfold secondBlended
  generalize_proofs hR
  generalize he : secondRetreat d = δ at hR ⊢
  have hδ : δ = 0 := he.symm.trans (secondRetreat_zero h)
  clear he
  subst δ
  rw [secondWeight_zero h]
  exact interpolateShortenedPolygonData_zero _ _ _

private theorem rawFirst_heq (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    {s t : ℝ} (h : s = t) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1 / 3) (ht' : t < 1 / 3) :
    HEq (twoInputRawFirstParentPolygonData P Z J hJ s hs hs')
      (twoInputRawFirstParentPolygonData P Z J hJ t ht ht') := by
  cases h
  rfl

/-- The first exact sewing parent is retained as a literal polygon datum. -/
theorem twoInputBlendedNormalizedPolygonData_first (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    HEq (twoInputBlendedNormalizedPolygonData P Z J hJ (oneNodeSewingChart u))
      (twoInputFirstParentPolygonData P Z J hJ u hu) := by
  let d := oneNodeSewingChart u
  have h₀ : oneNodeNormalizedScale d < 1 / 4 := oneNodeNormalizedScale_lt_quarter (oneNodeSewingChart.map_source hu)
  have h₁ := h₀.trans (by norm_num : (1 / 4 : ℝ) < 1 / 3)
  unfold twoInputBlendedNormalizedPolygonData
  rw [dite_eq_left h₁, firstBlended_eq_raw P Z J hJ d h₀.le]
  unfold firstRaw
  refine (changeDomain_heq _ _).trans ((rawFirst_heq P Z J hJ
    (oneNodeNormalizedScale_atChart u hu) _ (oneNodePositiveScale u hu) _ (oneNodeScale_lt_oneThird _)).trans ?_)
  exact twoInputRawFirstParentPolygonData_atParameter P Z J hJ u hu

private theorem rawSecond_heq (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    {r t : ℝ} (h : r = t) (hr : 0 < r) (ht : 0 < t) (hr' : r < 1 / 2) (ht' : t < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (hs' : secondInputDilation t ht < 1 / 16) :
    HEq (secondInputParentPolygonData P Z J hJ r hr hr' hs)
      (secondInputParentPolygonData P Z J hJ t ht ht' hs') := by
  cases h
  rfl

/-- The common-source second parent is retained as a literal polygon datum. -/
theorem twoInputBlendedNormalizedPolygonData_second (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    twoInputBlendedNormalizedPolygonData P Z J hJ
        (secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u)) =
      secondInputParentPolygonData P Z J hJ (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
        (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu) := by
  let r := secondInputSewingRadius u
  let hr := secondInputSewingRadius_pos u hu
  let hr' := secondInputSewingRadius_lt u
  let d := secondInputParent r hr hr'
  have he : secondInputRecoveredParameter d = r := secondInputRecoveredParameter_atParent r hr hr'
  have h₀ : secondInputRecoveredParameter d < 1 / 32 := he ▸ secondInputSewingRadius_lt_inner u
  have h₂ := h₀.trans secondInputInnerRadius_lt_outer
  have h₁ : ¬ oneNodeNormalizedScale d < 1 / 3 :=
    fun h ↦ quadrilateralOuterSewingIntervals_disjoint d h h₂
  change twoInputBlendedNormalizedPolygonData P Z J hJ d = _
  unfold twoInputBlendedNormalizedPolygonData
  rw [dite_eq_right h₁, dite_eq_left h₂, secondBlended_eq_raw P Z J hJ d h₀.le]
  unfold secondRaw
  apply eq_of_heq
  exact (changeDomain_heq _ _).trans (rawSecond_heq P Z J hJ he _ _ _ _ _ _)

private theorem firstBlended_chart_formula (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : oneNodeNormalizedScale d < 1 / 3) (i : Fin 4) :
    EqOn ((firstBlended P Z J hJ d h).endChart i).toFun
      (centeredStrip (quadrilateralCayleyCenter d i)
        (shortenedRadius (decide (i = 0)) (firstParentCayleyRadius (oneNodeNormalizedScale d) i) (firstRetreat d i)))
      (endHalfStrip (decide (i = 0))) := by
  unfold firstBlended interpolateShortenedPolygonData
  exact shortenedEndChart_eq_centeredStrip _ _ (firstRetreat_nonneg d i) (firstRaw_chart_centered P Z J hJ d h i)

private theorem secondBlended_chart_formula (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter) (i : Fin 4) :
    EqOn ((secondBlended P Z J hJ d h).endChart i).toFun
      (centeredStrip (quadrilateralCayleyCenter d i)
        (shortenedRadius (decide (i = 0))
          (secondParentCayleyRadius (secondInputDilationLinear (secondInputRecoveredParameter d)) i) (secondRetreat d i)))
      (endHalfStrip (decide (i = 0))) := by
  unfold secondBlended interpolateShortenedPolygonData
  exact shortenedEndChart_eq_centeredStrip _ _ (secondRetreat_nonneg d h i) (secondRaw_chart_centered P Z J hJ d h i)

private theorem firstBlended_chart_baseline (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : oneNodeNormalizedScale d < 1 / 3) (hcut : 7 / 24 ≤ oneNodeNormalizedScale d) (i : Fin 4) :
    EqOn ((firstBlended P Z J hJ d h).endChart i).toFun ((baseline P Z J hJ d).endChart i).toFun
      (endHalfStrip (decide (i = 0))) := by
  intro p hp
  rw [firstBlended_chart_formula P Z J hJ d h i hp, firstRetreat,
    polygonIntervalTransition_one (by norm_num) hcut, one_mul,
    shortenedRadius_retreat _ (firstParentCayleyRadius_pos (oneNodeNormalizedScale_pos d) i)
      (cayleyRadius_pos d quadrilateralBaselineScale_pos i)]
  unfold baseline
  rw [quadrilateralBaselinePolygonData_endChart]
  exact (quadrilateralCayleyEndChart_apply _ _ _ _ i hp.2).symm

private theorem secondBlended_chart_baseline (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3)
    (h : secondInputRecoveredParameter d < secondInputOuterParameter)
    (hcut : secondRetreatEnd ≤ secondInputRecoveredParameter d) (i : Fin 4) :
    EqOn ((secondBlended P Z J hJ d h).endChart i).toFun ((baseline P Z J hJ d).endChart i).toFun
      (endHalfStrip (decide (i = 0))) := by
  intro p hp
  have hs : 0 < secondInputDilationLinear (secondInputRecoveredParameter d) := by
    rw [← secondInputDilation_eq_linear _ (secondInputRecoveredParameter_pos d)]
    exact secondInputDilation_pos _ _
  rw [secondBlended_chart_formula P Z J hJ d h i hp, secondRetreat]
  rw [polygonIntervalTransition_one secondRetreat_end_gt_inner hcut, one_mul,
    shortenedRadius_retreat _ (secondParentCayleyRadius_pos hs i)
      (cayleyRadius_pos d quadrilateralBaselineScale_pos i)]
  unfold baseline
  rw [quadrilateralBaselinePolygonData_endChart]
  exact (quadrilateralCayleyEndChart_apply _ _ _ _ i hp.2).symm

private theorem changeDomain_end_matches {d e : PolygonDomain 3} (h : d = e) (D : PolygonData d form)
    (i : Fin 4) (z : ℝ × ℝ) (x : M) (v : ℝ × ℝ) :
    (changeDomain h D).hamiltonianForm (((changeDomain h D).endChart i).toFun z) x
      (fderivWithin ℝ ((changeDomain h D).endChart i).toFun (endHalfStrip (decide (i = 0))) z v) =
    D.hamiltonianForm ((D.endChart i).toFun z) x
      (fderivWithin ℝ (D.endChart i).toFun (endHalfStrip (decide (i = 0))) z v) := by
  cases h
  rfl

/-- All four prescribed pair Hamiltonians survive the interpolation on the actual closed ends. -/
theorem twoInputBlendedNormalizedPolygonData_matchesEnds (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (d : NormalizedDomain 3) (i : Fin 4) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0)))
    (x : M) (v : ℝ × ℝ) :
    let D := twoInputBlendedNormalizedPolygonData P Z J hJ d
    let A := D.endChart i
    D.hamiltonianForm (A.toFun p) x (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) =
      v.2 * (pathStripData P Z i).hamiltonian (p.2, x) := by
  dsimp only
  let F := baseline P Z J hJ d
  let H : ℝ → ℝ := fun t ↦ (pathStripData P Z i).hamiltonian (t, x)
  have hb (q : ℝ × ℝ) (hq : q ∈ endHalfStrip (decide (i = 0))) (w : ℝ × ℝ) :=
    quadrilateralBaselinePolygonData_matchesEnds d quadrilateralBaselineScale quadrilateralBaselineScale_pos
      quadrilateralBaselineScale_le_one (pathStripData P Z) J hJ i hq x w
  unfold twoInputBlendedNormalizedPolygonData
  by_cases h₁ : oneNodeNormalizedScale d < 1 / 3
  · rw [dite_eq_left h₁]
    have he (h : firstWeight d ≠ 0) : 7 / 24 ≤ oneNodeNormalizedScale d :=
      (lt_of_not_ge (fun hcut ↦ h (polygonIntervalTransition_zero (by norm_num) hcut))).le
    apply interpolateShortenedPolygonData_matchesEnds (firstRaw P Z J hJ d h₁) F (firstWeight d)
      (firstRetreat d) (firstRetreat_nonneg d) i x H ?_ hb ?_ hp v
    · intro q hq w
      unfold firstRaw
      rw [changeDomain_end_matches]
      exact twoInputRawFirstParentPolygonData_matchesEnds P Z J hJ _ _ h₁ hP i hq x w
    · intro h
      exact firstBlended_chart_baseline P Z J hJ d h₁ (he h) i
  · rw [dite_eq_right h₁]
    by_cases h₂ : secondInputRecoveredParameter d < secondInputOuterParameter
    · rw [dite_eq_left h₂]
      have he (h : secondWeight d ≠ 0) : secondRetreatEnd ≤ secondInputRecoveredParameter d :=
        (lt_of_not_ge (fun hcut ↦ h (polygonIntervalTransition_zero secondBlend_end_gt_retreat hcut))).le
      apply interpolateShortenedPolygonData_matchesEnds (secondRaw P Z J hJ d h₂) F (secondWeight d)
        (secondRetreat d) (secondRetreat_nonneg d h₂) i x H ?_ hb ?_ hp v
      · intro q hq w
        unfold secondRaw
        dsimp only
        rw [changeDomain_end_matches]
        exact (secondInputParentPolygonData_matchesEnds P Z J hJ hP _ _ _
          (secondInputDilation_lt_of_outer _ h₂) i hq x).1 w
      · intro h
        exact secondBlended_chart_baseline P Z J hJ d h₂ (he h) i
    · rw [dite_eq_right h₂]
      exact hb p hp v

@[simp] theorem twoInputBlendedNormalizedPolygonData_structure (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3) (z : ℂ) :
    (twoInputBlendedNormalizedPolygonData P Z J hJ d).complexStructure z = J := by
  unfold twoInputBlendedNormalizedPolygonData
  split
  · unfold firstBlended interpolateShortenedPolygonData firstRaw
    exact (changeDomain_structure _ _ z).trans (twoInputRawFirstParentPolygonData_complexStructure P Z J hJ _ _ _ z)
  · split
    · unfold secondBlended interpolateShortenedPolygonData secondRaw
      exact (changeDomain_structure _ _ z).trans (secondInputParentPolygonData_complexStructure P Z J hJ _ _ _ _ z)
    · exact quadrilateralBaselinePolygonData_complexStructure d _ _ _ _ J hJ z

theorem twoInputBlendedNormalizedPolygonData_tangent (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3) {z : ℂ}
    (hz : z ∈ d.val.surface) (hside : z ∈ discBoundary) (x : M) :
    (twoInputBlendedNormalizedPolygonData P Z J hJ d).hamiltonianForm z x (Complex.I * z) = 0 := by
  have hB : (baseline P Z J hJ d).hamiltonianForm z x (Complex.I * z) = 0 :=
    quadrilateralBaselinePolygonData_tangent d _ _ _ _ J hJ hz hside x
  unfold twoInputBlendedNormalizedPolygonData
  split
  · rename_i h₁
    apply interpolateShortenedPolygonData_tangent _ _ _ _ _ x ?_ hB
    unfold firstRaw
    rw [changeDomain_form]
    have hz₁ : z ∈ (oneNodeRawParentDomain (oneNodeNormalizedScale d) (oneNodeNormalizedScale_pos d) h₁).surface := by
      rwa [oneNodeRawParentDomain_recover d h₁]
    exact twoInputRawFirstParentPolygonData_tangent P Z J hJ _ _ _ hz₁ hside x
  · split
    · rename_i h₂
      apply interpolateShortenedPolygonData_tangent _ _ _ _ _ x ?_ hB
      unfold secondRaw
      dsimp only
      rw [changeDomain_form]
      have h := h₂.trans_le secondInputOuterParameter_le_half
      have hz₂ : z ∈ (secondInputParent (secondInputRecoveredParameter d) (secondInputRecoveredParameter_pos d) h).val.surface := by
        rwa [secondInputParent_recover d h]
      exact secondInputParentPolygonData_tangent P Z J hJ _ _ _ _ hz₂ hside x
    · exact hB

/-- Installing the blended interior in the two-input geometry gives exactly this normalized family. -/
theorem twoInputNormalizedPolygonData_blended (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : NormalizedDomain 3) :
    twoInputNormalizedPolygonData P Z J hJ (twoInputBlendedNormalizedPolygonData P Z J hJ) d =
      twoInputBlendedNormalizedPolygonData P Z J hJ d := by
  classical
  let B := twoInputBlendedNormalizedPolygonData P Z J hJ
  by_cases h₁ : d ∈ oneNodeSewingChart.target
  · let u := oneNodeSewingChart.symm d
    have hu : SewingPositive u := oneNodeSewingChart.map_target h₁
    rw [← oneNodeSewingChart.right_inv h₁, ← twoInputQuadrilateralPolygonData_normalized]
    exact (twoInputQuadrilateralPolygonData_first P Z J hJ B u hu).trans
      (eq_of_heq (twoInputBlendedNormalizedPolygonData_first P Z J hJ u hu)).symm
  · by_cases h₂ : d ∈ secondInputSewingChart.target
    · let u := secondInputSewingChart.symm d
      have hu : SewingPositive u := by
        have h := secondInputSewingChart.map_target h₂
        rwa [secondInputSewingChart_source] at h
      have he : secondInputSewingChart u =
          secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) :=
        Subtype.ext (secondInputSewingChart_apply_of_positive u hu)
      rw [← secondInputSewingChart.right_inv h₂, he, ← twoInputQuadrilateralPolygonData_normalized]
      exact (twoInputQuadrilateralPolygonData_second P Z J hJ B u hu).trans
        (twoInputBlendedNormalizedPolygonData_second P Z J hJ u hu).symm
    · unfold twoInputNormalizedPolygonData
      rw [dite_eq_right h₁, dite_eq_right h₂]

end JainFirst.NativeInterface.V2
