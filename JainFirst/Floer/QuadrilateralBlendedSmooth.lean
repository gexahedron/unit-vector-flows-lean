module

public import JainFirst.Floer.QuadrilateralBlendedFamily
public import JainFirst.Floer.QuadrilateralBaselineSmooth
public import JainFirst.Floer.SewnQuadrilateralFormsSmooth
public import JainFirst.NativeInterface.V2.QuadrilateralAngles
import all JainFirst.Floer.QuadrilateralBlendedFamily
import all JainFirst.Floer.QuadrilateralCayleyBaseline
import all JainFirst.Floer.SewnQuadrilateralFormsSmooth
import all JainFirst.Floer.TwoInputCayleyInheritance
import all JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula

/-! The completed quadrilateral family is jointly smooth across both sewing transitions. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds CommonOutputSewing

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {d : A → NormalizedDomain 3} {U : Set A}

private theorem firstRadius_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun a ↦ firstParentCayleyRadius (oneNodeNormalizedScale (d a)) i) U := by
  unfold firstParentCayleyRadius
  have h := oneNodeNormalizedScale_family_contDiff hd
  by_cases hi : oneNodeEndVertex i = 0
  · simpa only [hi, ite_true] using (contDiffOn_const.mul (contDiffOn_const (c := twoInputTriangleEndRadius (oneNodeEndMark i))) :
      ContDiffOn ℝ ∞ (fun _ : A ↦ 1 * twoInputTriangleEndRadius (oneNodeEndMark i)) U)
  · simpa only [hi, ite_false] using h.mul (contDiffOn_const (c := twoInputTriangleEndRadius (oneNodeEndMark i)))

private theorem secondLinearScale_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) :
    ContDiffOn ℝ ∞ (fun a ↦ secondInputDilationLinear (secondInputRecoveredParameter (d a))) U := by
  have h := secondInputRecoveredParameter_family_contDiff hd
  unfold secondInputDilationLinear
  exact (contDiffOn_const.mul h).div_const _

private theorem secondLinearScale_pos (e : NormalizedDomain 3) :
    0 < secondInputDilationLinear (secondInputRecoveredParameter e) := by
  rw [secondInputDilationLinear_recovered]
  exact div_pos (sub_pos.mpr (oneNodeNormalizedScale_lt_one e)) (oneNodeNormalizedScale_pos e)

private theorem secondRadius_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun a ↦ secondParentCayleyRadius (secondInputDilationLinear (secondInputRecoveredParameter (d a))) i) U := by
  unfold secondParentCayleyRadius
  have h := secondLinearScale_family_contDiff hd
  have hn (a : A) (_ : a ∈ U) : 1 + secondInputDilationLinear (secondInputRecoveredParameter (d a)) ≠ 0 := by
    linarith [secondLinearScale_pos (d a)]
  have hN : ContDiffOn ℝ ∞
      (fun a : A ↦ if secondInputEndVertex i = 0 then 1 else secondInputDilationLinear (secondInputRecoveredParameter (d a))) U := by
    by_cases hi : secondInputEndVertex i = 0
    · simpa only [hi, ite_true] using (contDiffOn_const (c := (1 : ℝ)))
    · simpa only [hi, ite_false] using h
  exact (hN.mul contDiffOn_const).div (contDiffOn_const.add h) hn

private theorem firstRetreat_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun a ↦ firstRetreat (d a) i) U := by
  have hw := (polygonIntervalTransition_contDiff (1 / 4) (7 / 24)).contDiffOn.comp
    (oneNodeNormalizedScale_family_contDiff hd) (mapsTo_univ _ _)
  exact hw.mul (radiusRetreat_contDiffOn _ (firstRadius_family_contDiff hd i)
    (quadrilateralCayleyRadius_family_contDiff hd _ i)
    (fun a _ ↦ firstParentCayleyRadius_pos (oneNodeNormalizedScale_pos (d a)) i)
    (fun a _ ↦ cayleyRadius_pos (d a) quadrilateralBaselineScale_pos i))

private theorem secondRetreat_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun a ↦ secondRetreat (d a) i) U := by
  have hw := (polygonIntervalTransition_contDiff (1 / 32) secondRetreatEnd).contDiffOn.comp
    (secondInputRecoveredParameter_family_contDiff hd) (mapsTo_univ _ _)
  exact hw.mul (radiusRetreat_contDiffOn _ (secondRadius_family_contDiff hd i)
    (quadrilateralCayleyRadius_family_contDiff hd _ i)
    (fun a _ ↦ secondParentCayleyRadius_pos (secondLinearScale_pos (d a)) i)
    (fun a _ ↦ cayleyRadius_pos (d a) quadrilateralBaselineScale_pos i))

variable (P : O → O → StripData form) (Z : Fin 4 → O)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

private theorem firstChart_smooth (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U)
    (h : ∀ a ∈ U, oneNodeNormalizedScale (d a) < 1 / 3) (i : Fin 4) :
    ContDiffOn ℝ ∞
      (fun p : A × (ℝ × ℝ) ↦ ((twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  have hS := shortenedRadius_contDiffOn (decide (i = 0)) (firstRadius_family_contDiff hd i)
    (firstRetreat_family_contDiff hd i)
  refine (centeredStrip_family_contDiffOn (quadrilateralCayleyCenter_family_contDiff hd i) hS
    (fun a _ ↦ shortenedRadius_pos _ (firstParentCayleyRadius_pos (oneNodeNormalizedScale_pos (d a)) i) _) _).congr ?_
  intro p hp
  unfold twoInputBlendedNormalizedPolygonData
  rw [dite_eq_left (h p.1 hp.1)]
  exact firstBlended_chart_formula P Z J hJ _ _ i hp.2

private theorem secondChart_smooth (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U)
    (h : ∀ a ∈ U, secondInputRecoveredParameter (d a) < secondInputOuterParameter) (i : Fin 4) :
    ContDiffOn ℝ ∞
      (fun p : A × (ℝ × ℝ) ↦ ((twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  have hS := shortenedRadius_contDiffOn (decide (i = 0)) (secondRadius_family_contDiff hd i)
    (secondRetreat_family_contDiff hd i)
  refine (centeredStrip_family_contDiffOn (quadrilateralCayleyCenter_family_contDiff hd i) hS
    (fun a _ ↦ shortenedRadius_pos _ (secondParentCayleyRadius_pos (secondLinearScale_pos (d a)) i) _) _).congr ?_
  intro p hp
  have h₁ : ¬ oneNodeNormalizedScale (d p.1) < 1 / 3 :=
    fun h₁ ↦ quadrilateralOuterSewingIntervals_disjoint _ h₁ (h p.1 hp.1)
  unfold twoInputBlendedNormalizedPolygonData
  rw [dite_eq_right h₁, dite_eq_left (h p.1 hp.1)]
  exact secondBlended_chart_formula P Z J hJ _ _ i hp.2

private theorem middleForm_eq (e : NormalizedDomain 3)
    (h₁ : 5 / 16 ≤ oneNodeNormalizedScale e)
    (h₂ : secondBlendEnd ≤ secondInputRecoveredParameter e) (z v : ℂ) (x : M) :
    (twoInputBlendedNormalizedPolygonData P Z J hJ e).hamiltonianForm z x v =
      (baseline P Z J hJ e).hamiltonianForm z x v := by
  unfold twoInputBlendedNormalizedPolygonData
  by_cases h₁' : oneNodeNormalizedScale e < 1 / 3
  · rw [dite_eq_left h₁']
    unfold firstBlended
    rw [interpolateShortenedPolygonData_form]
    have hW : firstWeight e = 1 := polygonIntervalTransition_one (by norm_num) h₁
    simp [hW]
  · rw [dite_eq_right h₁']
    by_cases h₂' : secondInputRecoveredParameter e < secondInputOuterParameter
    · rw [dite_eq_left h₂']
      unfold secondBlended
      rw [interpolateShortenedPolygonData_form]
      have hW : secondWeight e = 1 := polygonIntervalTransition_one secondBlend_end_gt_retreat h₂
      simp [hW]
    · rw [dite_eq_right h₂']

private theorem middleChart_eq (e : NormalizedDomain 3)
    (h₁ : 5 / 16 ≤ oneNodeNormalizedScale e)
    (h₂ : secondBlendEnd ≤ secondInputRecoveredParameter e) (i : Fin 4)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    ((twoInputBlendedNormalizedPolygonData P Z J hJ e).endChart i).toFun q =
      ((baseline P Z J hJ e).endChart i).toFun q := by
  unfold twoInputBlendedNormalizedPolygonData
  by_cases h₁' : oneNodeNormalizedScale e < 1 / 3
  · rw [dite_eq_left h₁']
    exact firstBlended_chart_baseline P Z J hJ e h₁' ((by norm_num : (7 / 24 : ℝ) ≤ 5 / 16).trans h₁) i hq
  · rw [dite_eq_right h₁']
    by_cases h₂' : secondInputRecoveredParameter e < secondInputOuterParameter
    · rw [dite_eq_left h₂']
      exact secondBlended_chart_baseline P Z J hJ e h₂' (secondBlend_end_gt_retreat.le.trans h₂) i hq
    · rw [dite_eq_right h₂']

private theorem firstForm_smooth (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U)
    (h : ∀ a ∈ U, oneNodeNormalizedScale (d a) < 1 / 3) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).hamiltonianForm p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let S : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface}
  have hw : ContDiffOn ℝ ∞ (fun a ↦ firstWeight (d a)) U := by
    unfold firstWeight
    exact (polygonIntervalTransition_contDiff (7 / 24) (5 / 16)).contDiffOn.comp
      (oneNodeNormalizedScale_family_contDiff hd) (mapsTo_univ _ _)
  have hw' : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p : A × ℂ × M ↦ firstWeight (d p.1)) S :=
    hw.contMDiffOn.comp contMDiffOn_fst (fun _ hp ↦ hp.1)
  have hf := firstFamilyForm_smooth P Z J hJ hU hd h v
  have hb := quadrilateralBaselinePolygonData_family_smooth hU hd quadrilateralBaselineScale_pos
    quadrilateralBaselineScale_le_one (pathStripData P Z) J hJ v
  refine ((((contMDiffOn_const (c := (1 : ℝ))).sub hw').mul hf).add (hw'.mul hb)).congr ?_
  intro p hp
  unfold twoInputBlendedNormalizedPolygonData
  rw [dite_eq_left (h p.1 hp.1), firstBlended, interpolateShortenedPolygonData_form, firstRaw, changeDomain_form,
    firstFamilyForm_eq P Z J hJ _ _ hp.2 v p.2.2]
  rfl

private theorem secondForm_smooth (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U)
    (h : ∀ a ∈ U, secondInputRecoveredParameter (d a) < secondInputOuterParameter) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).hamiltonianForm p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let S : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface}
  have hw : ContDiffOn ℝ ∞ (fun a ↦ secondWeight (d a)) U := by
    unfold secondWeight
    exact (polygonIntervalTransition_contDiff secondRetreatEnd secondBlendEnd).contDiffOn.comp
      (secondInputRecoveredParameter_family_contDiff hd) (mapsTo_univ _ _)
  have hw' : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p : A × ℂ × M ↦ secondWeight (d p.1)) S :=
    hw.contMDiffOn.comp contMDiffOn_fst (fun _ hp ↦ hp.1)
  have hf := secondFamilyForm_smooth P Z J hJ hU hd h v
  have hb := quadrilateralBaselinePolygonData_family_smooth hU hd quadrilateralBaselineScale_pos
    quadrilateralBaselineScale_le_one (pathStripData P Z) J hJ v
  refine ((((contMDiffOn_const (c := (1 : ℝ))).sub hw').mul hf).add (hw'.mul hb)).congr ?_
  intro p hp
  have h₁ : ¬ oneNodeNormalizedScale (d p.1) < 1 / 3 :=
    fun h₁ ↦ quadrilateralOuterSewingIntervals_disjoint _ h₁ (h p.1 hp.1)
  unfold twoInputBlendedNormalizedPolygonData
  rw [dite_eq_right h₁, dite_eq_left (h p.1 hp.1), secondBlended, interpolateShortenedPolygonData_form, secondRaw,
    changeDomain_form]
  have he := secondFamilyForm_eq P Z J hJ (d p.1) (h p.1 hp.1) hp.2 v p.2.2
  dsimp only at he
  rw [he]
  rfl

private def firstWindow (d : A → NormalizedDomain 3) (U : Set A) : Set A :=
  {a | a ∈ U ∧ oneNodeNormalizedScale (d a) < 1 / 3}

private def secondWindow (d : A → NormalizedDomain 3) (U : Set A) : Set A :=
  {a | a ∈ U ∧ secondInputRecoveredParameter (d a) < secondInputOuterParameter}

private def middleWindow (d : A → NormalizedDomain 3) (U : Set A) : Set A :=
  {a | a ∈ U ∧ 5 / 16 < oneNodeNormalizedScale (d a) ∧ secondBlendEnd < secondInputRecoveredParameter (d a)}

private theorem firstWindow_open (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) :
    IsOpen (firstWindow d U) :=
  (oneNodeNormalizedScale_family_contDiff hd).continuousOn.isOpen_inter_preimage hU isOpen_Iio

private theorem secondWindow_open (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) :
    IsOpen (secondWindow d U) :=
  (secondInputRecoveredParameter_family_contDiff hd).continuousOn.isOpen_inter_preimage hU isOpen_Iio

private theorem middleWindow_open (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) :
    IsOpen (middleWindow d U) := by
  have h₁ := (oneNodeNormalizedScale_family_contDiff hd).continuousOn.isOpen_inter_preimage hU
    (isOpen_Ioi (a := (5 / 16 : ℝ)))
  have h₂ := (secondInputRecoveredParameter_family_contDiff hd).continuousOn.isOpen_inter_preimage hU
    (isOpen_Ioi (a := secondBlendEnd))
  convert h₁.inter h₂ using 1
  ext a
  change (a ∈ U ∧ 5 / 16 < oneNodeNormalizedScale (d a) ∧ secondBlendEnd < secondInputRecoveredParameter (d a)) ↔
    (a ∈ U ∧ 5 / 16 < oneNodeNormalizedScale (d a)) ∧
      (a ∈ U ∧ secondBlendEnd < secondInputRecoveredParameter (d a))
  tauto

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
private theorem normalizedWindows_cover {a : A} (ha : a ∈ U) :
    a ∈ firstWindow d U ∨ a ∈ secondWindow d U ∨ a ∈ middleWindow d U := by
  by_cases h₁ : oneNodeNormalizedScale (d a) < 1 / 3
  · exact Or.inl ⟨ha, h₁⟩
  · by_cases h₂ : secondInputRecoveredParameter (d a) < secondInputOuterParameter
    · exact Or.inr (Or.inl ⟨ha, h₂⟩)
    · exact Or.inr (Or.inr ⟨ha, (by norm_num : (5 / 16 : ℝ) < 1 / 3).trans_le (le_of_not_gt h₁),
        secondBlend_end_lt_outer.trans_le (le_of_not_gt h₂)⟩)

/-- The actual Hamiltonian coefficients of the interpolated normalized family are jointly smooth. -/
theorem twoInputBlendedNormalizedPolygonData_form_family_smooth (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).hamiltonianForm p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let T (V : Set A) : Set (A × ℂ × M) := {p | p.1 ∈ V ∧ p.2.1 ∈ (d p.1).val.surface}
  let F (p : A × ℂ × M) := (twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).hamiltonianForm p.2.1 p.2.2 v
  have h₁ := firstForm_smooth P Z J hJ (firstWindow_open hU hd) (hd.mono (fun a ha ↦ ha.1))
    (fun a ha ↦ ha.2) v
  have h₂ := secondForm_smooth P Z J hJ (secondWindow_open hU hd) (hd.mono (fun a ha ↦ ha.1))
    (fun a ha ↦ ha.2) v
  have h₀ : ContMDiffOn Q 𝓘(ℝ) ∞ F (T (middleWindow d U)) := by
    have hb := quadrilateralBaselinePolygonData_family_smooth (middleWindow_open hU hd)
      (hd.mono (fun a ha ↦ ha.1)) quadrilateralBaselineScale_pos quadrilateralBaselineScale_le_one
      (pathStripData P Z) J hJ v
    apply hb.congr
    intro p hp
    exact middleForm_eq P Z J hJ (d p.1) hp.1.2.1.le hp.1.2.2.le p.2.1 v p.2.2
  intro p hp
  have hLocal {V : Set A} (hV : IsOpen V) (hVU : V ⊆ U) (hpV : p.1 ∈ V)
      (h : ContMDiffOn Q 𝓘(ℝ) ∞ F (T V)) :
      ContMDiffWithinAt Q 𝓘(ℝ) ∞ F (T U) p := by
    have hN := (hV.preimage (continuous_fst : Continuous (Prod.fst : A × ℂ × M → A))).mem_nhds hpV
    apply (contMDiffWithinAt_inter hN).1
    have he : T U ∩ Prod.fst ⁻¹' V = T V := by
      ext q
      exact ⟨fun hq ↦ ⟨hq.2, hq.1.2⟩, fun hq ↦ ⟨⟨hVU hq.1, hq.2⟩, hq.1⟩⟩
    rw [he]
    exact h p ⟨hpV, hp.2⟩
  rcases normalizedWindows_cover (d := d) hp.1 with hp₁ | hp₂ | hp₀
  · exact hLocal (firstWindow_open hU hd) (fun a ha ↦ ha.1) hp₁ h₁
  · exact hLocal (secondWindow_open hU hd) (fun a ha ↦ ha.1) hp₂ h₂
  · exact hLocal (middleWindow_open hU hd) (fun a ha ↦ ha.1) hp₀ h₀

/-- The selected actual end coordinates vary jointly smoothly on the whole closed half-strip. -/
theorem twoInputBlendedNormalizedPolygonData_end_family_smooth (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).val.angle 2) U) (i : Fin 4) :
    ContDiffOn ℝ ∞
      (fun p : A × (ℝ × ℝ) ↦ ((twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  let T := endHalfStrip (decide (i = 0))
  let F (p : A × (ℝ × ℝ)) := ((twoInputBlendedNormalizedPolygonData P Z J hJ (d p.1)).endChart i).toFun p.2
  have h₁ := firstChart_smooth P Z J hJ (U := firstWindow d U)
    (hd.mono (fun a ha ↦ ha.1)) (fun a ha ↦ ha.2) i
  have h₂ := secondChart_smooth P Z J hJ (U := secondWindow d U)
    (hd.mono (fun a ha ↦ ha.1)) (fun a ha ↦ ha.2) i
  have h₀ : ContDiffOn ℝ ∞ F (middleWindow d U ×ˢ T) := by
    apply (quadrilateralBaselineEndChart_family_smooth (U := middleWindow d U) (hd.mono (fun a ha ↦ ha.1))
      quadrilateralBaselineScale_pos quadrilateralBaselineScale_le_one i).congr
    intro p hp
    have he := middleChart_eq P Z J hJ (d p.1) hp.1.2.1.le hp.1.2.2.le i hp.2
    unfold baseline at he
    rwa [quadrilateralBaselinePolygonData_endChart] at he
  intro p hp
  have hLocal {V : Set A} (hV : IsOpen V) (hVU : V ⊆ U) (hpV : p.1 ∈ V)
      (h : ContDiffOn ℝ ∞ F (V ×ˢ T)) : ContDiffWithinAt ℝ ∞ F (U ×ˢ T) p := by
    have hN := (hV.preimage (continuous_fst : Continuous (Prod.fst : A × (ℝ × ℝ) → A))).mem_nhds hpV
    apply (contDiffWithinAt_inter hN).1
    have he : (U ×ˢ T) ∩ Prod.fst ⁻¹' V = V ×ˢ T := by
      ext q
      exact ⟨fun hq ↦ ⟨hq.2, hq.1.2⟩, fun hq ↦ ⟨⟨hVU hq.1, hq.2⟩, hq.1⟩⟩
    rw [he]
    exact h p ⟨hpV, hp.2⟩
  rcases normalizedWindows_cover (d := d) hp.1 with hp₁ | hp₂ | hp₀
  · exact hLocal (firstWindow_open hU hd) (fun a ha ↦ ha.1) hp₁ h₁
  · exact hLocal (secondWindow_open hU hd) (fun a ha ↦ ha.1) hp₂ h₂
  · exact hLocal (middleWindow_open hU hd) (fun a ha ↦ ha.1) hp₀ h₀

variable {L : O → Set M}

/-- The same literal two-sewing geometry, with the checked smooth quadrilateral completion. -/
def smoothTwoInputFloerGeometry
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2) : FloerGeometry (form := form) L :=
  twoInputFloerGeometry P J hJ degree (fun X d ↦ twoInputBlendedNormalizedPolygonData P X J hJ d)

@[simp] theorem smoothTwoInputFloerGeometry_quadrilateral
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2) (e : NormalizedDomain 3) :
    (smoothTwoInputFloerGeometry P J hJ degree).polygonData 3 Z e.val =
      twoInputBlendedNormalizedPolygonData P Z J hJ e := by
  unfold smoothTwoInputFloerGeometry twoInputFloerGeometry twoInputPolygonFamily
  change twoInputQuadrilateralPolygonData P Z J hJ (twoInputBlendedNormalizedPolygonData P Z J hJ) e.val = _
  rw [twoInputQuadrilateralPolygonData_normalized, twoInputNormalizedPolygonData_blended]

/-- The quadrilateral data have the literal jointly smooth coefficient and chart fields
on the global moving-angle chart. -/
theorem smoothTwoInputFloerGeometry_quadrilateral_joint
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2) :
    let G := smoothTwoInputFloerGeometry P J hJ degree
    let D := normalizedQuadrilateralAt
    let S : Set (ℝ × ℂ × M) := {p | p.1 ∈ quadrilateralAngleInterval ∧ p.2.1 ∈ (D p.1).val.surface}
    (∀ v : ℂ, ContMDiffOn ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : ℝ × ℂ × M ↦ (G.polygonData 3 Z (D p.1).val).hamiltonianForm p.2.1 p.2.2 v) S) ∧
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ ((G.polygonData 3 Z (D p.1).val).endChart i).toFun p.2)
      (quadrilateralAngleInterval ×ˢ endHalfStrip (decide (i = 0)))) := by
  dsimp only
  simp only [smoothTwoInputFloerGeometry_quadrilateral]
  have hU : IsOpen quadrilateralAngleInterval := isOpen_quadrilateralAngleInterval
  have hD : ContDiffOn ℝ ∞ (fun a ↦ (normalizedQuadrilateralAt a).val.angle 2) quadrilateralAngleInterval :=
    contDiffOn_id.congr (fun _ ha ↦ normalizedQuadrilateralAt_movingAngle ha)
  exact ⟨twoInputBlendedNormalizedPolygonData_form_family_smooth P Z J hJ hU hD,
    twoInputBlendedNormalizedPolygonData_end_family_smooth P Z J hJ hU hD⟩

end JainFirst.NativeInterface.V2
