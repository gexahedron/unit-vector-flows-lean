module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Interfaces

/-!
# Assembly of the uniform right inverse on the retained framed family

* `exists_neckChart_invertible`: the second clause of `HeightChordAdmissible` (inside `StageWeight`)
  at the middle chord is a `NeckChart` whose constant model is invertible at the weight `δ`.
* `NeckChart.exists_rightInverse`: the neck model with the complete smooth weight transition then
  has a right inverse at weight zero (`stationary_smoothWeightSplice_isInvertible`).
* `exists_retainedRightInverse_of_patches`: three model right inverses and three
  `PatchComparison`s give the uniform bound for the retained family itself, through the three-piece
  cut-off (`exists_threeStripFibreMaps`, `norm_threeStripSource_cutoff_symbol_defect`) and the
  fixed-weight engine (`exists_uniform_fixedWeight_nativeSplice_rightInverse`), as in
  `RightInverse.splicedComparison_of_frameData` and `RightInverse.uniformRightInverse_of_models`,
  but with arbitrary model planes and symbols and with the family fixed to `W.restored`.
* `retainedUniformRightInverse_of_packages`: the action from the packages X, D, B, C2.
* `retainedUniformRightInverse_of_readback`: the same with C2 in its intended form
  `ZerothReadbackWithResidual → MiddleComparison` and C1.
* `uniformRightInverseProperStage_of_retained`: the action implies the survey's weaker ∃-form.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Native.Slice.Block (stripFibreJetField stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The neck model -/

/-- The weight supplies a neck chart at the middle chord of every stage `s ≠ ∅` whose constant
model is invertible at `δ` (second clause of `HeightChordAdmissible` for the middle chord). -/
theorem exists_neckChart_invertible {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) (middle output : mixedStageChord G (P.data s) s) :
    ∃ N : NeckChart P s middle,
      (stripConstantPrincipal (N.model.principal 0) δ N.model.planes 4).IsInvertible := by
  have hH := heightStage_of_chord G φ P hs middle
  obtain ⟨-, ⟨ψ, hψ, c, h0, hl, hu, hc, hinv⟩, -⟩ := (hw.2.1 s hH middle output).1.1
  exact ⟨⟨ψ, c, hψ, h0, hl, hu, hc⟩, hinv δ (abs_of_pos hw.1).le⟩

/-- The neck model has a right inverse at weight zero when its constant model is invertible at
the weight `δ`. -/
theorem NeckChart.exists_rightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {middle : mixedStageChord G (P.data s) s} (N : NeckChart P s middle) {δ : ℝ}
    (hinv : (stripConstantPrincipal (N.model.principal 0) δ N.model.planes 4).IsInvertible) :
    ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
        StripW1p 0 N.model.planes 4,
      (stripJetOperator 0 N.model.planes 4 (N.symbol δ)).comp I = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨e, he⟩ := stationary_smoothWeightSplice_isInvertible
    (fun side ↦ if side = true then N.model.upperPlane else N.model.lowerPlane) 4
    (N.model.principal 0) δ hinv
  refine ⟨e.symm.toContinuousLinearMap, ContinuousLinearMap.ext fun y ↦ ?_⟩
  have h2 := congrArg (fun f ↦ f (e.symm y)) he
  exact h2.symm.trans (e.apply_symm_apply y)

/-! ## Generic engine on the retained family -/

/-- **Cut-off step on the retained family.** Three patch comparisons give, for every `ε > 0` and
every long neck, cut-off fibre maps between the shifted model planes and the restored planes,
forming a partition of the identity, with bounds fixed before `ε`, and symbol defects `≤ ε`. -/
theorem exists_cutoffComparison_of_patches {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v)
    (X : Fin 3 → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (A : Fin 3 → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip))
    (C : ∀ i, PatchComparison W (X i) (A i) i) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
      ∃ (b : ∀ i : Fin 3, StripFibreMap
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i))
          (restoredPlanes (W.restored R hR)))
        (c : ∀ i : Fin 3, StripFibreMap (restoredPlanes (W.restored R hR))
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i))),
        (∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
          ∑ i, (b i).toFun z ((c i).toFun z w) = w) ∧
        (∀ i, ‖(b i).sourceMap 0 4‖ ≤ B₀ ∧ ‖(c i).targetMap 4‖ ≤ B₁) ∧
        ∀ i, ∀ᵐ z ∂(volume.restrict Floer.openStrip),
          ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hR)) δ z).comp
              (stripFibreJetField (b i).toFun z) -
            ((b i).toFun z).comp (A i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε := by
  -- uniform bounds over the three patches
  let m₀ := ∑ j, (C j).bound₀
  let m₁ := ∑ j, (C j).bound₁
  let m₂ := ∑ j, (C j).bound₂
  let m₃ := ∑ j, (C j).bound₃
  have h₀ : ∀ i, (C i).bound₀ ≤ m₀ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₀) (fun j _ ↦ (C j).bound₀_nonneg)
      (Finset.mem_univ i)
  have h₁ : ∀ i, (C i).bound₁ ≤ m₁ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₁) (fun j _ ↦ (C j).bound₁_nonneg)
      (Finset.mem_univ i)
  have h₂ : ∀ i, (C i).bound₂ ≤ m₂ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₂) (fun j _ ↦ (C j).bound₂_nonneg)
      (Finset.mem_univ i)
  have h₃ : ∀ i, (C i).bound₃ ≤ m₃ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₃) (fun j _ ↦ (C j).bound₃_nonneg)
      (Finset.mem_univ i)
  have hm₀ : 0 ≤ m₀ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₀_nonneg)
  have hm₁ : 0 ≤ m₁ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₁_nonneg)
  have hm₂ : 0 ≤ m₂ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₂_nonneg)
  have hm₃ : 0 ≤ m₃ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₃_nonneg)
  -- the three eventual clauses at once
  have hEv : ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R, ∀ i : Fin 3,
      ContDiffOn ℝ ∞ ((C i).toWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
      ContDiffOn ℝ ∞ ((C i).fromWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
      (∀ s,
        ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).toWhole R (s, 0))
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) false s)
          (restoredPlanes (W.restored R hR) false s)) ∧
        ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).toWhole R (s, 1))
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) true s)
          (restoredPlanes (W.restored R hR) true s))) ∧
      (∀ s,
        ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).fromWhole R (s, 0))
          (restoredPlanes (W.restored R hR) false s)
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) false s)) ∧
        ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).fromWhole R (s, 1))
          (restoredPlanes (W.restored R hR) true s)
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) true s))) ∧
      (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip, ∀ x,
        (C i).toWhole R z ((C i).fromWhole R z x) = x) ∧
      (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
        ‖(C i).toWhole R z‖ ≤ (C i).bound₀ ∧ ‖fderiv ℝ ((C i).toWhole R) z‖ ≤ (C i).bound₁ ∧
          ‖(C i).fromWhole R z‖ ≤ (C i).bound₂ ∧
          ‖fderiv ℝ ((C i).fromWhole R) z‖ ≤ (C i).bound₃) := by
    filter_upwards [(C 0).eventually, (C 1).eventually, (C 2).eventually] with R e₀ e₁ e₂ hR i
    fin_cases i
    · exact e₀ hR
    · exact e₁ hR
    · exact e₂ hR
  have hDef : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R, ∀ i : Fin 3,
      ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R i →
        ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hR)) δ z).comp
            (stripFibreJetField ((C i).toWhole R) z) -
          ((C i).toWhole R z).comp (A i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε := by
    intro ε hε
    filter_upwards [(C 0).defect ε hε, (C 1).defect ε hε, (C 2).defect ε hε] with R e₀ e₁ e₂ hR i
    fin_cases i
    · exact e₀ hR
    · exact e₁ hR
    · exact e₂ hR
  let K := 64 * JainFirst.StripGluing.cutoffDerivativeBound
  have hK : 0 ≤ K := mul_nonneg (by norm_num) JainFirst.StripGluing.cutoffDerivativeBound_nonneg
  refine ⟨m₀ + m₁ + K * m₀, m₂, add_nonneg (add_nonneg hm₀ hm₁) (mul_nonneg hK hm₀), hm₂, ?_⟩
  intro ε hε
  let T₀ := max (16 : ℝ) (2 * K * m₀ / ε)
  filter_upwards [eventually_ge_atTop T₀, hEv, hDef (ε / 2) (half_pos hε)]
    with R hR hData hComp hRs
  have hD := hData hRs
  have h16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith
  have hSmall : (K / R) * m₀ ≤ ε / 2 := by
    have h := (le_max_right (16 : ℝ) (2 * K * m₀ / ε)).trans hR
    have h' := (div_le_iff₀ hε).1 h
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hR₀).2 (by nlinarith only [h'])
  obtain ⟨b, c, hb, _, hPart, hB⟩ := exists_threeStripFibreMaps (by linarith : 1 ≤ R)
    (fun i ↦ shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i))
    (restoredPlanes (W.restored R hRs)) (spatialSpliceFramePatch R)
    (isOpen_spatialSpliceFramePatch R)
    (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀)
    (fun i ↦ (C i).toWhole R) (fun i ↦ (C i).fromWhole R)
    (fun i ↦ (hD i).1) (fun i ↦ (hD i).2.1) (fun i ↦ (hD i).2.2.1) (fun i ↦ (hD i).2.2.2.1)
    (fun i ↦ (hD i).2.2.2.2.1) hm₀ hm₁ hm₂ hm₃
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).1.trans (h₀ i))
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).2.1.trans (h₁ i))
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).2.2.1.trans (h₂ i))
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).2.2.2.trans (h₃ i)) 4
  have hA' : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
      stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hRs)) δ z (0, w, 0) = w := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (spliceCoefficient (W.restored R hRs)) δ,
      spliceCoefficient_ds (W.restored R hRs)] with z hz ha w
    rw [hz, ha, smul_zero, sub_zero]
  refine ⟨b, c, hPart, hB, fun i ↦ ?_⟩
  apply (norm_threeStripSource_cutoff_symbol_defect hR₀ i (b i) (spatialSpliceFramePatch R i)
    (isOpen_spatialSpliceFramePatch R i) ((C i).toWhole R) (hb i)
    (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀ i) (hD i).1
    (stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hRs)) δ) (A i)
    ((![R, 0, -R] : Fin 3 → ℝ) i) (half_pos hε).le hm₀
    (fun z hz ↦ ((hD i).2.2.2.2.2 z hz).1.trans (h₀ i)) hA' (hComp hRs i)).mono
  intro z hz
  dsimp only [K] at hSmall
  exact hz.trans (by linarith only [hSmall])

/-- **Engine on the retained family.** Three model right inverses at weight zero and three patch
comparisons give a bound `M`, fixed before the neck length, for right inverses of the splice
derivatives of the retained restored preglues themselves. -/
theorem exists_retainedRightInverse_of_patches {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v)
    (X : Fin 3 → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (A : Fin 3 → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip))
    (hI : ∀ i, ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p 0 (X i) 4,
      (stripJetOperator 0 (X i) 4 (A i)).comp I = ContinuousLinearMap.id ℝ _)
    (C : ∀ i, PatchComparison W (X i) (A i) i) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
      HasRightInverseLE (W.restored R hR) M := by
  classical
  obtain ⟨B₀, B₁, hB₀, hB₁, hLoc⟩ := exists_cutoffComparison_of_patches W X A C
  choose I hI using hI
  let R₁ := W.frames.start
  let Q : ℝ → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := fun R ↦
    if h : R₁ ≤ R then restoredPlanes (W.restored R h) else fun _ _ ↦ ⊤
  let A' : ℝ → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) := fun R ↦
    if h : R₁ ≤ R then spliceCoefficient (W.restored R h) else constantStripJetSymbol 0
  have hQ (R : ℝ) (h : R₁ ≤ R) : Q R = restoredPlanes (W.restored R h) := dite_eq_left h
  have hAR (R : ℝ) (h : R₁ ≤ R) : A' R = spliceCoefficient (W.restored R h) := dite_eq_left h
  have hA : ∀ R, ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ∀ w : Dart E → EuclideanSpace ℝ (Fin 2), A' R z (0, w, 0) = w := by
    intro R
    by_cases h : R₁ ≤ R
    · rw [hAR R h]
      exact spliceCoefficient_ds (W.restored R h)
    · have hA0 : A' R = constantStripJetSymbol 0 := dite_eq_right h
      rw [hA0]
      filter_upwards [constantStripJetSymbol_ae
        (0 : (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))]
        with z hz w
      rw [hz]
      simp
  obtain ⟨K, hK, hInv⟩ := exists_uniform_fixedWeight_nativeSplice_rightInverse 4 δ
    X Q (fun R ↦ ![R, 0, -R]) A' A I hI hA B₀ B₁ hB₀ hB₁ (by
      intro ε hε
      filter_upwards [hLoc ε hε, eventually_ge_atTop R₁] with R hR h
      rw [hQ R h, hAR R h]
      exact hR h)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hInv] with R hR h
  obtain ⟨T, hT, hTn⟩ := hR
  obtain ⟨T', hT', hT'n⟩ := exists_rightInverse_congr (hQ R h) (hAR R h) T hT hTn
  refine ⟨T', ?_, hT'n⟩
  rw [spliceDerivative_eq]
  exact hT'

/-- Three patch comparisons, one per patch, as one family indexed by the patch. -/
def PatchComparison.triple {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {W : RetainedFrames G φ hw u v}
    (X : Fin 3 → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (A : Fin 3 → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip))
    (C₀ : PatchComparison W (X 0) (A 0) 0) (C₁ : PatchComparison W (X 1) (A 1) 1)
    (C₂ : PatchComparison W (X 2) (A 2) 2) : ∀ i, PatchComparison W (X i) (A i) i :=
  Fin.cases (motive := fun i ↦ PatchComparison W (X i) (A i) i) C₀
    (Fin.cases (motive := fun j : Fin 2 ↦ PatchComparison W (X j.succ) (A j.succ) j.succ) C₁
      (Fin.cases (motive := fun k : Fin 1 ↦
          PatchComparison W (X k.succ.succ) (A k.succ.succ) k.succ.succ) C₂
        (fun l ↦ l.elim0)))

/-! ## The action from the packages -/

/-- **Assembly.** Packages X (exterior models), D (their directional inverses), B (exterior
comparison) and C2 (middle comparison) give the action on the retained family. The neck model and
its inverse come from `StageWeight` (`exists_neckChart_invertible`). -/
theorem retainedUniformRightInverse_of_packages {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hX : ExteriorModelsExist G φ) (hD : ExteriorModelInverses G φ)
    (hB : ExteriorComparison G φ) (hC : MiddleComparison G φ) :
    RetainedUniformRightInverse G φ := by
  intro a εL F aL P δ hw hreg s hs input middle output u v
  obtain ⟨Mo⟩ := hX P hw s hs input middle output u v
  obtain ⟨N, hN⟩ := exists_neckChart_invertible P hw hs middle output
  obtain ⟨hIl, hIr⟩ := hD P hw hreg s hs input middle output u v Mo
  obtain ⟨⟨Cl⟩, ⟨Cr⟩⟩ := hB P hw s input middle output u v Mo
  obtain ⟨Cm⟩ := hC P hw s hs input middle output u v N
  let X : Fin 3 → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    ![Mo.left.planes, N.model.planes, Mo.right.planes]
  let A : Fin 3 → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
    ![Mo.leftSymbol, N.symbol δ, Mo.rightSymbol]
  have hI : ∀ i, ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p 0 (X i) 4, (stripJetOperator 0 (X i) 4 (A i)).comp I = ContinuousLinearMap.id ℝ _ := by
    intro i
    fin_cases i
    · exact hIl
    · exact N.exists_rightInverse hN
    · exact hIr
  exact exists_retainedRightInverse_of_patches (retainedFrames G φ hw u v) X A hI
    (PatchComparison.triple X A Cl Cm Cr)

/-- **Assembly with C2 in its intended form.** C1 and the implication C1 ⇒ C2 suffice for C2. -/
theorem retainedUniformRightInverse_of_readback {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hX : ExteriorModelsExist G φ) (hD : ExteriorModelInverses G φ)
    (hB : ExteriorComparison G φ) (hC₁ : ZerothReadbackWithResidual G φ)
    (hC₂ : ZerothReadbackWithResidual G φ → MiddleComparison G φ) :
    RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse_of_packages G φ hX hD hB (hC₂ hC₁)

/-- The action on the retained family implies the survey's weaker form with `∃ B`. -/
theorem uniformRightInverseProperStage_of_retained {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (h : RetainedUniformRightInverse G φ) : UniformRightInverseProperStage G φ := by
  intro a εL F aL P δ hw hreg s hs input middle output u v
  obtain ⟨M, hM, hEv⟩ := h P hw hreg s hs input middle output u v
  refine ⟨M, hM, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (retainedFrames G φ hw u v).frames.start] with R hR h
  exact ⟨_, hR h⟩

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
