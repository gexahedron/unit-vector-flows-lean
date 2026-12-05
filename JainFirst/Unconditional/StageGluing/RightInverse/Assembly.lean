module

public import JainFirst.Unconditional.StageGluing.RightInverse.Interfaces

/-!
# Assembly of `uniform-right-inverse--proper-stage` from its package statements

* `spliceDerivative_hasFDerivAt`: `spliceDerivative B` is the Fréchet derivative at `0` of the
  restored completed equation `B.coefficientSection.equation B.offset`, which is by definition the
  section map of `B.nativeChart` (`RestoredPreglue.nativeChart`, `CoefficientSection.chart`)
  (statement check).
* `spliceDerivative_eq`, `spliceCoefficient_ds`: the splice derivative is the native jet operator of
  `spliceCoefficient B`, whose `∂ₛ` slot is the identity.
* `uniformRightInverse_of_models`: for one broken pair, `ModelInverses` and `SplicedComparison` give
  the action, through the fixed-weight three-piece engine
  `exists_uniform_fixedWeight_nativeSplice_rightInverse`.
* `uniformRightInverseProperStage_of_packages`: the action from `ModelInversesAll` and
  `SplicedComparisonAll`.
* `withError_of_action`: the consumer form from the action and `RestoredErrorForEvery`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Statement check.** The splice derivative is the derivative at the centre of the restored
completed equation of `B` (by definition the section map of `B.nativeChart`). -/
theorem spliceDerivative_hasFDerivAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    HasFDerivAt (B.coefficientSection.equation B.offset) (spliceDerivative B) 0 :=
  B.coefficientSection.equation_hasFDerivAt_zero B.offset

/-- The splice derivative is the native jet operator of its coefficient symbol. -/
theorem spliceDerivative_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    spliceDerivative B = stripJetOperator δ (restoredPlanes B) 4 (spliceCoefficient B) :=
  B.coefficientSection.tube.spatialLinearization_eq_centreJetOperator _ _ _ _ _ _ _

/-- The `∂ₛ` slot of the splice coefficient is the identity. -/
theorem spliceCoefficient_ds {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
      spliceCoefficient B z (0, w, 0) = w := by
  have h := B.coefficientSection.tube.spatialCentreJetCoefficient_ae B.coefficientSection.background
    B.coefficientSection.domain B.coefficientSection.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure)
    B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth
    B.coefficientSection.background_mem
  filter_upwards [h] with z hz w
  exact (hz (0, w, 0)).trans (by simp)

/-- A right inverse transported along equal planes and equal symbols. -/
theorem exists_rightInverse_congr {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {δ M : ℝ} {X Y : Bool → ℝ → Submodule ℝ E₀} (hXY : X = Y)
    {A A' : Lp (E₀ × E₀ × E₀ →L[ℝ] E₀) ∞ (volume.restrict Floer.openStrip)} (hA : A = A')
    (T : StripLp (E := E₀) 4 →L[ℝ] StripW1p δ X 4)
    (hT : (stripJetOperator δ X 4 A).comp T = ContinuousLinearMap.id ℝ _) (hn : ‖T‖ ≤ M) :
    ∃ T' : StripLp (E := E₀) 4 →L[ℝ] StripW1p δ Y 4,
      (stripJetOperator δ Y 4 A').comp T' = ContinuousLinearMap.id ℝ _ ∧ ‖T'‖ ≤ M := by
  subst hXY
  subst hA
  exact ⟨T, hT, hn⟩

/-- **One broken pair.** The local-model inverses and the spliced comparison give a uniformly
bounded right inverse of the splice derivative of the spliced restored preglues. -/
theorem uniformRightInverse_of_models {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    (M : SpliceModels G φ P u v δ) (hs : s ≠ ∅)
    (hI : ModelInverses M hs) (hC : SplicedComparison M hs) :
    ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ B : RestoredPreglue G φ P u v R δ, HasRightInverseLE B K := by
  classical
  obtain ⟨B₀, B₁, R₁, Bfam, hB₀, hB₁, hLoc⟩ := hC
  choose I hI using hI
  let Q : ℝ → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := fun R ↦
    if h : R₁ ≤ R then restoredPlanes (Bfam R h) else fun _ _ ↦ ⊤
  let A : ℝ → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) := fun R ↦
    if h : R₁ ≤ R then spliceCoefficient (Bfam R h) else constantStripJetSymbol 0
  have hQ (R : ℝ) (h : R₁ ≤ R) : Q R = restoredPlanes (Bfam R h) := dite_eq_left h
  have hAR (R : ℝ) (h : R₁ ≤ R) : A R = spliceCoefficient (Bfam R h) := dite_eq_left h
  have hA : ∀ R, ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ∀ w : Dart E → EuclideanSpace ℝ (Fin 2), A R z (0, w, 0) = w := by
    intro R
    by_cases h : R₁ ≤ R
    · rw [hAR R h]
      exact spliceCoefficient_ds (Bfam R h)
    · have hA0 : A R = constantStripJetSymbol 0 := dite_eq_right h
      rw [hA0]
      filter_upwards [constantStripJetSymbol_ae
        (0 : (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))]
        with z hz w
      rw [hz]
      simp
  obtain ⟨K, hK, hInv⟩ := exists_uniform_fixedWeight_nativeSplice_rightInverse 4 δ
    (modelPlanes M hs) Q (fun R ↦ ![R, 0, -R]) A (modelSymbols M hs) I hI hA B₀ B₁ hB₀ hB₁ (by
      intro ε hε
      filter_upwards [hLoc ε hε, eventually_ge_atTop R₁] with R hR h
      rw [hQ R h, hAR R h]
      exact hR h)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hInv, eventually_ge_atTop R₁] with R hR h
  obtain ⟨T, hT, hTn⟩ := hR
  obtain ⟨T', hT', hT'n⟩ := exists_rightInverse_congr (hQ R h) (hAR R h) T hT hTn
  refine ⟨Bfam R h, T', ?_, hT'n⟩
  rw [spliceDerivative_eq]
  exact hT'

/-- **Assembly.** The action from the two package statements. -/
theorem uniformRightInverseProperStage_of_packages {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hD : ModelInversesAll G φ) (hC : SplicedComparisonAll G φ) :
    UniformRightInverseProperStage G φ := by
  intro a εL F aL P δ hw hreg s hs input middle output u v
  obtain ⟨M, hM⟩ := hC P hw s hs input middle output u v
  exact uniformRightInverse_of_models M hs (hD P hw hreg s hs input middle output u v M) hM

/-- **Consumer form.** The action and the bridging statement give one restored preglue with both
the error bound and the bounded right inverse. -/
theorem withError_of_action {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hU : UniformRightInverseProperStage G φ) (hE : RestoredErrorForEvery G φ)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw) :
    StageUniformRightInverseWithError G φ P δ := by
  intro s hs input middle output
  obtain ⟨κ, hκ, hErr⟩ := hE P hw s hs input middle output
  refine ⟨κ, hκ, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hEv⟩ := hErr u v
  obtain ⟨M, hM, hInv⟩ := hU P hw hreg s hs input middle output u v
  refine ⟨K, hK, M, hM, ?_⟩
  filter_upwards [hEv, hInv] with R hR hB
  obtain ⟨B, hB⟩ := hB
  exact ⟨B, hR B, hB⟩

end JainFirst.Unconditional.StageGluing.RightInverse
