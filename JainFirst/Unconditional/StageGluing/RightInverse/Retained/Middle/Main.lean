module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.PointDefect

/-!
# Package C2: the middle comparison of the retained family

`middleComparison_of_readback : ZerothReadbackWithResidual G φ → MiddleComparison G φ`.

For every member with its weight, stage `s ≠ ∅`, broken pair and neck chart `N` at the middle chord,
the neck model (planes `N.model.planes`, symbol `N.symbol δ`) is compared with the retained family
`retainedFrames G φ hw u v` on the patch `|s| < 7R/16` by `toWhole R = K_R⁻¹`, `fromWhole R = K_R`,
`K_R` the rotation chart transition of the retained restored core in its retained transport for
`N.chart` (`mixedStageCompatibleCoreRotationChartField`):

* smoothness, planes and inverse: `mixedStageCompatibleCoreRotationChartField_smooth`,
  `chartField_maps_planes`, `mixedStageCompatibleCoreRotationChartField_inverse`, on the patch, where
  the straightened core is in the chart source (`eventually_rawCore_small`);
* bounds fixed before the neck length: `exists_middleBounds` (compactness of the frame class) with
  the jet bound `W.frames.bound`, through `transition_bounds`;
* defect: `middle_defect_le` (the readback hypothesis `ZerothReadbackWithResidual`, the
  intertwining, the derivative of `K⁻¹`), and the `C¹`-smallness of `w = ψ ∘ core` on the patch
  (`eventually_rawCore_small`, `chart_core_bounds`), continuity of the chart structure at `0`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Native.Slice.Block (stripFibreJetField stripWeightLogDerivative)
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The middle comparison for one pair and one neck chart.** -/
theorem nonempty_middlePatchComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hC : ZerothReadbackWithResidual G φ)
    {a₀ : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a₀ F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (N : NeckChart P s middle) :
    Nonempty (PatchComparison (retainedFrames G φ hw u v) N.model.planes (N.symbol δ) 1) := by
  classical
  set W := retainedFrames G φ hw u v with hWdef
  have hsH := heightStage_of_chord G φ P hs middle
  have h0T : (0 : Dart E → EuclideanSpace ℝ (Fin 2)) ∈ N.chart.target :=
    N.center_zero ▸ N.chart.map_source N.center_mem
  -- constants fixed before the neck length
  obtain ⟨η₀, hη₀, Bc, hBc, hRaw, hClass⟩ :=
    exists_middleBounds G φ N.chart N.center_mem W.frames.bound
  obtain ⟨Wr, hWr, hRound, ρr, hρr, -, hρrW⟩ :=
    exists_roundSet_chartBall P hsH middle N.chart N.center_mem N.center_zero
  obtain ⟨ρA, hρA, -, BA, hBA, hAbd, hAcont⟩ := exists_chartPushforward_bounds N.chart h0T
  set Λ := W.frames.bound with hΛdef
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (W.frames.jet_le W.frames.start le_rfl 0
    (show (0 : ℝ × ℝ) ∈ Floer.closedStrip from ⟨le_rfl, zero_le_one⟩))
  -- the retained data at each neck length
  have hax : ∀ (R : ℝ) (hR : W.frames.start ≤ R), (W.restored R hR).auxiliaryAxes = W.axes :=
    fun R hR ↦ (W.restored_framed R hR).1
  have hHR : ∀ (R : ℝ) (hR : W.frames.start ≤ R),
      (P.data s).hamiltonian = (mixedStageRoundData (W.restored R hR).auxiliaryAxes).hamiltonian :=
    fun R hR ↦ by rw [hax R hR]; exact W.hamiltonian_eq
  have hbgR : ∀ (R : ℝ) (hR : W.frames.start ≤ R), ∀ z ∈ Floer.closedStrip,
      ‖(W.restored R hR).coefficientSection.background z‖ ≤ Λ :=
    fun R hR ↦ (W.restored_framed R hR).2.2
  have hGood : ∀ η > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
      ∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
        ‖rawCore (W.restored R hR).construction (W.restored R hR).auxiliaryAxes z -
            rawPoint (middle.val chordStart)‖ ≤ η ∧
        (z ∈ Floer.openStrip →
          ‖fderiv ℝ (rawCore (W.restored R hR).construction (W.restored R hR).auxiliaryAxes) z‖ ≤
            η) := by
    intro η hη
    filter_upwards [eventually_rawCore_small G φ P hw hs input middle output u v W.axes
      W.hamiltonian_eq η hη] with R hR hRs
    rw [hax R hRs]
    exact hR _ (W.restored R hRs).construction
  -- the comparison maps
  let Kf : ∀ R : ℝ, W.frames.start ≤ R → ℝ × ℝ →
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) :=
    fun R hR ↦ mixedStageCompatibleCoreRotationChartField G (W.restored R hR).auxiliaryAxes
      (FullPhysicalPreglue.core G ((W.restored R hR).construction.physical G φ P))
      (W.restored R hR).transport N.chart
  let toW : ℝ → ℝ × ℝ →
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) :=
    fun R ↦ if h : W.frames.start ≤ R then fun z ↦ (Kf R h z).inverse else fun _ ↦ 0
  let fromW : ℝ → ℝ × ℝ →
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) :=
    fun R ↦ if h : W.frames.start ≤ R then Kf R h else fun _ ↦ 0
  have hTo : ∀ (R : ℝ) (hR : W.frames.start ≤ R), toW R = fun z ↦ (Kf R hR z).inverse :=
    fun R hR ↦ dite_eq_left hR
  have hFrom : ∀ (R : ℝ) (hR : W.frames.start ≤ R), fromW R = Kf R hR :=
    fun R hR ↦ dite_eq_left hR
  have hsrcOf : ∀ (R : ℝ) (hR : W.frames.start ≤ R),
      (∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
        ‖rawCore (W.restored R hR).construction (W.restored R hR).auxiliaryAxes z -
            rawPoint (middle.val chordStart)‖ ≤ η₀) →
      ∀ z ∈ spatialSpliceFramePatch R 1 ∩ Floer.closedStrip,
        stripMap ((FullPhysicalPreglue.core G ((W.restored R hR).construction.physical G φ P)).straightened
          (W.restored R hR).auxiliaryAxes) z ∈ N.chart.source :=
    fun R hR h z hz ↦ mem_source_of_close N.chart (fun p hp ↦ (hRaw p hp).1) _ (h z hz.2 hz.1)
  refine ⟨⟨toW, fromW, Bc, Bc ^ 2 * (Bc * (2 * Λ)), Bc, Bc * (2 * Λ), hBc,
    mul_nonneg (pow_nonneg hBc 2) (mul_nonneg hBc (mul_nonneg zero_le_two hΛ)), hBc,
    mul_nonneg hBc (mul_nonneg zero_le_two hΛ), ?_, ?_⟩⟩
  · -- the frame properties
    filter_upwards [hGood η₀ hη₀] with R hR hRs
    have hsrc := hsrcOf R hRs (fun z hz hzP ↦ (hR hRs z hz hzP).1)
    set B := W.restored R hRs with hBdef
    set a := B.auxiliaryAxes with hadef
    set U := FullPhysicalPreglue.core G (B.construction.physical G φ P) with hUdef
    set T := B.transport with hTdef
    have hsm := mixedStageCompatibleCoreRotationChartField_smooth G a U T N.chart hsrc
    have hupper : N.chart.toOpenPartialHomeomorph.IsImage
        (chordFlow (mixedStageRoundData a) 0 1 ⁻¹' edgeStage s) N.model.upperPlane := by
      rw [← mixedStageCompatibleCore_chordFlow_eq a (hHR R hRs)]
      exact N.upper_image
    rw [hTo R hRs, hFrom R hRs]
    refine ⟨hsm.2, hsm.1, fun s' ↦ ⟨fun hs' ↦ ?_, fun hs' ↦ ?_⟩,
      fun s' ↦ ⟨fun hs' ↦ ?_, fun hs' ↦ ?_⟩, fun z hz x ↦ ?_, fun z hz ↦ ?_⟩
    · exact (chartField_maps_planes G φ a U T N.chart N.lower_image hupper false s'
        (hsrc (s', 0) ⟨hs', ⟨le_rfl, zero_le_one⟩⟩)).2
    · exact (chartField_maps_planes G φ a U T N.chart N.lower_image hupper true s'
        (hsrc (s', 1) ⟨hs', ⟨zero_le_one, le_rfl⟩⟩)).2
    · exact (chartField_maps_planes G φ a U T N.chart N.lower_image hupper false s'
        (hsrc (s', 0) ⟨hs', ⟨le_rfl, zero_le_one⟩⟩)).1
    · exact (chartField_maps_planes G φ a U T N.chart N.lower_image hupper true s'
        (hsrc (s', 1) ⟨hs', ⟨zero_le_one, le_rfl⟩⟩)).1
    · exact (mixedStageCompatibleCoreRotationChartField_inverse G a U T N.chart (hsrc z hz)).1 x
    · have hzS : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
      obtain ⟨-, hKb, hHb, hDK, hDH, -⟩ := transition_bounds G φ N.chart hBc hClass a U T (hHR R hRs)
        B.coefficientSection hz.2 (hbgR R hRs z hzS) ((hR hRs) z hzS hz.1).1 (hsrc z ⟨hz.1, hzS⟩)
      exact ⟨hHb, hDH, hKb, hDK⟩
  · -- the defect
    intro ε hε
    have hK₂0 : 0 ≤ Bc * BA + Bc ^ 2 * Bc * (1 + BA) * Bc :=
      add_nonneg (mul_nonneg hBc hBA)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hBc 2) hBc) (by linarith)) hBc)
    have hε₁ : 0 < ε / (2 * (Bc + 1)) := div_pos hε (by linarith)
    obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.continuousAt_iff.1 hAcont _ hε₁
    have hε₂ : 0 < ε / (2 * (Bc * BA + Bc ^ 2 * Bc * (1 + BA) * Bc + 1)) :=
      div_pos hε (by linarith)
    set θ₀ := min (min ρA ρr) (min (ρ₁ / 2)
      (ε / (2 * (Bc * BA + Bc ^ 2 * Bc * (1 + BA) * Bc + 1)))) with hθ₀def
    have hθ₀ : 0 < θ₀ := lt_min (lt_min hρA hρr) (lt_min (half_pos hρ₁) hε₂)
    set η := min η₀ (θ₀ / (Bc + 1)) with hηdef
    have hη : 0 < η := lt_min hη₀ (div_pos hθ₀ (by linarith))
    have hηθ : Bc * η ≤ θ₀ := by
      calc Bc * η ≤ Bc * (θ₀ / (Bc + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hBc
        _ ≤ θ₀ := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
    filter_upwards [hGood η hη] with R hR hRs
    have hsm := hR hRs
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (spliceCoefficient (W.restored R hRs)) δ,
      (W.restored R hRs).coefficientSection.tube.spatialCentreJetCoefficient_ae
        (W.restored R hRs).coefficientSection.background
        (W.restored R hRs).coefficientSection.domain (W.restored R hRs).coefficientSection.domain_open
        _ _ (W.restored R hRs).coefficientSection.principal_smooth
        (W.restored R hRs).coefficientSection.residual_smooth
        (W.restored R hRs).coefficientSection.background_mem,
      stripSmoothWeightSpliceSymbol_ae (constantStripJetSymbol (N.model.principal 0)) δ,
      constantStripJetSymbol_ae (N.model.principal 0),
      ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet :
        MeasurableSet Floer.openStrip)] with z h1 h2 h3 h4 hzO hzP
    have hzP' : |z.1| < 7 * R / 16 := hzP
    have hzS : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hzO
    obtain ⟨hpc, hDp⟩ := hsm z hzS hzP'
    have hDp' := hDp hzO
    have hpc₀ := hpc.trans (min_le_left η₀ (θ₀ / (Bc + 1)))
    obtain ⟨hwv, hwd⟩ := chart_core_bounds N.chart N.center_zero hRaw
      ((FullPhysicalPreglue.core G ((W.restored R hRs).construction.physical G φ P)).straightened
        (W.restored R hRs).auxiliaryAxes)
      ((FullPhysicalPreglue.core G ((W.restored R hRs).construction.physical G φ P)).straightened_smooth
        (W.restored R hRs).auxiliaryAxes) hpc₀
    have hwθ := hwv.trans ((mul_le_mul_of_nonneg_left hpc hBc).trans hηθ)
    have hDw := (hwd hzO).trans ((mul_le_mul_of_nonneg_left hDp' hBc).trans hηθ)
    have hshift : z + ((![R, 0, -R] : Fin 3 → ℝ) 1, (0 : ℝ)) = z := by simp
    rw [hTo R hRs, hshift]
    have hA0 : ∀ j, N.symbol δ z j = j.2.1 + N.model.principal 0 j.2.2 -
        stripWeightLogDerivative δ z.1 • j.1 := by
      intro j
      change stripSmoothWeightSpliceSymbol (constantStripJetSymbol (N.model.principal 0)) δ z j = _
      rw [h3 j, h4 j]
    have hdef := middle_defect_le G φ hC (W.restored R hRs) N (hHR R hRs) hBc hBA hRaw hClass hAbd
      hWr hRound hρrW (hbgR R hRs)
      (fun z' hz' hz'P ↦ ((hsm z' hz' hz'P).1).trans (min_le_left η₀ (θ₀ / (Bc + 1)))) hzO hzP'
      (hwθ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hwθ.trans ((min_le_left _ _).trans (min_le_right _ _))) h1 h2 hA0
    refine hdef.trans ?_
    -- the arithmetic
    have hcl := hρ₁' (x := N.chart (stripMap ((FullPhysicalPreglue.core G
        ((W.restored R hRs).construction.physical G φ P)).straightened
        (W.restored R hRs).auxiliaryAxes) z)) (by
      rw [dist_zero_right]
      exact hwθ.trans_lt ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hρ₁))))
    rw [dist_eq_norm] at hcl
    have hDw' := hDw.trans ((min_le_right _ _).trans (min_le_right _ _))
    have e1 := mul_le_mul_of_nonneg_left hcl.le hBc
    have e1' : Bc * (ε / (2 * (Bc + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have e2 := mul_le_mul_of_nonneg_left hDw' hK₂0
    have e2' : (Bc * BA + Bc ^ 2 * Bc * (1 + BA) * Bc) *
        (ε / (2 * (Bc * BA + Bc ^ 2 * Bc * (1 + BA) * Bc + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    calc _ = Bc * ‖(potentialProductStructure (Dart E)).chartPushforward
            N.chart.toOpenPartialHomeomorph (N.chart (stripMap ((FullPhysicalPreglue.core G
              ((W.restored R hRs).construction.physical G φ P)).straightened
              (W.restored R hRs).auxiliaryAxes) z)) -
          (potentialProductStructure (Dart E)).chartPushforward
            N.chart.toOpenPartialHomeomorph 0‖ +
          (Bc * BA + Bc ^ 2 * Bc * (1 + BA) * Bc) *
            ‖fderiv ℝ (fun z' ↦ N.chart (stripMap ((FullPhysicalPreglue.core G
              ((W.restored R hRs).construction.physical G φ P)).straightened
              (W.restored R hRs).auxiliaryAxes) z')) z‖ := by ring
      _ ≤ ε / 2 + ε / 2 := add_le_add (e1.trans e1') (e2.trans e2')
      _ = ε := by ring

/-- **Package C2 (acceptance theorem).** The zeroth-order readback off a zero (package C1) gives the
middle comparison of the retained family, for every member, weight, stage `s ≠ ∅`, broken pair and
neck chart. -/
theorem middleComparison_of_readback {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ZerothReadbackWithResidual G φ → MiddleComparison G φ := by
  intro hC a₀ εL F aL P δ hw s hs input middle output u v N
  exact nonempty_middlePatchComparison G φ hC P hw hs input middle output u v N

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
