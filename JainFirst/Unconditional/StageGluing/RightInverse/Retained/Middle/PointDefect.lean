module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Interfaces
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Pointwise
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients

/-!
# Middle comparison (package C2), part 8: the symbol defect at one point of the middle patch

`middle_defect_le`: at an interior point `z` of the middle patch of a restored preglue `B`, where
the three symbols have their pointwise formulas (true almost everywhere) and the straightened core
is close to the middle chord, the defect of the restored smooth-weight symbol against the neck
symbol, transported by `H = K⁻¹`, is bounded by

`Bc ‖J_ψ(w z) - J_ψ(0)‖ + Bc (‖Dw‖ BA) + Bc³ (1 + BA) ‖Dw‖ Bc`,

`w = ψ ∘ (straightened core)`. The readback of the zeroth-order coefficient is the hypothesis
`ZerothReadbackWithResidual` (package C1), applied on the open middle patch.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripChartZerothOrder
  stripWeightLogDerivative)
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz (frameClass)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The symbol defect at one point of the middle patch.** -/
theorem middle_defect_le {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hC : ZerothReadbackWithResidual G φ)
    {a₀ : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a₀ F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (N : NeckChart P s middle)
    (hH : (P.data s).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    {η₀ Bc Λ BA ρA ρr : ℝ} (hBc : 0 ≤ Bc) (hBA : 0 ≤ BA)
    (hRaw : ∀ p : Dart E → Fin 3 → ℝ, ‖p - rawPoint (middle.val chordStart)‖ ≤ η₀ →
      p ∈ rawChartDomain N.chart ∧ ‖fderiv ℝ (rawChart N.chart) p‖ ≤ Bc)
    (hClass : ∀ q ∈ frameClass (E := E) Λ, ‖q.1.1.2.1 - rawPoint (middle.val chordStart)‖ ≤ η₀ →
      ((q.1.1, q.2), (0 : Dart E → EuclideanSpace ℝ (Fin 2))) ∈ chartFamilyDomain G φ N.chart ∧
      ‖fiberDerivative (chartFamily G φ N.chart) ((q.1.1, q.2), 0)‖ ≤ Bc ∧
      ‖fderiv ℝ (fiberDerivative (chartFamily G φ N.chart)) ((q.1.1, q.2), 0)‖ ≤ Bc ∧
      (fiberDerivative (chartFamily G φ N.chart) ((q.1.1, q.2), 0)).IsInvertible ∧
      ‖(fiberDerivative (chartFamily G φ N.chart) ((q.1.1, q.2), 0)).inverse‖ ≤ Bc)
    (hAbd : ∀ y ∈ closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) ρA,
      ‖(potentialProductStructure (Dart E)).chartPushforward N.chart.toOpenPartialHomeomorph y‖ ≤
        BA ∧
      ‖fderiv ℝ ((potentialProductStructure (Dart E)).chartPushforward
        N.chart.toOpenPartialHomeomorph) y‖ ≤ BA)
    {Wr : Set (ℝ × (Dart E → UnitSphere))} (hWr : IsOpen Wr)
    (hRound : ∀ p ∈ Wr, (P.data s).complexStructure.tangentEndomorphism p =
      (potentialProductStructure (Dart E)).toEndomorphism p.2)
    (hρrW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) ρr,
      (t, chordFlowChartTube (I := sphereProductModel (Dart E)) (P.data s) N.chart (t, y)) ∈ Wr)
    (hbg : ∀ z ∈ Floer.closedStrip, ‖B.coefficientSection.background z‖ ≤ Λ)
    (hsrc : ∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
      ‖rawCore B.construction B.auxiliaryAxes z - rawPoint (middle.val chordStart)‖ ≤ η₀)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (hzP : |z.1| < 7 * R / 16)
    (hwA : ‖N.chart (stripMap ((FullPhysicalPreglue.core G (B.construction.physical G φ P)).straightened
      B.auxiliaryAxes) z)‖ ≤ ρA)
    (hwr : ‖N.chart (stripMap ((FullPhysicalPreglue.core G (B.construction.physical G φ P)).straightened
      B.auxiliaryAxes) z)‖ ≤ ρr)
    (hAR : ∀ j, stripSmoothWeightSpliceSymbol (spliceCoefficient B) δ z j =
      spliceCoefficient B z j - stripWeightLogDerivative δ z.1 • j.1)
    (hSC : ∀ j, spliceCoefficient B z j = j.2.1 +
      mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
        (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure
        (B.coefficientSection.background z, 0) j.2.2 +
      fderiv ℝ (fun x ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ B.auxiliaryAxes
        (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure
        (B.coefficientSection.background z, x)) 0 j.1)
    (hA0 : ∀ j, N.symbol δ z j = j.2.1 + N.model.principal 0 j.2.2 -
      stripWeightLogDerivative δ z.1 • j.1) :
    ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient B) δ z).comp
        (stripFibreJetField (fun z' ↦ (mixedStageCompatibleCoreRotationChartField G B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport N.chart z').inverse)
          z) -
      ((mixedStageCompatibleCoreRotationChartField G B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport N.chart z).inverse).comp
        (N.symbol δ z)‖ ≤
      Bc * ‖(potentialProductStructure (Dart E)).chartPushforward N.chart.toOpenPartialHomeomorph
          (N.chart (stripMap ((FullPhysicalPreglue.core G
            (B.construction.physical G φ P)).straightened B.auxiliaryAxes) z)) -
        (potentialProductStructure (Dart E)).chartPushforward N.chart.toOpenPartialHomeomorph 0‖ +
      Bc * (‖fderiv ℝ (fun z' ↦ N.chart (stripMap ((FullPhysicalPreglue.core G
          (B.construction.physical G φ P)).straightened B.auxiliaryAxes) z')) z‖ * BA) +
      Bc ^ 2 * Bc * ((1 + BA) * ‖fderiv ℝ (fun z' ↦ N.chart (stripMap ((FullPhysicalPreglue.core G
          (B.construction.physical G φ P)).straightened B.auxiliaryAxes) z')) z‖) * Bc := by
  -- notation
  set a := B.auxiliaryAxes with ha
  set U := FullPhysicalPreglue.core G (B.construction.physical G φ P) with hU
  set T := B.transport with hT
  set C := B.coefficientSection with hCdef
  set ψ := N.chart with hψdef
  set Kf := mixedStageCompatibleCoreRotationChartField G a U T ψ with hKf
  set Afn := (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph
    with hAfn
  set wf := fun z' ↦ ψ (stripMap (U.straightened a) z') with hwf
  have hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hzS : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hRaw' : ∀ p : Dart E → Fin 3 → ℝ, ‖p - rawPoint (middle.val chordStart)‖ ≤ η₀ →
      p ∈ rawChartDomain ψ := fun p hp ↦ (hRaw p hp).1
  have hsrcS : ∀ w ∈ Floer.closedStrip, |w.1| < 7 * R / 16 →
      stripMap (U.straightened a) w ∈ ψ.source := fun w hw hwP ↦
    mem_source_of_close ψ hRaw' _ (hsrc w hw hwP)
  have hψz := hsrcS z hzS hzP
  obtain ⟨hinv, -, hHb, -, -, hcorrB⟩ :=
    transition_bounds G φ ψ hBc hClass a U T hH C hz (hbg z hzS) (hsrc z hzS hzP) hψz
  -- the open patch and the readback
  let patch : Set (ℝ × ℝ) := {z' | |z'.1| < 7 * R / 16}
  have hUo : IsOpen patch := isOpen_lt continuous_fst.abs continuous_const
  have hUs : ∀ w ∈ patch ∩ Floer.openStrip, stripMap (U.straightened a) w ∈ ψ.source :=
    fun w hw ↦ hsrcS w (Ioo_subset_Icc_self hw.2) hw.1
  have hzt : z.2 ∈ Icc (0 : ℝ) 1 := hzS
  have hWz : (z.2, C.tube.tube (z, 0)) ∈ Wr := by
    rw [tube_zero_eq_chordFlowChartTube G φ a U T hH C ψ hzS hψz]
    exact hρrW z.2 hzt _ (mem_closedBall_zero_iff.2 hwr)
  let Φ := (C.tube.undoHamiltonian (P.data s) hω).coordinateTube ψ
  let corr := (fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip
    (spatialChartCRResidual Φ Afn (1, 0) (0, 1) z 0)
  have hC1 : fderiv ℝ (fun x ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ a U
      (P.data s).complexStructure (C.background z, x)) 0 =
      (Kf z).inverse.comp (stripFibreCRCorrection Kf (stripEndChartPrincipal
        (potentialProductStructure (Dart E)) ψ (stripMap (U.straightened a))) 0
        (stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ
          (stripMap (U.straightened a))) z) + corr :=
    hC a U T hH C.tube C.compactTube_eq ψ hUo hUs hWr hRound ⟨hzP, hz⟩ hWz
      (C.background_eq z hzS)
  -- principal part, intertwining, inverse
  have hGp := centrePrincipal_eq_model G φ a U T C hzS (hRound _ hWz)
  have hint : ∀ x, stripEndChartPrincipal (potentialProductStructure (Dart E)) ψ
      (stripMap (U.straightened a)) z (Kf z x) =
      Kf z (StripProductTransport.modelStructure (u := U.straightened a) x) :=
    fun x ↦ mixedStageCompatibleCoreRotationChartField_intertwines G a U T ψ hψz x
  have hInv := mixedStageCompatibleCoreRotationChartField_inverse G a U T ψ hψz
  have hkh : ∀ x, Kf z ((Kf z).inverse x) = x := fun x ↦ hInv.2 x
  have hhk : ∀ x, (Kf z).inverse (Kf z x) = x := fun x ↦ hInv.1 x
  have hKs := (mixedStageCompatibleCoreRotationChartField_smooth G a U T ψ (U := patch)
    (fun w hw ↦ hsrcS w hw.2 hw.1)).1
  have hKd : DifferentiableAt ℝ Kf z :=
    (hKs.contDiffAt (inter_mem (hUo.mem_nhds hzP) (closedStrip_mem_nhds_of_open hz))).differentiableAt
      (by simp)
  have hhs := hKd.fderiv_clm_inverse hinv (1, 0)
  have hht := hKd.fderiv_clm_inverse hinv (0, 1)
  -- the pointwise defect
  have hJ0 : N.model.principal 0 = Afn 0 := N.principal_eq.symm
  have key : ∀ j, ((stripSmoothWeightSpliceSymbol (spliceCoefficient B) δ z).comp
        (stripFibreJetField (fun z' ↦ (Kf z').inverse) z) - ((Kf z).inverse).comp
        (N.symbol δ z)) j =
      (Kf z).inverse (stripEndChartPrincipal (potentialProductStructure (Dart E)) ψ
          (stripMap (U.straightened a)) z j.2.2 - N.model.principal 0 j.2.2) +
        (Kf z).inverse (stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ
          (stripMap (U.straightened a)) z j.1) + corr ((Kf z).inverse j.1) := by
    intro j
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hAR, hSC, hA0, stripFibreJetField_apply, hGp, hC1]
    simp only [stripFibreCRCorrection, Pi.zero_apply]
    exact middleDefect_eq (Kf z).inverse (Kf z)
      (StripProductTransport.modelStructure (u := U.straightened a))
      (stripEndChartPrincipal (potentialProductStructure (Dart E)) ψ (stripMap (U.straightened a)) z)
      (N.model.principal 0)
      (stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ (stripMap (U.straightened a)) z)
      corr (fderiv ℝ Kf z (1, 0)) (fderiv ℝ Kf z (0, 1))
      (fderiv ℝ (fun z' ↦ (Kf z').inverse) z (1, 0)) (fderiv ℝ (fun z' ↦ (Kf z').inverse) z (0, 1))
      (stripWeightLogDerivative δ z.1) hkh hhk hint hhs hht j
  -- the norms
  have hwz : wf z ∈ closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) ρA :=
    mem_closedBall_zero_iff.2 hwA
  have hgermΦ : (fun w ↦ Φ (w, 0)) =ᶠ[𝓝 z] wf := by
    filter_upwards [closedStrip_mem_nhds_of_open hz] with w hw
    show (C.tube.undoHamiltonian (P.data s) hω).coordinateTube ψ (w, 0) =
      ψ (stripMap (U.straightened a) w)
    rw [coordinateTube_undoHamiltonian_eq_chartFamily G φ a U T hH C.tube C.compactTube_eq ψ hw 0,
      chartFamily_actual_zero]
  have hΦ0 : Φ (z, 0) = wf z := by
    show (C.tube.undoHamiltonian (P.data s) hω).coordinateTube ψ (z, 0) =
      ψ (stripMap (U.straightened a) z)
    rw [coordinateTube_undoHamiltonian_eq_chartFamily G φ a U T hH C.tube C.compactTube_eq ψ hzS 0,
      chartFamily_actual_zero]
  have hbase : chartBaseFDeriv Φ z 0 = fderiv ℝ wf z := hgermΦ.fderiv_eq
  have hr : ‖spatialChartCRResidual Φ Afn (1, 0) (0, 1) z 0‖ ≤ (1 + BA) * ‖fderiv ℝ wf z‖ := by
    change ‖chartBaseFDeriv Φ z 0 (1, 0) + Afn (Φ (z, 0)) (chartBaseFDeriv Φ z 0 (0, 1))‖ ≤ _
    rw [hbase, hΦ0]
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
    have e1 : ‖fderiv ℝ wf z (1, 0)‖ ≤ ‖fderiv ℝ wf z‖ :=
      ((fderiv ℝ wf z).le_opNorm _).trans (by rw [h10, mul_one])
    have e2 : ‖fderiv ℝ wf z (0, 1)‖ ≤ ‖fderiv ℝ wf z‖ :=
      ((fderiv ℝ wf z).le_opNorm _).trans (by rw [h01, mul_one])
    have e3 : ‖Afn (wf z) (fderiv ℝ wf z (0, 1))‖ ≤ BA * ‖fderiv ℝ wf z‖ :=
      ((Afn (wf z)).le_opNorm _).trans (mul_le_mul (hAbd _ hwz).1 e2 (norm_nonneg _) hBA)
    calc _ ≤ ‖fderiv ℝ wf z (1, 0)‖ + ‖Afn (wf z) (fderiv ℝ wf z (0, 1))‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith [norm_nonneg (fderiv ℝ wf z)]
  have hcorr : ‖corr‖ ≤ Bc ^ 2 * Bc * ((1 + BA) * ‖fderiv ℝ wf z‖) := by
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul hcorrB hr (norm_nonneg _) (mul_nonneg (pow_nonneg hBc 2) hBc)
  have hSc : ‖stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ
      (stripMap (U.straightened a)) z‖ ≤ ‖fderiv ℝ wf z‖ * BA := by
    change ‖(ContinuousLinearMap.apply ℝ (Dart E → EuclideanSpace ℝ (Fin 2))
      (fderivWithin ℝ wf Floer.closedStrip z (0, 1))).comp (fderiv ℝ Afn (wf z))‖ ≤ _
    rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_open hz)]
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hBA) fun x ↦ ?_
    change ‖fderiv ℝ Afn (wf z) x (fderiv ℝ wf z (0, 1))‖ ≤ _
    calc ‖fderiv ℝ Afn (wf z) x (fderiv ℝ wf z (0, 1))‖
        ≤ ‖fderiv ℝ Afn (wf z) x‖ * ‖fderiv ℝ wf z (0, 1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (BA * ‖x‖) * ‖fderiv ℝ wf z‖ := by
          gcongr
          · exact ((fderiv ℝ Afn (wf z)).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hAbd _ hwz).2 (norm_nonneg _))
          · exact ((fderiv ℝ wf z).le_opNorm _).trans (by rw [h01, mul_one])
      _ = _ := by ring
  have hJc : stripEndChartPrincipal (potentialProductStructure (Dart E)) ψ
      (stripMap (U.straightened a)) z = Afn (ψ (stripMap (U.straightened a) z)) := rfl
  have hnn : 0 ≤ Bc * ‖Afn (ψ (stripMap (U.straightened a) z)) - Afn 0‖ +
      Bc * (‖fderiv ℝ wf z‖ * BA) +
      Bc ^ 2 * Bc * ((1 + BA) * ‖fderiv ℝ wf z‖) * Bc :=
    add_nonneg (add_nonneg (mul_nonneg hBc (norm_nonneg _))
      (mul_nonneg hBc (mul_nonneg (norm_nonneg _) hBA)))
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hBc 2) hBc)
        (mul_nonneg (by linarith) (norm_nonneg _))) hBc)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun j ↦ ?_
  rw [key j]
  refine (norm_middleDefect_le _ _ _ _ _ j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [hJc, hJ0]
  have h1 : ‖(Kf z).inverse‖ * ‖Afn (ψ (stripMap (U.straightened a) z)) - Afn 0‖ ≤
      Bc * ‖Afn (ψ (stripMap (U.straightened a) z)) - Afn 0‖ :=
    mul_le_mul_of_nonneg_right hHb (norm_nonneg _)
  have h2 : ‖(Kf z).inverse‖ * ‖stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ
      (stripMap (U.straightened a)) z‖ ≤ Bc * (‖fderiv ℝ wf z‖ * BA) :=
    mul_le_mul hHb hSc (norm_nonneg _) hBc
  have h3 : ‖corr‖ * ‖(Kf z).inverse‖ ≤ Bc ^ 2 * Bc * ((1 + BA) * ‖fderiv ℝ wf z‖) * Bc :=
    mul_le_mul hcorr hHb (norm_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hBc 2) hBc)
      (mul_nonneg (by linarith) (norm_nonneg _)))
  linarith

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
