module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Main
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore
import all JainFirst.Analysis.RegionalReadoutJets

/-!
# Uniform fibre-reader derivative and actual residual correction decay

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The fixed smooth readout and compact retained feature set bound the fibre
derivative of its Gram output reader before any preglue frame or neck.
The actual ambient residual then bounds the literal reader-derivative
product coefficient. The final negative/positive statements derive its
exponential decay from the original endpoint-rate supplier and exact
collar; no reader bound or residual decay is assumed.

This controls one concrete finite-reader term. It does not assert that
all splice coefficient differences have been identified with that term,
and it does not replace the ordinary endpoint operator or its weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

variable {E Amb F H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance residualReaderFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance residualReaderJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

/-- The exact finite Gram output reader of the fixed preglue readout,
before the feature and coordinate are substituted. -/
def preglueOutputReader (A : FixedCoefficients incl F) (q : F × E) : Amb →L[ℝ] E :=
  cobordismFixedBoundary_smoothLeftInverse (fiberDerivative A.readout q)

set_option linter.unusedSectionVars false in
/-- The fibre derivative of the literal output reader is bounded uniformly
over the original fixed feature carrier. No frame or neck is chosen yet. -/
theorem exists_uniform_preglueOutputReader_fibre_deriv_bound
    (A : FixedCoefficients incl F) :
    ∃ B ≥ (0 : ℝ), ∀ f ∈ A.featureSet,
      DifferentiableAt ℝ (fun v : E ↦ preglueOutputReader A (f, v)) 0 ∧
        ‖fderiv ℝ (fun v : E ↦ preglueOutputReader A (f, v)) 0‖ ≤ B := by
  let V := fiberDerivative A.readout
  let U : Set (F × E) := {q | Injective (V q)}
  let K₀ : Set (F × E) := A.featureSet ×ˢ {(0 : E)}
  have hV : ContDiff ℝ ∞ V :=
    RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth
  have hU : IsOpen U :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := Amb)).preimage hV.continuous
  have hReader : ContDiffOn ℝ ∞ (preglueOutputReader A) U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV.contDiffOn (fun _ hq ↦ hq)
  have hK₀ : IsCompact K₀ := A.featureSet_compact.prod isCompact_singleton
  have hKU : K₀ ⊆ U := by
    rintro ⟨f, v⟩ ⟨hf, hv⟩
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    subst v
    exact A.readout_injective f hf
  obtain ⟨BD, hBD⟩ := hK₀.exists_bound_of_continuousOn
    ((hReader.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  refine ⟨max 0 BD, le_max_left _ _, fun f hf ↦ ?_⟩
  have hfK : (f, (0 : E)) ∈ K₀ := ⟨hf, rfl⟩
  have hfU : (f, (0 : E)) ∈ U := hKU hfK
  have hAt := ((hReader.differentiableOn (by simp)) _ hfU).differentiableAt
    (hU.mem_nhds hfU)
  have hArg : HasFDerivAt (fun v : E ↦ (f, v)) (ContinuousLinearMap.inr ℝ F E) 0 :=
    (hasFDerivAt_const f 0).prodMk (hasFDerivAt_id 0)
  have hDeriv : fderiv ℝ (fun v : E ↦ preglueOutputReader A (f, v)) 0 =
      (fderiv ℝ (preglueOutputReader A) (f, 0)).comp (ContinuousLinearMap.inr ℝ F E) :=
    (hAt.hasFDerivAt.comp 0 hArg).fderiv
  refine ⟨(hAt.hasFDerivAt.comp 0 hArg).differentiableAt, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _)
  intro v
  rw [hDeriv]
  change ‖fderiv ℝ (preglueOutputReader A) (f, 0) (0, v)‖ ≤ max 0 BD * ‖v‖
  have hb := ((fderiv ℝ (preglueOutputReader A) (f, 0)).le_opNorm (0, v)).trans
    (mul_le_mul_of_nonneg_right ((hBD _ hfK).trans (le_max_right 0 BD)) (norm_nonneg (0, v)))
  simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)] using hb

section FramedSection

variable {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

/-- The literal fibre-reader derivative applied to the actual ambient
residual at the unchanged preglue centre. This is an endomorphism on the
original fibre, not the full coefficient-difference operator. -/
def preglueReaderResidualCoefficient
    (A : FixedCoefficients incl F) {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (z : Point) : E →L[ℝ] E :=
  (fderiv ℝ (fun v : E ↦ preglueOutputReader A (stripMap W.features z, v)) 0).flip
    (show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)
      (continuationNativeResidual K centre z))


set_option linter.unusedSectionVars false in
/-- The ambient value in the reader product rule is the literal physical
centre residual. This follows from the original native zeroth coefficient
and the actual vertical readout/frame identity. -/
theorem preglue_zeroth_vertical_eq_ambientResidual
    (A : FixedCoefficients incl F) {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Point} (hz : z ∈ openStrip) :
    fiberDerivative A.readout (stripMap W.features z, 0) (A.zeroth (W.background z, 0)) =
      (show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)
        (continuationNativeResidual K centre z)) := by
  rw [W.zeroth_native z hz 0 (mem_ball_self A.radius_pos),
    W.tube.continuationZerothResidualInFrame_eq_framed_origin K hz, W.centre_map]
  exact readout_vertical_centre_frame W (Ioo_subset_Icc_self hz) _

/-- The bounded residual-reader coefficient occurs in the literal zeroth
coefficient derivative. The factorization is proved on the original fibre
ball using the actual Gram left inverse; no zero residual is assumed. -/
theorem preglue_zeroth_fderiv_eq_reader_plus_residual
    (A : FixedCoefficients incl F) {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Point} (hz : z ∈ openStrip) (j : E) :
    fderiv ℝ (fun v : E ↦ A.zeroth (W.background z, v)) 0 j =
      preglueOutputReader A (stripMap W.features z, 0)
        (fderiv ℝ (fun v : E ↦ fiberDerivative A.readout (stripMap W.features z, v)
          (A.zeroth (W.background z, v))) 0 j) +
      preglueReaderResidualCoefficient A W z j := by
  let f := stripMap W.features z
  let Z₀ := fun v : E ↦ A.zeroth (W.background z, v)
  let V₀ := fun v : E ↦ fiberDerivative A.readout (f, v)
  let R₀ := fun v : E ↦ preglueOutputReader A (f, v)
  let B₀ := fun v : E ↦ V₀ v (Z₀ v)
  let r : Amb := mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)
    (continuationNativeResidual K centre z)
  have hf : f ∈ A.featureSet := W.features_mem (stripParameter z.1, chordParameter z.2)
  have hq : (W.background z, (0 : E)) ∈ A.domain ×ˢ ball 0 A.radius :=
    ⟨A.backgroundSet_subset (W.background_mem z), mem_ball_self A.radius_pos⟩
  have hZbase := ((A.zeroth_smooth _ hq).contDiffAt
    ((A.domain_open.prod isOpen_ball).mem_nhds hq)).differentiableAt (by simp)
  have hArg : DifferentiableAt ℝ (fun v : E ↦ (W.background z, v)) 0 :=
    ((hasFDerivAt_const (W.background z) 0).prodMk (hasFDerivAt_id 0)).differentiableAt
  have hZ : DifferentiableAt ℝ Z₀ 0 := hZbase.comp 0 hArg
  have hV : DifferentiableAt ℝ V₀ 0 :=
    (((RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).comp
      ((contDiff_const (c := f)).prodMk contDiff_id)).differentiable (by simp)) 0
  have hB : DifferentiableAt ℝ B₀ 0 := hV.clm_apply hZ
  obtain ⟨Breader, hBreader, hReader⟩ := exists_uniform_preglueOutputReader_fibre_deriv_bound A
  have hR : DifferentiableAt ℝ R₀ 0 := (hReader f hf).1
  have hEq : Z₀ =ᶠ[𝓝 (0 : E)] fun v ↦ R₀ v (B₀ v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self A.radius_pos)] with v hv
    exact (cobordismFixedBoundary_smoothLeftInverse_left _
      (A.readout_injective_ball f hf v hv) (Z₀ v)).symm
  have hAmbient : B₀ 0 = r := preglue_zeroth_vertical_eq_ambientResidual A W hz
  have hDeriv := hEq.fderiv_eq.trans (hR.hasFDerivAt.clm_apply hB.hasFDerivAt).fderiv
  have hApply := DFunLike.congr_fun hDeriv j
  change fderiv ℝ Z₀ 0 j =
    R₀ 0 (fderiv ℝ B₀ 0 j) + fderiv ℝ R₀ 0 j r
  rw [← hAmbient]
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using hApply

/-- The reader-derivative correction is controlled by the literal ambient
residual, with one constant before every centre and admissible frame. -/
theorem exists_uniform_preglueReaderResidualCoefficient_bound
    (A : FixedCoefficients incl F) :
    ∃ B ≥ (0 : ℝ), ∀ (centre : C(Square, M))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (z : Point),
      ‖preglueReaderResidualCoefficient A W z‖ ≤ B *
        ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)
          (continuationNativeResidual K centre z))‖ := by
  obtain ⟨B, hB, hBound⟩ := exists_uniform_preglueOutputReader_fibre_deriv_bound A
  refine ⟨B, hB, fun centre W z ↦ ?_⟩
  let D := fderiv ℝ (fun v : E ↦ preglueOutputReader A (stripMap W.features z, v)) 0
  let r : Amb := mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)
    (continuationNativeResidual K centre z)
  have hD : ‖D‖ ≤ B :=
    (hBound _ (W.features_mem (stripParameter z.1, chordParameter z.2))).2
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg r))
  intro v
  change ‖D v r‖ ≤ (B * ‖r‖) * ‖v‖
  calc
    _ ≤ ‖D v‖ * ‖r‖ := (D v).le_opNorm r
    _ ≤ (B * ‖v‖) * ‖r‖ := mul_le_mul_of_nonneg_right
      ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v))) (norm_nonneg r)
    _ = _ := by ring

end FramedSection

section Breakings

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [I.Boundaryless]
  {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}


/-- The actual negative reader-residual coefficient decays exponentially
at a rate supplied by the original endpoint data. The bound precedes
every admissible neck and every proof of admissibility. -/
theorem negative_preglueReaderResidualCoefficient_exp_of_original_weight
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ openStrip,
        ‖preglueReaderResidualCoefficient T.coefficients (T.frames R hR) z‖ ≤
          B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := negative_matchedEndJets hRate hcol w u
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C incl x.property.2.2.1 u.toContinuation hrate hu
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C incl x.property.2.2.1 w hrate hw
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨Breader, hBreader, hReader⟩ :=
    exists_uniform_preglueReaderResidualCoefficient_bound
      (K := K) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := y.val) T.coefficients
  obtain ⟨M₀, hM₀, hphysical⟩ := exists_negative_ambient_residual_exp C w u incl
    T.preglue_at hrate (add_pos hBu hBw) hu' hw'
  refine ⟨rate, hrate, hgap, (Breader + 1) * M₀,
    mul_pos (by linarith) hM₀, ?_⟩
  filter_upwards [hphysical] with R hphysicalR
  intro hR z hz
  by_cases hwindow : |z.1 + R / 2| ≤ 1
  · have hp := hphysicalR z hz hwindow
    calc
      _ ≤ Breader *
          ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl
            (stripMap (negativeBreakingPreglue C w u R) z)
            (continuationNativeResidual K (negativeBreakingPreglue C w u R) z))‖ :=
        hReader (negativeBreakingPreglue C w u R) (T.frames R hR) z
      _ ≤ Breader * (M₀ * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left hp hBreader
      _ = (Breader * M₀) * Real.exp (-(rate * (R / 2))) := by ring
      _ ≤ ((Breader + 1) * M₀) * Real.exp (-(rate * (R / 2))) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · have hZero := (T.preglue_at.at_length R hR).off_splice z hz (lt_of_not_ge hwindow)
    simp only [preglueReaderResidualCoefficient, hZero, map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hM₀.le) (Real.exp_nonneg _)

/-- The actual positive reader-residual coefficient decays exponentially
at a rate supplied by the original endpoint data. The bound precedes
every admissible neck and every proof of admissibility. -/
theorem positive_preglueReaderResidualCoefficient_exp_of_original_weight
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ openStrip,
        ‖preglueReaderResidualCoefficient T.coefficients (T.frames R hR) z‖ ≤
          B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := positive_matchedEndJets hRate hcol w u
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C incl x.property.2.2.1 w hrate hw
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C incl x.property.2.2.1 u.toContinuation hrate hu
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨Breader, hBreader, hReader⟩ :=
    exists_uniform_preglueReaderResidualCoefficient_bound
      (K := K) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := y.val) (output := output) T.coefficients
  obtain ⟨M₀, hM₀, hphysical⟩ := exists_positive_ambient_residual_exp C w u incl
    T.preglue_at hrate (add_pos hBu hBw) hw' hu'
  refine ⟨rate, hrate, hgap, (Breader + 1) * M₀,
    mul_pos (by linarith) hM₀, ?_⟩
  filter_upwards [hphysical] with R hphysicalR
  intro hR z hz
  by_cases hwindow : |z.1 - R / 2| ≤ 1
  · have hp := hphysicalR z hz hwindow
    calc
      _ ≤ Breader *
          ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl
            (stripMap (positiveBreakingPreglue C w u R) z)
            (continuationNativeResidual K (positiveBreakingPreglue C w u R) z))‖ :=
        hReader (positiveBreakingPreglue C w u R) (T.frames R hR) z
      _ ≤ Breader * (M₀ * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left hp hBreader
      _ = (Breader * M₀) * Real.exp (-(rate * (R / 2))) := by ring
      _ ≤ ((Breader + 1) * M₀) * Real.exp (-(rate * (R / 2))) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · have hZero := (T.preglue_at.at_length R hR).off_splice z hz (lt_of_not_ge hwindow)
    simp only [preglueReaderResidualCoefficient, hZero, map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hM₀.le) (Real.exp_nonneg _)

end Breakings

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
