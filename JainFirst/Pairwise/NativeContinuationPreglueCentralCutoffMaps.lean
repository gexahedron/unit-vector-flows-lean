module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
public import JainFirst.Native.StripAnalysis.StripFibreCutoffUniform
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual central cutoff maps at the original represented continuation state

UNCOMPILED RESEARCH CANDIDATE. The exact-central support layout keeps
the entire central guard and weight in the literal region where the
original preglue equals the original continuation map. The chart C and
its represented x are unchanged, and no central coordinate recovery
is introduced. Both trace directions use the same named brane tangent
certificates. The complete source maps are instantiated at weight zero,
while the geometric charts and frame family retain their original delta.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Assemble the two actual completed maps after the local geometric and
analytic facts have been proved. The full source-map norm follows from
the actual three-slot stripFibreJetField, including frame derivatives. -/
private theorem centralCutoffPair_of_local_frames
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P Q : Bool → ℝ → Submodule ℝ X) (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (M N : (ℝ × ℝ) → X →L[ℝ] X)
    (hM : ContDiffOn ℝ ∞ M (O ∩ Floer.closedStrip))
    (hN : ContDiffOn ℝ ∞ N (O ∩ Floer.closedStrip))
    (hMP : ∀ s, ((s, 0) ∈ O → MapsTo (M (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ O → MapsTo (M (s, 1)) (P true s) (Q true s)))
    (hNP : ∀ s, ((s, 0) ∈ O → MapsTo (N (s, 0)) (Q false s) (P false s)) ∧
      ((s, 1) ∈ O → MapsTo (N (s, 1)) (Q true s) (P true s)))
    (g χ : (ℝ × ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ)
    (hgO : tsupport g ⊆ O) (hχO : tsupport χ ⊆ O)
    (B k K : ℝ) (hB : 0 ≤ B) (hk : 0 ≤ k) (hkK : k ≤ K)
    (hgB : ∀ z ∈ Floer.openStrip, |g z| ≤ 1)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hgD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ g z‖ ≤ k)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ k)
    (hSize : ∀ z ∈ O ∩ Floer.openStrip,
      (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B))
    (hInverse : ∀ z ∈ O ∩ Floer.closedStrip, ∀ v : X, M z (N z v) = v)
    (hGuard : ∀ z, g z * χ z = χ z) :
    ∃ A : StripFibreMap P Q, ∃ D : StripFibreMap Q P,
      A.toFun = (fun z ↦ g z • M z) ∧ D.toFun = (fun z ↦ χ z • N z) ∧
      (∀ z ∈ Floer.openStrip,
        ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
        ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
      ‖A.sourceMap 0 4‖ ≤ B * (2 + K) ∧ ‖D.sourceMap 0 4‖ ≤ B * (2 + K) ∧
      ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
      ∀ z ∈ Floer.closedStrip, ∀ v : X, A.toFun z (D.toFun z v) = χ z • v := by
  have hMB (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖M z‖ ≤ B := by
    linarith only [(hSize z hz).1, norm_nonneg (fderiv ℝ M z)]
  have hMD (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖fderiv ℝ M z‖ ≤ B := by
    linarith only [(hSize z hz).1, norm_nonneg (M z)]
  have hNB (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖N z‖ ≤ B := by
    linarith only [(hSize z hz).2, norm_nonneg (fderiv ℝ N z)]
  have hND (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖fderiv ℝ N z‖ ≤ B := by
    linarith only [(hSize z hz).2, norm_nonneg (N z)]
  obtain ⟨A, hA, hAsize⟩ := exists_stripFibreMap_cutoff_uniform P Q hO g hg hgO
    M hM hMP hB hB hk hgB hgD hMB hMD
  obtain ⟨D, hD, hDsize⟩ := exists_stripFibreMap_cutoff_uniform Q P hO χ hχ hχO
    N hN hNP hB hB hk hχB hχD hNB hND
  have hAsum (z) (hz : z ∈ Floer.openStrip) :
      ‖A.toFun z‖ + ‖fderiv ℝ A.toFun z‖ ≤ B * (2 + k) := by
    calc
      _ ≤ B + (B + k * B) := add_le_add (hAsize z hz).1 (hAsize z hz).2
      _ = _ := by ring
  have hDsum (z) (hz : z ∈ Floer.openStrip) :
      ‖D.toFun z‖ + ‖fderiv ℝ D.toFun z‖ ≤ B * (2 + k) := by
    calc
      _ ≤ B + (B + k * B) := add_le_add (hDsize z hz).1 (hDsize z hz).2
      _ = _ := by ring
  have hBK : B * (2 + k) ≤ B * (2 + K) :=
    mul_le_mul_of_nonneg_left (by linarith only [hkK]) hB
  refine ⟨A, D, hA, hD, ?_,
    (A.norm_sourceMap_le 0 4 (by positivity) hAsum).trans hBK,
    (D.norm_sourceMap_le 0 4 (by positivity) hDsum).trans hBK,
    A.norm_targetMap_le 4 hB (fun z hz ↦ (hAsize z hz).1),
    D.norm_targetMap_le 4 hB (fun z hz ↦ (hDsize z hz).1), ?_⟩
  · intro z hz
    exact ⟨(hAsize z hz).1, (hAsize z hz).2, (hDsize z hz).1, (hDsize z hz).2⟩
  · intro z hz v
    rw [hA, hD]
    change g z • M z (χ z • N z v) = χ z • v
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul, map_zero, smul_zero]
    · have hzO : z ∈ O := hχO (subset_closure hχz)
      rw [map_smul, hInverse z ⟨hzO, hz⟩ v, smul_smul, hGuard z]

variable {E Amb F X H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : Floer.ContinuationData (I := I) (M := M) form}
  {Pminus Pplus : Floer.StripData (I := I) (M := M) form}
  {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : HilbertParameters} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : Floer.StripData (I := I) (M := M) form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

local instance centralCutoffFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance centralCutoffJetFProper : ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × ((ℝ × ℝ) →L[ℝ] F))

local instance centralCutoffJetXProper : ProperSpace (X × ((ℝ × ℝ) →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × ((ℝ × ℝ) →L[ℝ] X))

/-- The negative central guard and complementary weight yield genuine
completed maps for the SAME original continuation chart and represented
state. Both original radii, the common parameter and the actual T are fixed.
The only neck restriction added is the scalar layout's R ≥ 64. -/
theorem exists_negative_originalCentral_cutoff_maps
    {input : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates (I := I) (M := M) (form := form)
      P L₀ L₁ middle.val V}
    {w : Floer.ContinuationStrip (family.data a) lower upper input middle.val}
    {u : Floer.Strip P middle outer}
    (C : RetainedNativeChart (Z := X × ((ℝ × ℝ) →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane input middle.val)
    (x : StripW1p δ C.planes 4) (g : ChartReadoutGeometry (X := X) incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u) :
    ∃ B > (0 : ℝ), ∀ (R : ℝ), 64 ≤ R → ∀ hR : T.start ≤ R,
      let W := T.frames R hR
      let Fwd := componentToPreglueReadout T.coefficients g W x 0
      let Rev := preglueToComponentReadout T.coefficients g W x 0
      let k := 64 * cutoffDerivativeBound / R
      ∃ A : StripFibreMap C.planes W.planes, ∃ D : StripFibreMap W.planes C.planes,
        A.toFun = (fun z ↦ negativeCentralGuard R z.1 • Fwd z) ∧
        D.toFun = (fun z ↦ (1 - negativeWeight R z.1) • Rev z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
          ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
        ‖A.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖D.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : E,
          A.toFun z (D.toFun z v) = (1 - negativeWeight R z.1) • v := by
  obtain ⟨Braw, hBraw, hAll⟩ :=
    exists_uniform_preglue_component_bounds_atNativeSolution
      (K := family.data a) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := outer.val) T.coefficients g hx w hMap hEnd
  let B := 2 * Braw + 1
  refine ⟨B, by positivity, ?_⟩
  intro R hR64 hR
  let W := T.frames R hR
  let Fwd := componentToPreglueReadout T.coefficients g W x 0
  let Rev := preglueToComponentReadout T.coefficients g W x 0
  let U : Set Point := {z | -R / 2 + 1 < z.1}
  let guard : Point → ℝ := fun z ↦ negativeCentralGuard R z.1
  let weight : Point → ℝ := fun z ↦ 1 - negativeWeight R z.1
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith
  have hU : IsOpen U := isOpen_Ioi.preimage continuous_fst
  obtain ⟨hFwdOn, hRevOn, hRaw⟩ :=
    hAll (negativeBreakingPreglue coordinates w u R) W 0
  have hFwd : ContDiffOn ℝ ∞ Fwd (U ∩ Floer.closedStrip) :=
    hFwdOn.mono inter_subset_right
  have hRev : ContDiffOn ℝ ∞ Rev (U ∩ Floer.closedStrip) :=
    hRevOn.mono inter_subset_right
  have hSize (z : Point) (hz : z ∈ U ∩ Floer.openStrip) :
      (‖Fwd z‖ + ‖fderiv ℝ Fwd z‖ ≤ B) ∧
        (‖Rev z‖ + ‖fderiv ℝ Rev z‖ ≤ B) := by
    have h : ‖Fwd z‖ ≤ Braw ∧
        ‖fderivWithin ℝ Fwd Floer.closedStrip z‖ ≤ Braw ∧
        ‖Rev z‖ ≤ Braw ∧
        ‖fderivWithin ℝ Rev Floer.closedStrip z‖ ≤ Braw :=
      hRaw z (Ioo_subset_Icc_self hz.2)
    have hD₀ : fderivWithin ℝ Fwd Floer.closedStrip z = fderiv ℝ Fwd z :=
      fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)
    have hD₁ : fderivWithin ℝ Rev Floer.closedStrip z = fderiv ℝ Rev z :=
      fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)
    rw [hD₀, hD₁] at h
    constructor
    · dsimp only [B]
      linarith only [h.1, h.2.1]
    · dsimp only [B]
      linarith only [h.2.2.1, h.2.2.2]
  have hCentral (z : Point) (hz : z ∈ U) : -(R / 2) + 1 ≤ z.1 := by
    change -R / 2 + 1 < z.1 at hz
    linarith
  have hForwardPlane (side : Bool) (s : ℝ) (hs : (s, if side then 1 else 0) ∈ U)
      (v : E) : Fwd (s, if side then 1 else 0) v ∈ W.planes side s ↔
        v ∈ C.planes side s :=
    negative_central_componentToPreglue_mem_plane T g hx hMap R hR s
      (hCentral _ hs) side v
  have hReversePlane (side : Bool) (s : ℝ) (hs : (s, if side then 1 else 0) ∈ U)
      (v : E) : Rev (s, if side then 1 else 0) v ∈ C.planes side s ↔
        v ∈ W.planes side s :=
    negative_central_preglueToComponent_mem_plane T g hx hMap R hR s
      (hCentral _ hs) side v
  have hFP : ∀ s, ((s, 0) ∈ U →
      MapsTo (Fwd (s, 0)) (C.planes false s) (W.planes false s)) ∧
      ((s, 1) ∈ U → MapsTo (Fwd (s, 1)) (C.planes true s) (W.planes true s)) :=
    fun s ↦ ⟨fun hs v hv ↦ (hForwardPlane false s hs v).mpr hv,
      fun hs v hv ↦ (hForwardPlane true s hs v).mpr hv⟩
  have hRP : ∀ s, ((s, 0) ∈ U →
      MapsTo (Rev (s, 0)) (W.planes false s) (C.planes false s)) ∧
      ((s, 1) ∈ U → MapsTo (Rev (s, 1)) (W.planes true s) (C.planes true s)) :=
    fun s ↦ ⟨fun hs v hv ↦ (hReversePlane false s hs v).mpr hv,
      fun hs v hv ↦ (hReversePlane true s hs v).mpr hv⟩
  have hInverse (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : E) :
      Fwd z (Rev z v) = v :=
    (negative_central_readout_inverse T g (C.tube.core_subset_region hx) hMap
      R hR hz.2 (hCentral z hz.1) v).2
  obtain ⟨_hoU, hwU, _hgoU, hgU⟩ := negative_strip_support_domains hR64
  obtain ⟨_hoc, hwc, _hgoc, hgc⟩ := contDiff_negative R
  have hg : ContDiff ℝ ∞ guard := contDiff_longitudinal _ hgc
  have hw : ContDiff ℝ ∞ weight := contDiff_longitudinal _ hwc
  have hgB (z : Point) (_hz : z ∈ Floer.openStrip) : |guard z| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R z.1).2.2.2.1]
    exact (negative_mem_Icc R z.1).2.2.2.2
  have hwB (z : Point) (_hz : z ∈ Floer.openStrip) : |weight z| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R z.1).2.1.1]
    exact (negative_mem_Icc R z.1).2.1.2
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hkD : k ≤ cutoffDerivativeBound := by
    apply (div_le_iff₀ hRpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hR64 cutoffDerivativeBound_nonneg]
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64) cutoffDerivativeBound_nonneg) hRpos.le
  have hgD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ guard z‖ ≤ k :=
    norm_fderiv_longitudinal_le _ hgc (fun s ↦ (abs_deriv_negative_le hRpos s).2.2.2) z
  have hwD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ weight z‖ ≤ k :=
    (norm_fderiv_longitudinal_le _ hwc
      (fun s ↦ (abs_deriv_negative_le hRpos s).2.1) z).trans hSmallCut
  have hGuard (z : Point) : guard z * weight z = weight z :=
    (negative_guard_products hRpos z.1).2
  exact centralCutoffPair_of_local_frames C.planes W.planes U hU Fwd Rev hFwd hRev hFP hRP
    guard weight hg hw hgU hwU B k cutoffDerivativeBound (by positivity) hk hkD
    hgB hwB hgD hwD hSize hInverse hGuard

/-- The positive central guard and complementary weight yield genuine
completed maps for the SAME original continuation chart and represented
state. Both original radii, the common parameter and the actual T are fixed.
The only neck restriction added is the scalar layout's R ≥ 64. -/
theorem exists_positive_originalCentral_cutoff_maps
    {output : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates (I := I) (M := M) (form := form)
      P L₀ L₁ middle.val V}
    {w : Floer.ContinuationStrip (family.data a) lower upper middle.val output}
    {u : Floer.Strip P outer middle}
    (C : RetainedNativeChart (Z := X × ((ℝ × ℝ) →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane middle.val output)
    (x : StripW1p δ C.planes 4) (g : ChartReadoutGeometry (X := X) incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u) :
    ∃ B > (0 : ℝ), ∀ (R : ℝ), 64 ≤ R → ∀ hR : T.start ≤ R,
      let W := T.frames R hR
      let Fwd := componentToPreglueReadout T.coefficients g W x 0
      let Rev := preglueToComponentReadout T.coefficients g W x 0
      let k := 64 * cutoffDerivativeBound / R
      ∃ A : StripFibreMap C.planes W.planes, ∃ D : StripFibreMap W.planes C.planes,
        A.toFun = (fun z ↦ positiveCentralGuard R z.1 • Fwd z) ∧
        D.toFun = (fun z ↦ (1 - positiveWeight R z.1) • Rev z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
          ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
        ‖A.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖D.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : E,
          A.toFun z (D.toFun z v) = (1 - positiveWeight R z.1) • v := by
  obtain ⟨Braw, hBraw, hAll⟩ :=
    exists_uniform_preglue_component_bounds_atNativeSolution
      (K := family.data a) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := outer.val) (output := output) T.coefficients g hx w hMap hEnd
  let B := 2 * Braw + 1
  refine ⟨B, by positivity, ?_⟩
  intro R hR64 hR
  let W := T.frames R hR
  let Fwd := componentToPreglueReadout T.coefficients g W x 0
  let Rev := preglueToComponentReadout T.coefficients g W x 0
  let U : Set Point := {z | z.1 < R / 2 - 1}
  let guard : Point → ℝ := fun z ↦ positiveCentralGuard R z.1
  let weight : Point → ℝ := fun z ↦ 1 - positiveWeight R z.1
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith
  have hU : IsOpen U := isOpen_Iio.preimage continuous_fst
  obtain ⟨hFwdOn, hRevOn, hRaw⟩ :=
    hAll (positiveBreakingPreglue coordinates w u R) W 0
  have hFwd : ContDiffOn ℝ ∞ Fwd (U ∩ Floer.closedStrip) :=
    hFwdOn.mono inter_subset_right
  have hRev : ContDiffOn ℝ ∞ Rev (U ∩ Floer.closedStrip) :=
    hRevOn.mono inter_subset_right
  have hSize (z : Point) (hz : z ∈ U ∩ Floer.openStrip) :
      (‖Fwd z‖ + ‖fderiv ℝ Fwd z‖ ≤ B) ∧
        (‖Rev z‖ + ‖fderiv ℝ Rev z‖ ≤ B) := by
    have h : ‖Fwd z‖ ≤ Braw ∧
        ‖fderivWithin ℝ Fwd Floer.closedStrip z‖ ≤ Braw ∧
        ‖Rev z‖ ≤ Braw ∧
        ‖fderivWithin ℝ Rev Floer.closedStrip z‖ ≤ Braw :=
      hRaw z (Ioo_subset_Icc_self hz.2)
    have hD₀ : fderivWithin ℝ Fwd Floer.closedStrip z = fderiv ℝ Fwd z :=
      fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)
    have hD₁ : fderivWithin ℝ Rev Floer.closedStrip z = fderiv ℝ Rev z :=
      fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)
    rw [hD₀, hD₁] at h
    constructor
    · dsimp only [B]
      linarith only [h.1, h.2.1]
    · dsimp only [B]
      linarith only [h.2.2.1, h.2.2.2]
  have hCentral (z : Point) (hz : z ∈ U) : z.1 ≤ R / 2 - 1 := by
    change z.1 < R / 2 - 1 at hz
    linarith
  have hForwardPlane (side : Bool) (s : ℝ) (hs : (s, if side then 1 else 0) ∈ U)
      (v : E) : Fwd (s, if side then 1 else 0) v ∈ W.planes side s ↔
        v ∈ C.planes side s :=
    positive_central_componentToPreglue_mem_plane T g hx hMap R hR s
      (hCentral _ hs) side v
  have hReversePlane (side : Bool) (s : ℝ) (hs : (s, if side then 1 else 0) ∈ U)
      (v : E) : Rev (s, if side then 1 else 0) v ∈ C.planes side s ↔
        v ∈ W.planes side s :=
    positive_central_preglueToComponent_mem_plane T g hx hMap R hR s
      (hCentral _ hs) side v
  have hFP : ∀ s, ((s, 0) ∈ U →
      MapsTo (Fwd (s, 0)) (C.planes false s) (W.planes false s)) ∧
      ((s, 1) ∈ U → MapsTo (Fwd (s, 1)) (C.planes true s) (W.planes true s)) :=
    fun s ↦ ⟨fun hs v hv ↦ (hForwardPlane false s hs v).mpr hv,
      fun hs v hv ↦ (hForwardPlane true s hs v).mpr hv⟩
  have hRP : ∀ s, ((s, 0) ∈ U →
      MapsTo (Rev (s, 0)) (W.planes false s) (C.planes false s)) ∧
      ((s, 1) ∈ U → MapsTo (Rev (s, 1)) (W.planes true s) (C.planes true s)) :=
    fun s ↦ ⟨fun hs v hv ↦ (hReversePlane false s hs v).mpr hv,
      fun hs v hv ↦ (hReversePlane true s hs v).mpr hv⟩
  have hInverse (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : E) :
      Fwd z (Rev z v) = v :=
    (positive_central_readout_inverse T g (C.tube.core_subset_region hx) hMap
      R hR hz.2 (hCentral z hz.1) v).2
  obtain ⟨_hoU, hwU, _hgoU, hgU⟩ := positive_strip_support_domains hR64
  obtain ⟨_hoc, hwc, _hgoc, hgc⟩ := contDiff_positive R
  have hg : ContDiff ℝ ∞ guard := contDiff_longitudinal _ hgc
  have hw : ContDiff ℝ ∞ weight := contDiff_longitudinal _ hwc
  have hgB (z : Point) (_hz : z ∈ Floer.openStrip) : |guard z| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R z.1).2.2.2.1]
    exact (positive_mem_Icc R z.1).2.2.2.2
  have hwB (z : Point) (_hz : z ∈ Floer.openStrip) : |weight z| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R z.1).2.1.1]
    exact (positive_mem_Icc R z.1).2.1.2
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hkD : k ≤ cutoffDerivativeBound := by
    apply (div_le_iff₀ hRpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hR64 cutoffDerivativeBound_nonneg]
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64) cutoffDerivativeBound_nonneg) hRpos.le
  have hgD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ guard z‖ ≤ k :=
    norm_fderiv_longitudinal_le _ hgc (fun s ↦ (abs_deriv_positive_le hRpos s).2.2.2) z
  have hwD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ weight z‖ ≤ k :=
    (norm_fderiv_longitudinal_le _ hwc
      (fun s ↦ (abs_deriv_positive_le hRpos s).2.1) z).trans hSmallCut
  have hGuard (z : Point) : guard z * weight z = weight z :=
    (positive_guard_products hRpos z.1).2
  exact centralCutoffPair_of_local_frames C.planes W.planes U hU Fwd Rev hFwd hRev hFP hRP
    guard weight hg hw hgU hwU B k cutoffDerivativeBound (by positivity) hk hkD
    hgB hwB hgD hwD hSize hInverse hGuard

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
