module

public import JainFirst.Native.BlockF2Operator
public import JainFirst.PolygonFredholmStripRellich
import all JainFirst.Native.BlockF2Sobolev
import all JainFirst.Native.BlockCEnergy
import all JainFirst.StripGluingSobolev
import all TauCeti.Analysis.Sobolev.Strip.Basic
import JainFirst.Native.BlockF2TraceBound
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Rellich compactness in the native block strip norm

The literal V2 growing completion uses sections which are smooth within the closed strip.
To compare its unweighted jets with the unrestricted test-section carrier, squeeze the
transverse coordinate into the open strip and extend each squeezed section with a cutoff.
The comparison retains all three unweighted slots. The bounded-window value restriction
then follows from the existing strip Rellich theorem, with the growing weight restored
on the window. A vanishing zeroth-order coefficient gives a compact perturbation on
the original V2 carrier for arbitrary moving boundary planes.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private abbrev Point := ℝ × ℝ
private abbrev V := CornerCoordinates
private abbrev Triple := V × V × V
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

private theorem open_nativeStrip : IsOpen Floer.openStrip :=
  isOpen_Ioo.preimage continuous_snd

private theorem nativeOpen_subset_closed : Floer.openStrip ⊆ Floer.closedStrip :=
  fun _ hz ↦ Ioo_subset_Icc_self hz

private theorem measure_nativeStrip : μ = stripMeasure := by
  rw [stripMeasure, restrict_openStrip_eq_closedStrip]

private def squeezeTransverse (a : ℝ) (z : Point) : Point :=
  (z.1, a + (1 - 2 * a) * z.2)

private theorem squeezeTransverse_mem {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    {z : Point} (hz : z ∈ Floer.closedStrip) : squeezeTransverse a z ∈ Floer.openStrip := by
  have hm : 0 ≤ 1 - 2 * a := by linarith
  have h_lower := mul_nonneg hm hz.1
  have h_upper := mul_le_mul_of_nonneg_left hz.2 hm
  exact ⟨by change 0 < a + _; linarith, by change a + _ < 1; linarith⟩

private def transverseDerivative (a : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 - 2 * a) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem hasFDerivAt_squeezeTransverse (a : ℝ) (z : Point) :
    HasFDerivAt (squeezeTransverse a) (transverseDerivative a) z := by
  have heq : squeezeTransverse a = fun w ↦ ((0 : ℝ), a) + transverseDerivative a w := by
    funext w
    ext <;> simp [squeezeTransverse, transverseDerivative, smul_eq_mul]
  rw [heq]
  exact ((transverseDerivative a).hasFDerivAt (x := z)).const_add ((0 : ℝ), a)

private def squeezeJet (a : ℝ) (u : Triple) : Triple :=
  (u.1, u.2.1, (1 - 2 * a) • u.2.2)

private theorem squeezeJet_norm_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (u : Triple) :
    ‖squeezeJet a u‖ ≤ ‖u‖ := by
  have h : |1 - 2 * a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [squeezeJet, Prod.norm_def, norm_smul, Real.norm_eq_abs]
  exact max_le_max le_rfl (max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) h))

private theorem jet_eq_zero_of_remote {ξ : Point → V} {R : ℝ}
    (hR : tsupport ξ ⊆ {z | |z.1| ≤ R}) {z : Point} (hz : R < |z.1|) : jet ξ z = 0 := by
  have hzero := notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ (not_le_of_gt hz) (hR h))
  rw [jet_apply, hzero.self_of_nhds, hzero.fderiv_eq]
  simp

/-- A strip core section squeezed away from the edges may be read as a globally
smooth test section, with the explicit affine change on every derivative slot. -/
private theorem exists_squeezed_test {ξ : Point → V}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) {R : ℝ}
    (hR : tsupport ξ ⊆ {z | |z.1| ≤ R}) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ η : testSection (⊤ : Submodule ℝ V) ⊤,
      ∀ z ∈ Floer.openStrip, jet (η : Point → V) z =
        squeezeJet a (jet ξ (squeezeTransverse a z)) := by
  let K : Set Point := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  let U := squeezeTransverse a ⁻¹' Floer.openStrip
  have hU : IsOpen U := open_nativeStrip.preimage (by unfold squeezeTransverse; fun_prop)
  have hKU : K ⊆ U := fun _ hz ↦ squeezeTransverse_mem ha ha' hz.2
  obtain ⟨χ, hχ, -, hχ₁, -, hχU⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let η : Point → V := fun z ↦ χ z • ξ (squeezeTransverse a z)
  have hη : ContDiff ℝ ∞ η := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ tsupport χ
    · have hs := hχU hz
      exact hχ.contDiffAt.smul (((hξ _ (Ioo_subset_Icc_self hs)).contDiffAt
        (mem_of_superset (open_nativeStrip.mem_nhds hs) fun _ hw ↦ Ioo_subset_Icc_self hw)).comp z
        (by unfold squeezeTransverse; fun_prop))
    · apply contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
      simp [η, hw]
  have hηzero : ∀ z : Point, R < |z.1| → η z = 0 := by
    intro z hz
    have hs : squeezeTransverse a z ∉ tsupport ξ :=
      fun hh ↦ (not_le_of_gt hz) (show |(squeezeTransverse a z).1| ≤ R from hR hh)
    simp [η, image_eq_zero_of_notMem_tsupport hs]
  let e : testSection (⊤ : Submodule ℝ V) ⊤ :=
    ⟨η, mem_testSection_iff.2 ⟨hη.of_le (by simp), fun _ ↦ Submodule.mem_top,
      fun _ ↦ Submodule.mem_top, R + 1, fun s t hs ↦ hηzero (s, t) (by change R < |s|; linarith)⟩⟩
  refine ⟨e, fun z hz ↦ ?_⟩
  change jet η z = _
  by_cases hs : |z.1| ≤ R
  · have hφ := squeezeTransverse_mem ha ha' (Ioo_subset_Icc_self hz)
    have heq : η =ᶠ[𝓝 z] ξ ∘ squeezeTransverse a := by
      filter_upwards [hχ₁ z ⟨abs_le.mp hs, Ioo_subset_Icc_self hz⟩] with w hw
      simp [η, hw]
    have hdiff : HasFDerivAt ξ (fderiv ℝ ξ (squeezeTransverse a z)) (squeezeTransverse a z) :=
      ((hξ.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contDiffAt
        (open_nativeStrip.mem_nhds hφ)).differentiableAt (by simp) |>.hasFDerivAt
    rw [jet_apply, heq.self_of_nhds, heq.fderiv_eq,
      (hdiff.comp z (hasFDerivAt_squeezeTransverse a z)).fderiv]
    simp [jet_apply, squeezeJet, transverseDerivative]
    have he : ((0 : ℝ), 1 - 2 * a) = (1 - 2 * a) • (((0 : ℝ), (1 : ℝ)) : Point) := by
      ext <;> simp [smul_eq_mul]
    rw [he, map_smul]
  · have hs' : R < |z.1| := lt_of_not_ge hs
    have hzero : η =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds hs'] with w hw
      exact hηzero w hw
    rw [jet_eq_zero_of_remote hR (z := squeezeTransverse a z) hs', jet_apply,
      hzero.self_of_nhds, hzero.fderiv_eq]
    simp [squeezeJet]

/-- Any unweighted jet with a smooth representative on the closed strip of compact
support belongs to the unrestricted completed test carrier, at finite exponent. -/
private theorem mem_unrestrictedStrip_of_representative
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {w : Lp Triple p stripMeasure}
    {ξ : Point → V} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hc : HasCompactSupport ξ)
    (hw : w =ᵐ[stripMeasure] jet ξ) : w ∈ StripGluing.Sobolev.W1p ⊤ ⊤ p := by
  obtain ⟨T, hT⟩ := hc.isBounded.subset_closedBall (0 : Point)
  let R := max T 0
  have hR : tsupport ξ ⊆ {z | |z.1| ≤ R} := fun z hz ↦ by
    have hnorm : ‖z‖ ≤ T := by simpa [Metric.mem_closedBall] using hT hz
    change |z.1| ≤ R
    simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans (hnorm.trans (le_max_left _ _))
  let K : Set Point := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_stripJet ((hξ.of_le (by simp)) : ContDiffOn ℝ 1 ξ Floer.closedStrip) 0).mono
      (fun _ hz ↦ hz.2))
  let a : ℕ → ℝ := fun n ↦ (1 / 4) * (1 / ((n : ℝ) + 1))
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha' (n : ℕ) : a n < 1 / 2 := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    dsimp [a]
    linarith
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)
  choose η hη using fun n ↦ exists_squeezed_test hξ hR (ha n) (ha' n)
  let x := fun n ↦ StripGluing.Sobolev.testJet ⊤ ⊤ p (η n)
  have hx (n : ℕ) : x n =ᵐ[stripMeasure] jet (η n : Point → V) :=
    StripGluing.Sobolev.testJet_ae ⊤ ⊤ p (η n)
  have h_open : ∀ᵐ z ∂stripMeasure, z ∈ Floer.openStrip := by
    rw [← measure_nativeStrip]
    exact ae_restrict_mem open_nativeStrip.measurableSet
  have hBjet {z : Point} (hz : z ∈ K) (hzo : z ∈ Floer.openStrip) : ‖jet ξ z‖ ≤ B := by
    have hn := mem_of_superset (open_nativeStrip.mem_nhds hzo) nativeOpen_subset_closed
    simpa [stripJet, fderivWithin_of_mem_nhds hn, jet_apply] using hB z hz
  have hlim : Tendsto x atTop (𝓝 w) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) hp
      (f := fun n ↦ jet (η n : Point → V)) (g := jet ξ)
      (.of_forall fun n ↦ (Lp.aestronglyMeasurable (x n)).congr (hx n))
      (bound := K.indicator fun _ ↦ B) ?_ ?_ ?_).congr fun n ↦
        eLpNorm_congr_ae ((hx n).sub hw).symm
    · exact memLp_indicator_const p hK.isClosed.measurableSet.nullMeasurableSet B
        (Or.inr ((Measure.restrict_apply_le _ K).trans_lt hK.measure_lt_top).ne)
    · refine .of_forall fun n ↦ h_open.mono fun z hz ↦ ?_
      have hzo := squeezeTransverse_mem (ha n) (ha' n) (Ioo_subset_Icc_self hz)
      rw [hη n z hz]
      by_cases hzk : z ∈ K
      · have hφ : squeezeTransverse (a n) z ∈ K := ⟨hzk.1, Ioo_subset_Icc_self hzo⟩
        have hbound₁ := (squeezeJet_norm_le (ha n).le (ha' n).le _).trans (hBjet hφ hzo)
        have hbound₂ := hBjet hzk hz
        rw [indicator_of_mem hzk, ENNReal.coe_ofNat, two_mul, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
          (add_le_add (hbound₁.trans ((le_abs_self B).trans_eq (Real.norm_eq_abs _).symm))
            (hbound₂.trans ((le_abs_self B).trans_eq (Real.norm_eq_abs _).symm))))
      · have hzR : R < |z.1| := lt_of_not_ge (fun hs ↦ hzk ⟨abs_le.mp hs, Ioo_subset_Icc_self hz⟩)
        rw [jet_eq_zero_of_remote hR hzR,
          jet_eq_zero_of_remote hR (z := squeezeTransverse (a n) z) hzR]
        have hzero : squeezeJet (a n) (0 : Triple) = 0 := by simp [squeezeJet]
        rw [hzero, sub_zero, eNorm_zero]
        exact zero_le
    · refine h_open.mono fun z hz ↦ ?_
      have hmap : Tendsto (fun n ↦ squeezeTransverse (a n) z) atTop (𝓝 z) := by
        have hcont : Continuous (fun b : ℝ ↦ squeezeTransverse b z) := by
          unfold squeezeTransverse
          fun_prop
        simpa [squeezeTransverse, Function.comp_def] using hcont.continuousAt.tendsto.comp halim
      have hjet : ContinuousAt (jet ξ) z := by
        have hn := open_nativeStrip.mem_nhds hz
        refine ((continuousOn_stripJet (hξ.of_le (by simp)) 0).continuousAt
          (mem_of_superset hn nativeOpen_subset_closed)).congr ?_
        filter_upwards [hn] with y hy
        simpa using stripJet_unweight (δ := 0) (ξ := ξ) hy
      have hcont : Continuous (fun b : ℝ × Triple ↦ squeezeJet b.1 b.2) := by
        unfold squeezeJet
        fun_prop
      simpa [hη _ z hz, squeezeJet, Function.comp_def] using hcont.continuousAt.tendsto.comp
        (halim.prodMk_nhds (hjet.tendsto.comp hmap))
  exact (StripGluing.Sobolev.isClosed_W1p ⊤ ⊤ p).mem_of_tendsto hlim
    (.of_forall fun n ↦ StripGluing.Sobolev.testJet_mem ⊤ ⊤ p (η n))

private theorem testMeasure_le_nativeMeasure : stripMeasure ≤ (1 : ℝ≥0∞) • μ := by
  rw [← measure_nativeStrip, one_smul]

private def unweightedJetInTestMeasure (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp Triple p μ →L[ℝ] Lp Triple p stripMeasure :=
  (Lp.LpToLpOfMeasureLeSMul (by simp) testMeasure_le_nativeMeasure).comp
    (unweightRawL δ hδ p)

private theorem unweightedJetInTestMeasure_ae (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v : Lp Triple p μ) :
    unweightedJetInTestMeasure δ hδ p v =ᵐ[stripMeasure]
      fun z ↦ Real.exp (-δ * |z.1|) • v z := by
  have hμ : stripMeasure ≤ μ := by rw [measure_nativeStrip]
  have h := (unweightRawL_ae δ hδ p v).filter_mono (ae_mono hμ)
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) testMeasure_le_nativeMeasure _).trans h

private theorem unweightedJetInTestMeasure_mem (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (v : StripW1p δ planes p) :
    unweightedJetInTestMeasure δ hδ p v.val ∈ StripGluing.Sobolev.W1p ⊤ ⊤ p := by
  let C := (StripGluing.Sobolev.W1p (⊤ : Submodule ℝ V) ⊤ p).comap
    (unweightedJetInTestMeasure δ hδ p).toLinearMap
  have hclosed : IsClosed (C : Set (Lp Triple p μ)) :=
    (StripGluing.Sobolev.isClosed_W1p ⊤ ⊤ p).preimage
      (unweightedJetInTestMeasure δ hδ p).continuous
  have hspan : Submodule.span ℝ (stripCore δ planes p) ≤ C := by
    apply Submodule.span_le.2
    rintro w ⟨ξ, hξ, hξc, -, hw⟩
    apply mem_unrestrictedStrip_of_representative hp hξ hξc
    have hw' := hw.filter_mono (ae_mono (by rw [measure_nativeStrip] : stripMeasure ≤ μ))
    have h_ae : ∀ᵐ z ∂stripMeasure, z ∈ Floer.openStrip := by
      rw [← measure_nativeStrip]
      exact ae_restrict_mem open_nativeStrip.measurableSet
    filter_upwards [unweightedJetInTestMeasure_ae δ hδ p w, hw', h_ae] with z hz hwz ho
    change unweightedJetInTestMeasure δ hδ p w z = jet ξ z
    rw [hz, hwz, stripJet_unweight ho]
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) v.property

/-- A bounded reading of all unweighted native jet slots into the unrestricted
strip test completion. The native domain still has its original moving planes. -/
def stripUnweightedJetL (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    StripW1p δ planes p →L[ℝ] StripGluing.Sobolev.W1p (⊤ : Submodule ℝ CornerCoordinates) ⊤ p :=
  ((unweightedJetInTestMeasure δ hδ p).comp (StripW1p δ planes p).subtypeL).codRestrict _
    (unweightedJetInTestMeasure_mem δ hδ planes p hp)

/-- The bounded comparison preserves the full raw jet after dividing by the growing weight. -/
theorem stripUnweightedJetL_ae (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (v : StripW1p δ planes p) :
    (stripUnweightedJetL δ hδ planes p hp v).val =ᵐ[stripMeasure]
      fun z ↦ Real.exp (-δ * |z.1|) • v.val z :=
  unweightedJetInTestMeasure_ae δ hδ p v.val

/-- The value component of the literal raw growing-weight strip completion. -/
def stripGrowingValueL (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ planes p →L[ℝ] StripLp (E := CornerCoordinates) p :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ).comp (StripW1p δ planes p).subtypeL

theorem stripGrowingValueL_ae (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : StripW1p δ planes p) :
    stripGrowingValueL δ planes p v =ᵐ[μ] fun z ↦ (v.val z).1 :=
  (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL v.val

private def longitudinalWindow (R : ℝ) : Set Point := {z | |z.1| ≤ R}

private theorem measurableSet_longitudinalWindow (R : ℝ) :
    MeasurableSet (longitudinalWindow R) :=
  (isClosed_le continuous_fst.abs continuous_const).measurableSet

private theorem nativeWindow_le_testWindow (R : ℝ) :
    (μ).restrict (longitudinalWindow R) ≤ (1 : ℝ≥0∞) • stripMeasure.restrict (longitudinalWindow R) := by
  rw [measure_nativeStrip, one_smul]

private def windowWeight (δ : ℝ) (z : Point) : V →L[ℝ] V :=
  Real.exp (δ * |z.1|) • ContinuousLinearMap.id ℝ V

private theorem windowWeight_memLp (δ : ℝ) (hδ : 0 ≤ δ) (R : ℝ) :
    MemLp (windowWeight δ) ∞ ((μ).restrict (longitudinalWindow R)) := by
  have hcont : Continuous (windowWeight δ) := by unfold windowWeight; fun_prop
  refine memLp_top_of_bound hcont.aestronglyMeasurable (Real.exp (δ * R)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_longitudinalWindow R)] with z hz
  rw [windowWeight, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hδ))

/-- Weighted value restriction to a bounded longitudinal window is compact on
the actual strip completion, including the parts arbitrarily close to both boundaries. -/
theorem isCompactOperator_stripGrowingValue_window (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) (R : ℝ) :
    IsCompactOperator
      ((LpToLpRestrictCLM (ℝ × ℝ) CornerCoordinates ℝ μ p {z | |z.1| ≤ R}).comp
        (stripGrowingValueL δ planes p)) := by
  let K := longitudinalWindow R
  let R₁ : StripGluing.Sobolev.W1p (⊤ : Submodule ℝ V) ⊤ p →L[ℝ]
      Lp V p (stripMeasure.restrict K) :=
    (LpToLpRestrictCLM Point V ℝ stripMeasure p K).comp
      (StripGluing.Sobolev.valueL ⊤ ⊤ p)
  let B : Lp V p (stripMeasure.restrict K) →L[ℝ] Lp V p ((μ).restrict K) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) (nativeWindow_le_testWindow R)
  let weight := (windowWeight_memLp δ hδ R).toLp (windowWeight δ)
  let j := stripUnweightedJetL δ hδ planes p ENNReal.coe_ne_top
  have hcompact : IsCompactOperator R₁ :=
    PolygonFredholm.isCompactOperator_strip_value_window ⊤ ⊤ hp R
  have heq : (LpToLpRestrictCLM Point V ℝ μ p K).comp (stripGrowingValueL δ planes p) =
      (Lp.operatorMultiplication p weight).comp (B.comp (R₁.comp j)) := by
    ext1 v
    apply Lp.ext
    have hR := LpToLpRestrictCLM_coeFn ℝ K (StripGluing.Sobolev.valueL ⊤ ⊤ p (j v))
    have hv := (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL (j v).val
    have hj : (j v).val =ᵐ[stripMeasure] fun z ↦ Real.exp (-δ * |z.1|) • v.val z :=
      stripUnweightedJetL_ae δ hδ planes p ENNReal.coe_ne_top v
    have hmu : (μ).restrict K ≤ stripMeasure.restrict K := by
      simpa only [one_smul] using nativeWindow_le_testWindow R
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ K (stripGrowingValueL δ planes p v),
      ae_restrict_of_ae (stripGrowingValueL_ae δ planes p v),
      Lp.operatorMultiplication_ae weight (B (R₁ (j v))),
      (windowWeight_memLp δ hδ R).coeFn_toLp,
      Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) (nativeWindow_le_testWindow R) (R₁ (j v)),
      hR.filter_mono (ae_mono hmu),
      (ae_restrict_of_ae hv).filter_mono (ae_mono hmu),
      (ae_restrict_of_ae hj).filter_mono (ae_mono hmu)]
      with z hleft hraw hmul hweight hB hres hval hjz
    change (LpToLpRestrictCLM Point V ℝ μ p K (stripGrowingValueL δ planes p v)) z =
      Lp.operatorMultiplication p weight (B (R₁ (j v))) z
    rw [hleft, hraw, hmul, hweight, hB]
    change (v.val z).1 = windowWeight δ z
      ((LpToLpRestrictCLM Point V ℝ stripMeasure p K (StripGluing.Sobolev.valueL ⊤ ⊤ p (j v))) z)
    rw [hres]
    change (v.val z).1 = windowWeight δ z
      (((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure (j v).val) z)
    rw [hval, hjz]
    simp only [windowWeight, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      ContinuousLinearMap.coe_fst', smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, one_smul]
  change IsCompactOperator ((LpToLpRestrictCLM Point V ℝ μ p K).comp _)
  rw [heq]
  exact ((hcompact.comp_clm j).clm_comp B).clm_comp _

/-- A bounded zeroth-order field with uniformly vanishing tails induces a compact
perturbation on the actual growing strip operator, for every finite `p > 2`. -/
theorem isCompactOperator_stripGrowingValue_mul_of_vanishing
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (a : Lp (CornerCoordinates →L[ℝ] W) ∞ μ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (htail : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖a z‖ ≤ ε n) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp (stripGrowingValueL δ planes p)) := by
  apply PolygonFredholm.isCompactOperator_coefficient_of_local_restrictions _ a
    (fun n : ℕ ↦ longitudinalWindow (n : ℝ)) (fun n ↦ measurableSet_longitudinalWindow n)
    (fun n ↦ isCompactOperator_stripGrowingValue_window δ hδ planes hp n) ε hε hlim
  exact fun n ↦ (htail n).mono fun _ hz hn ↦ hz (lt_of_not_ge hn)

/-- Exponentially decaying zeroth-order coefficients are compact with the same
growing weight on source and target. The decay rate can be any positive number. -/
theorem isCompactOperator_stripGrowingValue_mul_of_exp_decay
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (a : Lp (CornerCoordinates →L[ℝ] W) ∞ μ) {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂μ, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp (stripGrowingValueL δ planes p)) :=
  PolygonFredholm.isCompactOperator_coefficient_of_strip_exponential_decay _ a
    (fun n ↦ isCompactOperator_stripGrowingValue_window δ hδ planes hp n) hC hκ hdecay

/-- Two completed native operators with identical principal parts and a decaying
difference of zeroth-order coefficients differ by a compact operator. -/
theorem isCompactOperator_blockStripJetOperator_sub_of_exp_decay
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (M N : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ]
      CornerCoordinates) ∞ μ)
    (a : Lp (CornerCoordinates →L[ℝ] CornerCoordinates) ∞ μ) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hcoeff : ∀ᵐ z ∂μ, M z - N z = (a z).comp
      (ContinuousLinearMap.fst ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)))
    (hdecay : ∀ᵐ z ∂μ, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    IsCompactOperator (fun v : StripW1p δ planes p ↦
      (blockStripJetOperator δ planes p M - blockStripJetOperator δ planes p N) v) := by
  have heq : blockStripJetOperator δ planes p M - blockStripJetOperator δ planes p N =
      (Lp.operatorMultiplication p a).comp (stripGrowingValueL δ planes p) := by
    ext1 v
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (blockStripJetOperator δ planes p M v)
        (blockStripJetOperator δ planes p N v),
      blockStripJetOperator_ae δ planes p M v, blockStripJetOperator_ae δ planes p N v,
      Lp.operatorMultiplication_ae a (stripGrowingValueL δ planes p v),
      stripGrowingValueL_ae δ planes p v, hcoeff] with z hsub hM hN ha hv hc
    change (blockStripJetOperator δ planes p M v - blockStripJetOperator δ planes p N v) z =
      Lp.operatorMultiplication p a (stripGrowingValueL δ planes p v) z
    rw [hsub]
    simp only [Pi.sub_apply, hM, hN, ha, hv]
    exact DFunLike.congr_fun hc (v.val z)
  rw [heq]
  exact isCompactOperator_stripGrowingValue_mul_of_exp_decay δ hδ planes hp a hC hκ hdecay

/-- A decaying change of the zeroth-order term preserves the Fredholm index
of the completed native operator once its principal reference is Fredholm. -/
theorem fredholm_index_blockStripJetOperator_of_exp_decay
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (M N : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates →L[ℝ]
      CornerCoordinates) ∞ μ)
    (a : Lp (CornerCoordinates →L[ℝ] CornerCoordinates) ∞ μ) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hcoeff : ∀ᵐ z ∂μ, M z - N z = (a z).comp
      (ContinuousLinearMap.fst ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)))
    (hdecay : ∀ᵐ z ∂μ, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hN : (blockStripJetOperator δ planes p N).IsFredholm) :
    (blockStripJetOperator δ planes p M).IsFredholm ∧
      (blockStripJetOperator δ planes p M).index = (blockStripJetOperator δ planes p N).index := by
  let : CompleteSpace (StripW1p δ planes p) := Submodule.topologicalClosure.completeSpace _
  let A := blockStripJetOperator δ planes p M
  let B := blockStripJetOperator δ planes p N
  have hcompact := isCompactOperator_blockStripJetOperator_sub_of_exp_decay
    δ hδ planes hp M N a hC hκ hcoeff hdecay
  change IsCompactOperator (⇑(A - B)) at hcompact
  change A.IsFredholm ∧ A.index = B.index
  have hsum : B + (A - B) = A := by abel
  rw [← hsum]
  exact ⟨hN.add_of_isCompactOperator hcompact,
    ContinuousLinearMap.index_add_of_isCompactOperator hN hcompact⟩

end JainFirst.Native.Slice.Block
