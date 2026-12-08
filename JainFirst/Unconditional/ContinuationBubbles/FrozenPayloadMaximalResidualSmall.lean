module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmedInsertion
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! Exact compact readback controls small local original masses, including
those at a closed edge. The exact signed source fence is needed only
outside the chart domain; it does not follow from the name of the domain. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction StripCompactness Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

/-- Every original point has a preimage in the actual affine chart
domain. For a real-edge chart this records its true original signed
source edge, not simply the fact that its domain is a half-plane. -/
def NativeAffineSourceFence (c : ℕ → ℂ) (r : ℕ → ℝ) (S : Set ℂ) : Prop :=
  ∀ n z, z ∈ complexStrip → (z-c n)/(r n : ℂ) ∈ S

theorem NativeAffineSourceFence.refine {c : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ}
    (h : NativeAffineSourceFence c r S) (τ : ℕ → ℕ) :
    NativeAffineSourceFence (c ∘ τ) (r ∘ τ) S :=
  fun n z hz ↦ h (τ n) z hz

/-- At its literal signed physical anchor, the boundary chart really
does fence in the old strip; changing the horizontal shift does not
alter this assertion. -/
theorem native_boundary_chart_source_fence (top : Bool)
    {a : ℕ → ℝ} {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    NativeAffineSourceFence
      (fun n ↦ compactRootPhysicalCenter (some top) (a n) (c n))
      (fun n ↦ compactRootSignedScale (some top) (ε n)) boundaryHalfPlane := by
  intro n z hz
  have hz' : z.im ∈ Icc (0 : ℝ) 1 := hz
  change 0 ≤ ((z - compactRootPhysicalCenter (some top) (a n) (c n)) /
    (compactRootSignedScale (some top) (ε n) : ℂ)).im
  rw [Complex.div_ofReal_im]
  cases top
  · simpa [compactRootPhysicalCenter,compactRootLocalAnchor,descendantBoundaryAnchor,
      compactRootSignedScale] using div_nonneg hz'.1 (hε n).le
  · simpa [compactRootPhysicalCenter,compactRootLocalAnchor,descendantBoundaryAnchor,
      compactRootSignedScale] using (div_nonneg_iff.2 (Or.inr ⟨sub_nonpos.2 hz'.2,neg_nonpos.2 (hε n).le⟩) :
        0 ≤ (z.im-1) / (-ε n))

/-- Lebesgue area of one integrable density on shrinking compact source
balls vanishes, including when the centre is on its boundary. -/
private theorem exists_small_integral_closedBall_inter
    {S U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℝ}
    (hg : IntegrableOn g S) (q : ℂ) (hq : q ∈ U) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, closedBall q d ⊆ U ∧ (∫ z in closedBall q d ∩ S, g z) < η := by
  let d (n : ℕ) := 1 / ((n : ℝ)+1)
  let A (n : ℕ) := closedBall q (d n)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAt : ∀ᵐ z ∂volume.restrict S,
      Tendsto (fun n ↦ (A n).indicator g z) atTop (𝓝 0) := by
    have hz : ∀ᵐ z ∂volume.restrict S, z ≠ q :=
      ae_mono Measure.restrict_le_self (ae_iff.2 (by
        simp only [not_not]
        change volume ({q} : Set ℂ) = 0
        exact measure_singleton q))
    filter_upwards [hz] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hd.eventually (Iio_mem_nhds (dist_pos.2 hz))] with n hn
    exact (indicator_of_notMem (fun h ↦ (not_le_of_gt hn) (mem_closedBall.1 h)) g).symm
  have hLim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict S)
    (fun z ↦ ‖g z‖)
    (Eventually.of_forall fun n ↦ (hg.indicator isClosed_closedBall.measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ _)
    hg.norm hAt
  have hEq (n : ℕ) :
      (∫ z, (A n).indicator g z ∂volume.restrict S) = ∫ z in A n ∩ S, g z := by
    rw [integral_indicator isClosed_closedBall.measurableSet,
      Measure.restrict_restrict isClosed_closedBall.measurableSet]
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hq)
  obtain ⟨n,hn,hRn⟩ := ((hLim.eventually (gt_mem_nhds (by simpa only [integral_zero] using hη))).and
    (hd.eventually (gt_mem_nhds hR))).exists
  exact ⟨d n,by dsimp [d]; positivity,(closedBall_subset_ball hRn).trans hRU,(hEq n) ▸ hn⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}

/-- On a test avoiding the finite attaching set, differentiating within
the regular domain gives exactly the original whole-domain derivative. -/
theorem boundaryAreaDensity_sdiff_finite_eq {v : ℂ → M} {S : Set ℂ} {Z : Finset ℂ} :
    EqOn (boundaryAreaDensity form v (S \ (Z : Set ℂ))) (boundaryAreaDensity form v S)
      (S \ (Z : Set ℂ)) := by
  intro z hz
  have h : (Z : Set ℂ)ᶜ ∈ 𝓝 z := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2
  simp only [show S \ (Z : Set ℂ) = S ∩ (Z : Set ℂ)ᶜ from rfl,
    boundaryAreaDensity,mfderivWithin_inter h]

/-- A punctured native chart is a full readback on its regular portion.
This is useful for relative affine comparison, and does not claim a
compact-test limit through a collapsed point. -/
theorem NativeTrimmedFootprintReadback.on_regular_domain
    {σ : ℕ → ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ} {Z : Finset ℂ}
    (h : NativeTrimmedFootprintReadback u σ c r v S Z) :
    NativeCompactFootprintReadback u σ c r v (S \ (Z : Set ℂ)) := by
  intro A hA hAS
  obtain ⟨hW,hMass⟩ := h A hA hAS
  refine ⟨hW,?_⟩
  rw [setIntegral_congr_fun hA.measurableSet
    (fun z hz ↦ boundaryAreaDensity_sdiff_finite_eq (Z := Z) (hAS hz))]
  exact hMass

/-- The actual pointed native pullback density, with one signed area
Jacobian and the original sequence index. -/
def selectedPhysicalAffineDensity (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (c : ℕ → ℂ) (r : ℕ → ℝ) (n : ℕ) : ℂ → ℝ :=
  affineDensityPullback (c n) (r n) (continuationBubbleComplexDensity (u (σ n)))

theorem NativeTrimmedFootprintReadback.tendsto_pullback_mass
    {σ : ℕ → ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S A : Set ℂ} {Z : Finset ℂ}
    (h : NativeTrimmedFootprintReadback u σ c r v S Z) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hA : IsCompact A) (hAS : A ⊆ S \ (Z : Set ℂ)) :
    Tendsto (fun n ↦ ∫ z in A, selectedPhysicalAffineDensity u σ c r n z)
      atTop (𝓝 (∫ z in A, boundaryAreaDensity form v S z)) := by
  obtain ⟨hW,hMass⟩ := h A hA hAS
  apply hMass.congr'
  filter_upwards [hr,hW] with n hn hIn
  let W := physicalBubbleFootprint (c n) (r n) A
  have hPre : L ⁻¹' W = affineFootprint (c n) (r n) A :=
    Set.preimage_image_eq _ Complex.equivRealProdCLM.injective
  have hNull : W ∩ openStrip =ᵐ[volume] W :=
    (closedStrip_ae_le_openStrip hIn).mono fun z hz ↦ and_iff_left_of_imp hz
  have hEq := continuationBubbleComplexDensity_integral (u (σ n)) W
  rw [hPre,setIntegral_congr_set hNull] at hEq
  have hChange := integral_affineFootprint hA.measurableSet (c n) hn
    (continuationBubbleComplexDensity (u (σ n)))
  exact hEq.symm.trans (by
    simpa only [affineFootprint,StripCompactness.affineFootprint,selectedPhysicalAffineDensity,
      affineDensityPullback,planeRescale,Complex.real_smul] using hChange)

/-- Trimmed compact readback and the literal signed source fence
give the off-set smallness in any sufficiently small ball around a
point outside the saved finite attaching set. -/
theorem NativeTrimmedFootprintReadback.eventually_small_ball_mass
    {σ : ℕ → ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ} {Z : Finset ℂ}
    (h : NativeTrimmedFootprintReadback u σ c r v S Z) (hr : ∀ n, r n ≠ 0)
    (hS : IsClosed S) (hfence : NativeAffineSourceFence c r S)
    (hInt : IntegrableOn (boundaryAreaDensity form v S) S) {η : ℝ} (hη : 0 < η) (q : ℂ) (hq : q ∉ Z) :
    ∃ d > 0, ∀ᶠ n in atTop,
      (∫ z in ball q d, selectedPhysicalAffineDensity u σ c r n z) < η := by
  obtain ⟨d,hd,hSep,hSmall⟩ := exists_small_integral_closedBall_inter
    Z.finite_toSet.isClosed.isOpen_compl hInt q hq hη
  let A := closedBall q d ∩ S
  have hA : IsCompact A := (isCompact_closedBall q d).inter_right hS
  have hMass := h.tendsto_pullback_mass (Eventually.of_forall hr) hA
    (fun z hz ↦ ⟨hz.2,hSep hz.1⟩)
  refine ⟨d,hd,?_⟩
  filter_upwards [hMass.eventually (gt_mem_nhds hSmall)] with n hn
  have hzero (z : ℂ) (hz : z ∉ S) : selectedPhysicalAffineDensity u σ c r n z = 0 := by
    have hBack : (planeRescale (c n) (r n) z - c n)/(r n : ℂ) = z := by
      have hR : (r n : ℂ) ≠ 0 := by exact_mod_cast hr n
      simp only [planeRescale,Complex.real_smul,add_sub_cancel_left]
      field_simp
    have hOff : planeRescale (c n) (r n) z ∉ complexStrip :=
      fun hh ↦ hz (hBack ▸ hfence n _ hh)
    have hOff' : planeRescale (c n) (r n) z ∉ L ⁻¹' openStrip :=
      fun hh ↦ hOff (show (planeRescale (c n) (r n) z).im ∈ Icc (0 : ℝ) 1 from Ioo_subset_Icc_self hh)
    simp only [selectedPhysicalAffineDensity,affineDensityPullback,continuationBubbleComplexDensity,
      indicator_of_notMem hOff',mul_zero]
  have hIntegrable : Integrable (selectedPhysicalAffineDensity u σ c r n) := by
    let f := continuationBubbleComplexDensity (u (σ n))
    have h := ((measurePreserving_add_right volume (c n)).integrable_comp_of_integrable
      (continuationBubbleComplexDensity_integrable (u (σ n)))).comp_smul (hr n)
    have h' : Integrable (fun z : ℂ ↦ f (c n + r n • z)) := by
      simpa only [f,Function.comp_apply,add_comm] using h
    exact h'.const_mul _
  have hEq : (∫ z in ball q d, selectedPhysicalAffineDensity u σ c r n z) =
      ∫ z in ball q d ∩ S, selectedPhysicalAffineDensity u σ c r n z := by
    have hzero' : S.indicator (selectedPhysicalAffineDensity u σ c r n) =
        selectedPhysicalAffineDensity u σ c r n := by
      funext z
      by_cases hz : z ∈ S
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz,hzero z hz]
    rw [← setIntegral_indicator hS.measurableSet,hzero']
  rw [hEq]
  exact (setIntegral_mono_set hIntegrable.integrableOn
    (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _)
      (continuationBubbleComplexDensity_nonneg (u (σ n)) _))
    (inter_subset_inter_left _ ball_subset_closedBall).eventuallySubset).trans_lt hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_chart_source_fence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_chart_source_fence

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.tendsto_pullback_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.tendsto_pullback_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.eventually_small_ball_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.eventually_small_ball_mass


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.on_regular_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.on_regular_domain
