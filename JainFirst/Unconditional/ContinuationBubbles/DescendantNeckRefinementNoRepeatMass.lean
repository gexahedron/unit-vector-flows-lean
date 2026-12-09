module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGeometry
import all JainFirst.StripCompactnessRescaling
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Native residual charge cannot arise from a comparable duplicate of
an old chart. Exhaust the new compact test except for the inverse
images of the old boundary and finite punctures. Compact footprint
readback then forces the remaining original charge to zero. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction StripCompactness Extraction.SmallEnergy ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

private theorem exists_good_compact_near_test_area
    {B U : Set ℂ} (hB : IsCompact B) (hU : IsOpen U)
    (hAE : ∀ᵐ z ∂volume.restrict B, z ∈ U)
    {g : ℂ → ℝ} (hg : IntegrableOn g B) {η : ℝ} (hη : 0 < η) :
    ∃ C : Set ℂ, IsCompact C ∧ C ⊆ B ∩ U ∧
      (∫ z in B, g z) - (∫ z in C, g z) < η := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let C (n : ℕ) : Set ℂ := B ∩ (Subtype.val '' K n)
  have hC (n : ℕ) : IsCompact (C n) :=
    hB.inter_right ((K.isCompact n).image continuous_subtype_val).isClosed
  have hCover : (⋃ n, (Subtype.val '' K n : Set ℂ)) = U := by
    rw [← image_iUnion,K.iUnion_eq,image_univ,Subtype.range_coe]
  have hUnion : (⋃ n, C n) = B ∩ U := by
    simp only [C,← inter_iUnion,hCover]
  have hEq : B ∩ U =ᵐ[(volume : Measure ℂ)] B := by
    filter_upwards [(ae_restrict_iff' hB.measurableSet).1 hAE] with z hz
    exact and_iff_left_of_imp hz
  have hMono : Monotone C :=
    fun _ _ h ↦ inter_subset_inter_right _ (Set.image_mono (K.subset h))
  have hLim := tendsto_setIntegral_of_monotone (fun n ↦ (hC n).measurableSet) hMono
    (hg.mono_set (show (⋃ n, C n) ⊆ B by rw [hUnion]; exact inter_subset_left))
  rw [hUnion,setIntegral_congr_set hEq] at hLim
  obtain ⟨n,hn⟩ := (hLim.eventually (lt_mem_nhds (sub_lt_self _ hη))).exists
  refine ⟨C n,hC n,fun z hz ↦ ?_,by linarith⟩
  obtain ⟨x,_,rfl⟩ := hz.2
  exact ⟨hz.1,x.2⟩

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

/-- A genuinely unaccounted positive native charge excludes a
comparable-scale repeat. The residual avoids all fixed good old tests,
not just one trim. Its charge may lie on a subset of the proposed new
compact footprint; no assumption that the entire test lies in the
residual is made. -/
theorem native_comparable_residual_charge_impossible
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    {a b : ℕ → ℂ} {r s : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    {q : ℂ} {ratio : ℝ} (hRatio : ratio ≠ 0)
    (hPoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ s n/r n) atTop (𝓝 ratio))
    {Sold Snew : Set ℂ} (hOld : Sold = univ ∨ Sold = boundaryHalfPlane)
    (hPull : ∀ n, MapsTo (fun z ↦ (z-a n)/(r n : ℂ)) complexStrip Sold)
    (Zold : Finset ℂ) (residual : ℕ → Set R2)
    (hAvoid : ∀ A : Set ℂ, IsCompact A → A ⊆ interior Sold \ (Zold : Set ℂ) →
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (a n) (r n) A) (residual n))
    {v : ℂ → M} (hRead : NativeCompactFootprintReadback u σ b s v Snew)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ Snew)
    (hArea : IntegrableOn (JainFirst.boundaryAreaDensity form v Snew) B)
    {η : ℝ} (hη : 0 < η)
    (hMass : ∀ᶠ n in atTop, η ≤ ∫ z in physicalBubbleFootprint (b n) (s n) B ∩ residual n,
      continuationDensity D (u (σ n)).map z) : False := by
  let O := interior Sold \ (Zold : Set ℂ)
  let F := planeRescale q ratio
  let T (n : ℕ) := planeRescale ((b n-a n)/(r n : ℂ)) (s n/r n)
  let Q (n : ℕ) (K : Set ℂ) := physicalBubbleFootprint (b n) (s n) K
  have hF : Continuous F := by unfold F planeRescale; fun_prop
  have hSold : IsClosed Sold := by
    rcases hOld with rfl | rfl
    · exact isClosed_univ
    · exact isClosed_le continuous_const continuous_im
  obtain ⟨hO,hNull⟩ := native_residual_old_good_domain hOld Zold
  obtain ⟨hBStrip,hBMass⟩ := hRead B hB hBS
  have hM : MapsTo F B Sold := by
    intro z hz
    have hFn : Tendsto (fun n ↦ T n z) atTop (𝓝 (F z)) := by
      simpa only [T,F,planeRescale] using hPoint.add (hScale.smul_const z)
    refine hSold.mem_of_tendsto hFn ?_
    filter_upwards [hBStrip] with n hn
    have hSrc : planeRescale (b n) (s n) z ∈ complexStrip := by
      have hx : L (planeRescale (b n) (s n) z) ∈ Q n B := by
        refine ⟨_,⟨z,hz,?_⟩,rfl⟩
        simp only [planeRescale,Complex.real_smul]
      exact hn hx
    have hEq : T n z = (planeRescale (b n) (s n) z-a n)/(r n : ℂ) := by
      dsimp only [T,planeRescale]
      simp only [Complex.real_smul,Complex.ofReal_div]
      have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr n
      field_simp
      ring
    rw [hEq]
    exact hPull n hSrc
  have hQMP : QuasiMeasurePreserving F volume volume :=
    Measure.quasiMeasurePreserving_add_smul volume q hRatio
  have hNo : ∀ᵐ z : ℂ ∂volume, z ∉ Sold \ O := measure_eq_zero_iff_ae_notMem.1 hNull
  have hGood : ∀ᵐ z ∂volume.restrict B, z ∈ F ⁻¹' O := by
    filter_upwards [ae_restrict_mem hB.measurableSet,
      ae_restrict_of_ae (QuasiMeasurePreserving.ae hQMP hNo)] with z hz hNoZ
    exact not_not.mp (fun h ↦ hNoZ ⟨hM hz,h⟩)
  obtain ⟨C,hC,hCU,hLoss⟩ :=
    exists_good_compact_near_test_area hB (hO.preimage hF) hGood hArea hη
  have hCB : C ⊆ B := hCU.trans inter_subset_left
  have hCF : MapsTo F C O := fun z hz ↦ (hCU hz).2
  obtain ⟨A,hA,hAO,hMaps⟩ := comparable_affine_compact_test_in_old_regular_window
    hPoint hScale hC hO hCF
  have hTestIn : ∀ᶠ n in atTop, Q n C ⊆ physicalBubbleFootprint (a n) (r n) A := by
    filter_upwards [hMaps] with n hn
    apply Set.image_mono
    rw [affineFootprint_nested_readback (a := a n) (b := b n) (r := r n) (s := s n) (hr n)]
    apply Set.image_mono
    rintro _ ⟨z,hz,rfl⟩
    simpa only [T,planeRescale,Complex.real_smul] using hn hz
  obtain ⟨_,hCMass⟩ := hRead C hC (hCB.trans hBS)
  have hGap := hBMass.sub hCMass
  obtain ⟨n,hB₀,hMass₀,hAvoid₀,hSub₀,hGap₀⟩ :=
    (hBStrip.and (hMass.and ((hAvoid A hA hAO).and
      (hTestIn.and (hGap.eventually (gt_mem_nhds hLoss)))))).exists
  have hSubBC : Q n C ⊆ Q n B := Set.image_mono (Set.image_mono hCB)
  have hResSub : Q n B ∩ residual n ⊆ Q n B \ Q n C := by
    intro z hz
    exact ⟨hz.1,fun hc ↦ Set.disjoint_left.1 hAvoid₀ (hSub₀ hc) hz.2⟩
  let e := continuationDensity D (u (σ n)).map
  have hIntB : IntegrableOn e (Q n B) :=
    (continuationDensity_integrable_closed (u (σ n))).mono_set hB₀
  have hDm : MeasurableSet (Q n B \ Q n C) :=
    ((physicalBubbleFootprint_isCompact hB (b n) (s n)).measurableSet.diff
      (physicalBubbleFootprint_isCompact hC (b n) (s n)).measurableSet)
  have hNN : ∀ᵐ z ∂volume.restrict (Q n B \ Q n C), 0 ≤ e z := by
    filter_upwards [ae_restrict_mem hDm,
      ae_restrict_of_ae (closedStrip_ae_le_openStrip (sdiff_subset.trans hB₀))] with z hz hOp
    exact (u (σ n)).density_nonneg (hOp hz)
  have hLe := setIntegral_mono_set (hIntB.mono_set sdiff_subset) hNN hResSub.eventuallySubset
  rw [setIntegral_sdiff (physicalBubbleFootprint_isCompact hC (b n) (s n)).measurableSet
    hIntB hSubBC] at hLe
  exact (not_lt_of_ge (hMass₀.trans hLe)) hGap₀

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_comparable_residual_charge_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_comparable_residual_charge_impossible
