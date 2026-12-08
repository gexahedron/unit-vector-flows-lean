module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutGeometry
public import JainFirst.Unconditional.ContinuationBubbles.TrimmedChartExhaustion
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip
import all JainFirst.LagrangianBoundaryEnergy
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Actual normalized whole-plane or signed closed-half-plane branches
supply every trimmed physical area test on the same original sequence. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 700000

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "L" => Complex.equivRealProdCLM
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))

/-- One rescaling pays all compact subsets of its actual source, not a
chosen test sequence. In particular every trimmed packing test is paid. -/
def NativeCompactFootprintReadback
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (C : ℕ → ℂ) (r : ℕ → ℝ) (v : ℂ → M) (S : Set ℂ) : Prop :=
  ∀ A : Set ℂ, IsCompact A → A ⊆ S →
    (∀ᶠ n in atTop, physicalBubbleFootprint (C n) (r n) A ⊆ closedStrip) ∧
    Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint (C n) (r n) A,
      continuationDensity D (u (σ n)).map q)
      atTop (𝓝 (∫ z in A, boundaryAreaDensity form v S z))

/-- The charge of every compact test survives an additional common
selection, including its genuine source subset and exact physical area. -/
theorem NativeCompactFootprintReadback.refine
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
    {C : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ}
    (h : NativeCompactFootprintReadback u σ C r v S) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NativeCompactFootprintReadback u (σ ∘ ρ) (C ∘ ρ) (r ∘ ρ) v S := by
  intro A hA hAS
  obtain ⟨hS,hMass⟩ := h A hA hAS
  exact ⟨hρ.tendsto_atTop.eventually hS,hMass.comp hρ.tendsto_atTop⟩

/-- Direct readback for the compact tests in the physical packing. -/
theorem NativeCompactFootprintReadback.trimmed
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
    {C : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ}
    (h : NativeCompactFootprintReadback u σ C r v S) (hS : IsClosed S) (Z : Finset ℂ) (m : ℕ) :
    (∀ᶠ n in atTop, physicalBubbleFootprint (C n) (r n) (trimmedBubbleDomain S Z m) ⊆ closedStrip) ∧
    Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint (C n) (r n) (trimmedBubbleDomain S Z m),
      continuationDensity D (u (σ n)).map q) atTop
      (𝓝 (∫ z in trimmedBubbleDomain S Z m, boundaryAreaDensity form v S z)) :=
  h _ (trimmedBubbleDomain_isCompact hS Z m) (fun _ hz ↦ hz.1.1)

private theorem selected_affine_limit_source
    (G : Gauge) (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (a : ℕ → ℝ) {S : Set ℂ} {g : ℕ → ℂ → ℂ} {z₀ : ℂ}
    (hg : ∀ z, Tendsto (fun n ↦ g n z) atTop (𝓝 z₀))
    {Γ : ℂ → R2 × M} {e : R2 × M → Y} (he : IsEmbedding e)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ selectedWindowGaugedComplexGraph G u σ a n ∘ g n) (e ∘ Γ) atTop S) :
    ∀ z ∈ S, (G (Γ z)).1 = L z₀ := by
  intro z hz
  have ha : Tendsto (fun n ↦ selectedWindowGaugedComplexGraph G u σ a n (g n z))
      atTop (𝓝 (Γ z)) := he.isInducing.tendsto_nhds_iff.2 (hVal.tendsto_at hz)
  have h := ((continuous_fst.comp G.contMDiff.continuous).tendsto _).comp ha
  have hh := (Complex.equivRealProdCLM.continuous.tendsto _).comp (hg z)
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall fun n ↦
    congrArg Prod.fst (selectedWindowGaugedComplexGraph_recover G u σ a n (g n z)))) hh

private theorem eventually_selected_affine_window {c : ℕ → ℂ} {r : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hr : Tendsto r atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop, MapsTo (aff (c n) (r n)) (ball 0 R) (ball z₀ 1) := by
  filter_upwards [affineFootprint_child_subset_eventually (a := z₀)
    (B := ball (0 : ℂ) R) isBounded_ball hc hr one_pos] with n hn z hz
  exact hn ⟨z,hz,by simp only [StableExtraction.planeRescale,Complex.real_smul]⟩

variable [FiniteDimensional ℝ E]

/-- Every compact subset of an actual full-plane branch has the original
physical area limit at its literal source centre. The two infinite
normalized edge distances supply clearance, without a global autonomy
assumption on the prelimit strips. -/
theorem native_plane_rescaling_compact_footprints
    (G : Gauge) (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hNative : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ ball z₀ 1,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z))
    {Γ : ℂ → R2 × M} (hΓ : ContMDiff Ic Ig ∞ Γ)
    (hCR : ∀ z, mfderiv Ic Ig Γ z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
        (Γ z) (mfderiv Ic Ig Γ z (1 : ℂ)))
    {e : R2 × M → Y} (he : IsEmbedding e)
    (hVal : TendstoLocallyUniformly
      (fun n ↦ e ∘ selectedWindowGaugedComplexGraph G u σ a n ∘ aff (c n) (ε n))
      (e ∘ Γ) atTop)
    (hJets : ∀ q, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1
        (extChartAt Ig q ∘ selectedWindowGaugedComplexGraph G u σ a n ∘ aff (c n) (ε n)))
      (iteratedFDeriv ℝ 1 (extChartAt Ig q ∘ Γ)) atTop
      (Γ ⁻¹' (extChartAt Ig q).source)) :
    NativeCompactFootprintReadback u σ (fun n ↦ (a n : ℂ) + c n) ε (fun z ↦ (G (Γ z)).2) univ := by
  intro A hA hAS
  have hMaps (R : ℝ) : ∀ᶠ n in atTop,
      MapsTo (aff (c n) (ε n)) (univ ∩ ball 0 R) (complexStrip ∩ ball z₀ 1) := by
    filter_upwards [eventually_planeAffine_maps_openStrip hε hb ht R,
      eventually_selected_affine_window hc hε₀ R] with n hn hn' z hz
    exact ⟨Ioo_subset_Icc_self (hn (ball_subset_closedBall hz.2)),hn' hz.2⟩
  have hInside (z : ℂ) : ∀ᶠ n in atTop, aff (c n) (ε n) z ∈ SO :=
    (eventually_planeAffine_maps_openStrip hε hb ht ‖z‖).mono fun n hn ↦
      hn (mem_closedBall_zero_iff.2 le_rfl)
  have hSource := selected_affine_limit_source G u σ a
    (tendsto_planeAffine c ε hc hε₀) he (hVal.tendstoLocallyUniformlyOn (s := univ))
  apply tendsto_selected_native_affineFootprint_area G hf D' u σ a uniqueDiffOn_univ hA hAS
    (fun n ↦ (hε n).ne') hMaps (Eventually.of_forall fun z ↦ ⟨univ_mem,hInside z⟩)
    hNative hΓ.contMDiffOn hSource (fun z _ ↦ by simpa only [mfderivWithin_univ] using hCR z) he
    hVal.tendstoLocallyUniformlyOn
  intro q
  simpa only [univ_inter,iteratedFDerivWithin_univ] using hJets q

/-- A signed closed half-plane uses the original left/right source chart
and its literal edge; the real edge is ignored only by Lebesgue measure.
All compact test integrals converge to those of the actual physical
disc on the half-plane, with the upper rotation retained. -/
theorem native_boundary_rescaling_compact_footprints
    (G : Gauge) (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (top : Bool) {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) {b : ℝ}
    (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hNative : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ ball z₀ 1,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z))
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ HP)
    (hCR : ∀ z ∈ HP, mfderivWithin Ic Ig Γ HP z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
        (Γ z) (mfderivWithin Ic Ig Γ HP z (1 : ℂ)))
    {e : R2 × M → Y} (he : IsEmbedding e)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ selectedWindowGaugedComplexGraph G u σ a n ∘ boundaryAffine top (c n).re (ε n))
      (e ∘ Γ) atTop HP)
    (hJets : ∀ q, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1
        (extChartAt Ig q ∘ selectedWindowGaugedComplexGraph G u σ a n ∘
          boundaryAffine top (c n).re (ε n)) HP)
      (iteratedFDerivWithin ℝ 1 (extChartAt Ig q ∘ Γ) HP) atTop
      (HP ∩ Γ ⁻¹' (extChartAt Ig q).source)) :
    let cs (n : ℕ) : ℂ := ((c n).re : ℂ) + if top then Complex.I else 0
    let rs (n : ℕ) : ℝ := if top then -ε n else ε n
    NativeCompactFootprintReadback u σ (fun n ↦ (a n : ℂ) + cs n) rs (fun z ↦ (G (Γ z)).2) HP := by
  let cs (n : ℕ) : ℂ := ((c n).re : ℂ) + if top then Complex.I else 0
  let rs (n : ℕ) : ℝ := if top then -ε n else ε n
  have hAffine (n : ℕ) : boundaryAffine top (c n).re (ε n) = aff (cs n) (rs n) :=
    boundaryAffine_eq_signed_planeRescale _ _ _
  have hLim := (boundaryAffine_original_attaching_point top hc hε hε₀ hGap).2
  have hcs : Tendsto cs atTop (𝓝 z₀) := by
    apply (hLim 0).congr'
    exact Eventually.of_forall fun n ↦ by
      change boundaryAffine top (c n).re (ε n) 0 = cs n
      rw [hAffine]
      simp [StableExtraction.planeRescale]
  have hrs : Tendsto rs atTop (𝓝 0) := by
    cases top
    · exact hε₀
    · simpa only [rs,ite_true,neg_zero] using hε₀.neg
  have hrNE (n : ℕ) : rs n ≠ 0 := by cases top <;> simpa [rs] using (hε n).ne'
  have hMaps (R : ℝ) : ∀ᶠ n in atTop,
      MapsTo (aff (cs n) (rs n)) (HP ∩ ball 0 R) (complexStrip ∩ ball z₀ 1) := by
    have hR : Tendsto (fun n ↦ ε n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε₀.mul_const R
    have hSmall : ∀ᶠ n in atTop, ε n * R ≤ 1 :=
      hR.eventually (Iic_mem_nhds (zero_lt_one' ℝ))
    filter_upwards [hSmall,eventually_selected_affine_window hcs hrs R] with n hn hn' z hz
    exact ⟨hAffine n ▸ boundaryAffine_mem_strip top (c n).re (hε n).le hn
      ⟨hz.1,ball_subset_closedBall hz.2⟩,hn' hz.2⟩
  have hSource := selected_affine_limit_source G u σ a hLim he hVal
  change NativeCompactFootprintReadback u σ (fun n ↦ (a n : ℂ) + cs n) rs (fun z ↦ (G (Γ z)).2) HP
  intro A hA hAS
  have hInt : ∀ᵐ z ∂volume.restrict A, HP ∈ 𝓝 z ∧ ∀ᶠ n in atTop, aff (cs n) (rs n) z ∈ SO := by
    have hNe : ∀ᵐ z ∂volume.restrict A, z.im ≠ 0 :=
      ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero
    filter_upwards [ae_restrict_mem hA.measurableSet,hNe] with z hz hne
    have hpos : 0 < z.im := lt_of_le_of_ne (hAS hz) (Ne.symm hne)
    refine ⟨mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hpos)
      (fun _ (h : 0 < _) ↦ h.le),?_⟩
    simpa only [hAffine,mem_preimage] using boundaryAffine_eventually_interior (c := c) top hε hε₀ hpos
  have hDiff : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  apply tendsto_selected_native_affineFootprint_area G hf D' u σ a
    hDiff hA hAS hrNE hMaps hInt hNative hΓ hSource hCR he
  · simpa only [hAffine] using hVal
  · simpa only [hAffine] using hJets

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.trimmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.trimmed

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_plane_rescaling_compact_footprints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_plane_rescaling_compact_footprints

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_rescaling_compact_footprints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_rescaling_compact_footprints

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.refine
