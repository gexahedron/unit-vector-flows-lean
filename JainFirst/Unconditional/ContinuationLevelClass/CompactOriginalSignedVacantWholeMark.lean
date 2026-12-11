module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.CompactBoundaryPaddedChoice
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark

/-! Whole original image control on compact signed vacant bands.
The actual local windows, fixed brane and original density feed the
existing boundary localization theorem. Clean-ring exclusion supplies
padded mass; small mass alone is never used as a diameter estimate.
The same supplied readout and selected clock are retained. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy StripCompactness StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR IX
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}

private theorem compact_signed_padded_mass_of_clean_rings
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (D' : ContinuationData Ω) (top : Bool)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀)) {p : R2}
    (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ shift D' p) {x : X}
    (hx : x ∈ (if top then L₁ else L₀))
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hReal : ∀ n, (c n).im = 0)
    {parent : ℝ → X} (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top p (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top p) (shift (τ (κ n)))
          (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (τ (κ n)))).map z) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ a₀ > 0, ∃ b₀ > 0, ∀ A ≥ a₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*A/2) (2*(ρ n*b))
      let W := originalNeckProbeFootprint (boundarySourceAffine top p) (shift n) T
      W ⊆ closedStrip ∧ volume.real T +
        (∫ z in W, continuationDensity D (u (σ n)).map z) < θ := by
  rcases compact_selected_signed_padded_mass_or_strict_original_charge
    u σ shift D' top hBrane hp hData hx hc hε hρ hρ₀ hRatio hReal hParent hrParent hOut hθ with h | h
  · exact h
  · exfalso
    obtain ⟨δ,hδ,τ,z,d,hτ,_,hD,hD₀,hSmall,hLarge,hPay⟩ := h
    obtain ⟨κ,hκ,hStrip,hZero⟩ := hClean τ d hτ (fun n ↦ (hD n).2.1) hD₀ hSmall hLarge
    let B := boundarySourceAffine top p
    let W (n : ℕ) := originalNeckProbeFootprint B (shift (τ (κ n)))
      (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
    have hWm (n : ℕ) : MeasurableSet (W n) := by
      have hR : Continuous (planeRescale (c (τ (κ n))) (d (κ n))) := by
        unfold planeRescale
        fun_prop
      have hB : Continuous (fun q ↦ B q + (shift (τ (κ n)), (0 : ℝ))) :=
        (boundarySourceAffine_smooth top p).continuous.add continuous_const
      exact ((nativeBoundaryProbeRing_compact.image hR).image hB).measurableSet
    have hMass : ∀ᶠ n in atTop, δ ≤ ∫ q in W n,
        continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hPay] with n hn hPayN
      have hSub : originalNeckProbeFootprint B (shift (τ (κ n)))
          (boundaryNeckProbe (c (τ (κ n))) (z (κ n))) ⊆ W n := by
        apply image_mono
        rw [(hD (κ n)).1]
        exact native_boundary_probe_subset_fixed_rescaled_ring (hReal (τ (κ n)))
          ((hD (κ n)).1 ▸ (hD (κ n)).2.1)
      have hNonneg : ∀ᵐ q ∂volume.restrict (W n),
          0 ≤ continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
        filter_upwards [ae_restrict_mem (hWm n),
          ae_restrict_of_ae (Extraction.SmallEnergy.closedStrip_ae_le_openStrip hn)] with q hq hO
        exact (u ((σ ∘ τ ∘ κ) n)).density_nonneg (hO hq)
      exact hPayN.2.trans (setIntegral_mono_set
        ((continuationDensity_integrable_closed (u ((σ ∘ τ ∘ κ) n))).mono_set hn)
        hNonneg hSub.eventuallySubset)
    obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds hδ))).exists
    exact (not_lt_of_ge hn) hn'

/-- Each fixed pair of sufficiently deep cuts has whole-image control
near the actual outer mark, on the same original selected sequence. -/
theorem compact_selected_vacant_half_annuli_whole_mark
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (D' : ContinuationData Ω) (top : Bool)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀)) {p : R2}
    (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ shift D' p) {x : X}
    (hx : x ∈ (if top then L₁ else L₀))
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hReal : ∀ n, (c n).im = 0)
    {parent : ℝ → X} (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top p (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top p) (shift (τ (κ n)))
          (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (τ (κ n)))).map z) atTop (𝓝 0))
    {Vmark : Set X} (hMark : Vmark ∈ 𝓝 x) :
    ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
      MapsTo (selectedBubbleWindowMap u σ shift n ∘ boundarySourceAffine top p)
        (boundaryNeckHalfAnnulus (c n) (ε n*A) (ρ n*b)) Vmark := by
  classical
  let A := closedBall p 1
  let B := boundarySourceAffine top p
  let w := selectedBubbleWindowMap u σ shift
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  let e := compactNeckEuclideanReadback (E := E)
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBr
  let _ := hCmp
  obtain ⟨V,hV,hVA,hW,hEq,hNative,hTrace,hFull,_⟩ :=
    exists_compact_comparable_boundary_native_windows u σ shift D'
      top hp hData hc hρ hρ₀
  let O (n : ℕ) := ball (0 : ℂ) 1 ∩ B ⁻¹' V n
  have hBcont : Continuous B := (boundarySourceAffine_smooth top p).continuous
  obtain ⟨C,hC,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J
    (physicalGraph_horizontal (hΩ).isNondegenerate D')
    (physicalGraph_vertical_tame (hΩ).isNondegenerate D')
    (hA.prod (isCompact_univ : IsCompact (univ : Set X)))
  let formG := (graphPlaneForm C hC.ne').prod Ω
  have hΩG : formG.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  have hTame' : (U : Set (R2 × X)) ⊆
      graphTameLocus formG (SmoothAlmostComplexStructure.pullback G J) := by
    intro z hz v hv
    simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hTame z hz v hv
  let j := Prod.map (graphBoundaryLine p.2) Br.embedding
  have hj : hΩG.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod Br.model) j :=
    graphProductLabel_isLagrangian C hC.ne' p.2 (hΩ).isNondegenerate hLag
  have hcj : IsClosed (range j) :=
    graphProductLabel_closed p.2 (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
  have hrj : range j = {q : R2 | q.2 = p.2} ×ˢ (if top then L₁ else L₀) := by
    rw [show j = _ from rfl,graphProductLabel_range]
    change _ ×ˢ Br.support = _
    rw [hRange]
  have hxj : G.symm (p,x) ∈ range j := by
    change (p,x) ∈ range j
    rw [hrj]
    exact ⟨rfl,hx⟩
  have hKU' : G.symm '' (A ×ˢ (univ : Set X)) ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact hKU hq
  have he := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨η,hη,θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_signed_neck_whole_mark_control
      (hΩ).isNondegenerate D' G hΩG U hTame' hj hcj he.isEmbedding he.contMDiff
      hA (isCompact_univ : IsCompact (univ : Set X)) hKU'
      top hp (mem_closedBall_self zero_le_one) (mem_univ x) hxj hMark
  obtain ⟨a₀,ha₀,b₁,hb₁,hPadded⟩ := compact_signed_padded_mass_of_clean_rings
    u σ shift D' top ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ hp hData hx hc hε hρ hρ₀ hRatio hReal hParent hrParent hOut hClean hθ
  have hRead : Continuous e := he.contMDiff.continuous
  have hPx : Continuous (fun v : X ↦ e (p,v)) :=
    hRead.comp (continuous_const.prodMk continuous_id)
  have hPar := ((hPx.tendsto x).comp hParent).eventually (ball_mem_nhds (e (p,x)) hη)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhdsWithin_iff.1 hPar
  let b₀ := min b₁ (min r rParent)/2
  have hb₀ : 0 < b₀ := half_pos (lt_min hb₁ (lt_min hr hrParent))
  have hb₀b : b₀ < b₁ := by
    dsimp [b₀]
    linarith [min_le_left b₁ (min r rParent)]
  have hb₀r : b₀ < r := by
    dsimp [b₀]
    linarith [min_le_right b₁ (min r rParent),min_le_left r rParent]
  have hb₀p : b₀ < rParent := by
    dsimp [b₀]
    linarith [min_le_right b₁ (min r rParent),min_le_right r rParent]
  refine ⟨a₀,ha₀,b₀,hb₀,?_⟩
  intro a ha b hb
  have ha' : 0 < a := ha₀.trans_le ha
  have hb' : b ∈ Ioo 0 b₁ := ⟨hb.1,hb.2.trans hb₀b⟩
  have hNearLimit : e (p,parent b) ∈ ball (e (p,x)) η := by
    apply hrV
    refine ⟨?_,hb.1⟩
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hb.1]
    exact hb.2.trans hb₀r
  have hRad : Tendsto (fun n ↦ ((ρ n*b : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h0 : Tendsto (fun n ↦ ρ n*b) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hρ₀.mul_const b
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
  have hSum : Tendsto (fun n ↦ c n + ((ρ n*b : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [add_zero] using hc.add hRad
  have hSource : Tendsto (fun n ↦ B (c n + ((ρ n*b : ℝ) : ℂ))) atTop (𝓝 p) := by
    simpa only [Function.comp_def,B,boundarySourceAffine_zero] using (hBcont.tendsto 0).comp hSum
  have hAnchor : ∀ᶠ n in atTop,
      dist (e (B (c n + ((ρ n*b : ℝ) : ℂ)),w n (B (c n + ((ρ n*b : ℝ) : ℂ))))) (e (p,x)) < η :=
    ((hRead.tendsto (p,parent b)).comp
      (hSource.prodMk_nhds (hOut b ⟨hb.1,hb.2.trans hb₀p⟩))).eventually
        (isOpen_ball.mem_nhds hNearLimit)
  let T (n : ℕ) := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
  let K := HP ∩ closedBall (0 : ℂ) (2*b)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hWide : ∀ᶠ n in atTop, T n ⊆ O n := by
    filter_upwards [hFull K hK] with n hn z hz
    have hImage : planeRescale (c n) (ρ n) '' K =
        HP ∩ closedBall (c n) (2*(ρ n*b)) := by
      have hRadEq : ρ n*(2*b) = 2*(ρ n*b) := by ring
      simpa only [K,planeRescale,boundaryHalfPlane,smul_zero,add_zero,hRadEq] using
        (ContinuationLevelClass.positive_signed_affine_relative_half_balls
          (hReal n) (hρ n) (0 : ℂ) (2*b)).1
    have hzK : z ∈ planeRescale (c n) (ρ n) '' K := by
      rw [hImage]
      exact ⟨hz.1,mem_closedBall.2 (by simpa only [dist_eq_norm] using hz.2.2)⟩
    obtain ⟨y,hy,rfl⟩ := hzK
    exact hn hy
  have hModulus : ∀ᶠ n in atTop, ε n*a ≤ ρ n*b := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*a) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const a
    filter_upwards [h0.eventually (Iio_mem_nhds hb.1)] with n hn
    rw [show (ε n/ρ n)*a = (ε n*a)/ρ n by ring] at hn
    simpa only [mul_comm b (ρ n)] using ((div_lt_iff₀ (hρ n)).1 hn).le
  let fMap := Complex.measurableEquivRealProd.symm ∘ B
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ fMap
  have hMP : MeasurePreserving fMap :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top p)
  have hMe : MeasurableEmbedding fMap :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine top p)
  filter_upwards [hWide,hModulus,hAnchor,hPadded a ha b hb'] with n hIn hMod hAn hSmall
  have hTr (q : R2) (_hq : q ∈ V n) (hq₂ : q.2 = p.2) :
      G.symm (q,w n q) ∈ range j := by
    change (q,w n q) ∈ range j
    rw [hrj]
    exact ⟨hq₂,hTrace n q hq₂⟩
  have hStrip : MapsTo B (T n) closedStrip := fun z hz ↦
    boundarySourceAffine_mem_strip top hp le_rfl ⟨hz.1,(hIn hz).1⟩
  have hEqAE : f n =ᵐ[volume.restrict (T n)] (localContinuationDensity D' (w n) ∘ B) := by
    have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet,
      ae_restrict_of_ae hAe] with z hz hne
    have hIm : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hne)
    have hz' : B z ∈ openStrip :=
      boundarySourceAffine_mem_openStrip top hp le_rfl (hIn hz).1 hIm
    change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
      localContinuationDensity D' (w n) (B z)
    exact hNative n (B z) ⟨hz',(hIn hz).2⟩
  have hInt := (((hMP.integrable_comp_emb hMe).2
    (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := T n)).congr hEqAE
  have hIntegral : (∫ z in T n,localContinuationDensity D' (w n) (B z)) =
      ∫ z in originalNeckProbeFootprint B (shift n) (T n),
        continuationDensity D (u (σ n)).map z := by
    have hI : (∫ z in T n,localContinuationDensity D' (w n) (B z)) = ∫ z in T n,f n z := by
      simpa only [Function.comp_def] using (integral_congr_ae hEqAE).symm
    exact hI.trans (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine top p) (measurableEmbedding_boundarySourceAffine top p) hStrip)
  have hSmall' : volume.real (T n) + (∫ z in T n,localContinuationDensity D' (w n) (B z)) < θ := by
    rw [hIntegral]
    exact hSmall.2
  exact hControl (hV n) (hVA n) (hW n) (fun _ _ ↦ mem_univ _)
    (hEq n) hTr (hReal n) (mul_pos (hε n) ha') hMod hIn hAn hInt hSmall'

/-- Consume the actual clean-band gap fields and the same supplied
ordered readout on any fixed later strict clock. -/
theorem CompactOriginalSignedRootCleanBands.vacant_half_annuli_whole_mark
    {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
    {top : Bool} {p : R2} {shift : ℕ → ℝ} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (C : CompactOriginalSignedRootCleanBands P top p shift c ε ρ)
    (D' : ContinuationData Ω)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence shift D' p)
    (hc : Tendsto c atTop (𝓝 0)) (hReal : ∀ n, (c n).im = 0)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x y : X}
    (R : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top p)
      (selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ τ) (shift ∘ C.select ∘ τ))
      (c ∘ C.select ∘ τ) (fun k ↦ C.width k ∘ τ) univ (if top then L₁ else L₀) x y C.F) :
    ∀ (k : Fin C.m) (Vmark : Set X), Vmark ∈ 𝓝 (R.mark k.succ) →
      ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
        MapsTo
          (selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ τ)
            (shift ∘ C.select ∘ τ) n ∘ boundarySourceAffine top p)
          (boundaryNeckHalfAnnulus (c (C.select (τ n)))
            (C.width k.castSucc (τ n)*A) (C.width k.succ (τ n)*b)) Vmark := by
  intro k Vmark hMark
  have hK0 : k.succ ≠ 0 := Fin.succ_ne_zero _
  obtain ⟨parent,_,hParent,r,hr,hOut⟩ := R.outer k.succ hK0
  have hLocal : CompactBubbleLocalDatum u (P.subsequence ∘ C.select ∘ τ)
      (shift ∘ C.select ∘ τ) D' p :=
    (C.strict.comp hτ).tendsto_atTop.eventually hData
  apply compact_selected_vacant_half_annuli_whole_mark
    u (P.subsequence ∘ C.select ∘ τ) (shift ∘ C.select ∘ τ) D' top hBrane hp hLocal
    (R.label k.succ hK0) (hc.comp (C.strict.comp hτ).tendsto_atTop)
    (fun n ↦ C.width_pos k.castSucc (τ n)) (fun n ↦ C.width_pos k.succ (τ n))
    ((C.width_zero k.succ).comp hτ.tendsto_atTop)
    ((C.separated k.castSucc k.succ (by change k.val < k.val+1; omega)).comp hτ.tendsto_atTop)
    (fun n ↦ hReal (C.select (τ n))) hParent hr hOut ?_ hMark
  intro ψ d hψ hd hd₀ hSmall hLarge
  simpa only [Function.comp_def] using
    C.gaps k (τ ∘ ψ) d (hτ.comp hψ) hd hd₀ hSmall hLarge

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_vacant_half_annuli_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_vacant_half_annuli_whole_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.vacant_half_annuli_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.vacant_half_annuli_whole_mark
