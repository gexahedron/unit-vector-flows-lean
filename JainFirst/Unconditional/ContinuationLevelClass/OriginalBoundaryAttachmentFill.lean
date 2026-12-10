module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeSignedHalfDiscWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRelativeHalfBallsAffine
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalWholeMarkConvergence
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Order.Interval.Set.Infinite
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! Fill unrepresented finite attachments of actual original boundary charts.
The original native no-atom estimate and one fixed good sample control
whole relative neighborhoods. Signed labels, maps and clock are retained. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction ContinuationEndWindowPassage
  ContinuationCentralEquationPassage ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ir" => 𝓘(ℝ,R2)
local notation "HP" => boundaryHalfPlane

private theorem boundary_fill_compact_affine_collapse
    {c : ℕ → ℂ} {d : ℕ → ℝ} {O : Set ℂ}
    (hO : O ∈ 𝓝 (0 : ℂ)) (hc : Tendsto c atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) {T : Set ℂ} (hT : IsCompact T) :
    ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) T O := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1 hO
  filter_upwards [eventually_footprint_subset_ball hc hd hT hr] with n hn z hz
  exact hsub (hn ⟨z,hz,rfl⟩)

private theorem boundary_fill_good_point
    (Z : Finset ℂ) {z : ℂ} (hz : z ∈ HP) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ HP ∩ ball z r, y ∉ Z := by
  let f (t : ℝ) : ℂ := z+t • Complex.I
  have hf : Injective f := by
    intro t s h
    have h' := congrArg Complex.im h
    simpa only [f,Complex.add_im,Complex.smul_im,Complex.I_im,
      smul_eq_mul,mul_one,add_right_inj] using h'
  have hInf : (f '' Ioo (0 : ℝ) r).Infinite := (Set.Ioo_infinite hr).image hf.injOn
  obtain ⟨y,⟨t,ht,rfl⟩,hy⟩ := hInf.exists_notMem_finset Z
  refine ⟨f t,⟨?_,?_⟩,hy⟩
  · change 0 ≤ (z+t • Complex.I).im
    simp only [Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
    exact add_nonneg hz ht.1.le
  · rw [mem_ball,dist_eq_norm]
    change ‖z+t • Complex.I-z‖ < r
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_of_pos ht.1]
    exact ht.2

private theorem boundary_fill_terminal_confined
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D' : ContinuationData form} {q : R2}
    {lo hi K : Set M} {f : ℂ → M} {S : Set ℂ}
    (T : FrozenPayloadOnChart D' q lo hi K f S) : MapsTo f S K := by
  exact T.original_root_ray_confined.1

section HalfDisc

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

private theorem original_boundary_small_mass_whole_neighborhood
    (hf : form.IsSymplectic)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData form) (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u σ shift n z).1 = L z)
    {j : N → M} (hLag : hf.isNondegenerate.IsLagrangianEmbedding I' j)
    (hClosed : IsClosed (range j))
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff Ig 𝓘(ℝ,W) ∞ e)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) closedStrip K)
    (hData : SelectedBubbleGraphInput hf.isNondegenerate D' G u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ x ∈ ball q 1, x.2 = q.2 →
      (G.symm (x,selectedBubbleWindowMap u σ shift n x)).2 ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (Z : Finset ℂ) {f : ℂ → M} (hfCont : ContinuousOn f HP)
    (hVal : ∀ y ∈ HP \ (Z : Set ℂ), Tendsto (fun n ↦
      selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (planeRescale (c n) (d n) y))) atTop (𝓝 (f y)))
    {z₀ : ℂ} (hz₀ : z₀ ∈ HP) (hx : f z₀ ∈ K)
    (hMass : ∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ y in HP ∩ closedBall z₀ r, (d n)^2 *
        selectedShiftedBubbleDensity u σ shift n
          (LInv (boundarySourceAffine top q (planeRescale (c n) (d n) y)))) < θ) :
    ∀ Vmark ∈ 𝓝 (f z₀), ∃ r > 0, ∀ᶠ n in atTop,
      MapsTo (fun y ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (planeRescale (c n) (d n) y)))
        (HP ∩ ball z₀ r) Vmark := by
  classical
  intro Vmark hMark
  let A := closedBall q 1
  let V := ball q 1
  let B := boundarySourceAffine top q
  let O := ball (0 : ℂ) 1 ∩ B ⁻¹' V
  let w := selectedBubbleWindowMap u σ shift
  let fMap : ℂ → ℂ := Complex.measurableEquivRealProd.symm ∘ B
  let density (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ fMap
  have hV : IsOpen V := isOpen_ball
  have hVA : V ⊆ A := ball_subset_closedBall
  have hBc : Continuous B := (boundarySourceAffine_smooth top q).continuous
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage hBc)
  have hOne : (0 : ℂ) ∈ O := by
    refine ⟨mem_ball_self one_pos,?_⟩
    change B 0 ∈ V
    rw [show B 0 = q from boundarySourceAffine_zero top q]
    exact mem_ball_self one_pos
  obtain ⟨C,hC,U,hKU,htame⟩ := hData.tame_neighborhood
  let Ωg := (graphPlaneForm C hC.ne').prod form
  have hΩg : Ωg.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hf
  let jG := Prod.map (graphBoundaryLine q.2) j
  have hLG : hΩg.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' q.2 hf.isNondegenerate hLag
  have hCG : IsClosed (range jG) := graphProductLabel_closed q.2 hClosed
  have hTr (n : ℕ) (x : R2) (hxe : x.2 = q.2)
      (hxj : (G.symm (x,w n x)).2 ∈ range j) : G.symm (x,w n x) ∈ range jG := by
    rw [show range jG = {a : R2 | a.2 = q.2} ×ˢ range j from graphProductLabel_range q.2 j]
    have hF : (G.symm (x,w n x)).1 = x := by
      have h := hFirst n (LInv x)
      change (G.symm (L (LInv x),w n (L (LInv x)))).1 = L (LInv x) at h
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using h
    exact ⟨by simpa only [Set.mem_ofPred_eq,hF] using hxe,hxj⟩
  obtain ⟨margin,hmargin,θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_signed_half_disc_whole_mark_control
      hf.isNondegenerate D' G hΩg U htame hLG hCG he heS
      (isCompact_closedBall q 1) hK hKU top hq (mem_closedBall_self zero_le_one) hx hMark
  obtain ⟨r,hr,hSmallMass⟩ := hMass (θ/2) (half_pos hθ)
  let T := HP ∩ closedBall z₀ r
  let Tn (n : ℕ) := planeRescale (c n) (d n) '' T
  have hPH : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hTc : IsCompact T := (isCompact_closedBall z₀ r).inter_left hPH
  have hTnc (n : ℕ) : IsCompact (Tn n) := isCompact_affineFootprint hTc (c n) (d n)
  have hTn (n : ℕ) (hn : 0 < d n) :
      Tn n = HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n*r) := by
    simpa only [Tn,T,planeRescale,boundaryHalfPlane] using
      (ContinuationLevelClass.positive_signed_affine_relative_half_balls (hcR n) hn z₀ r).1
  have hOpen (n : ℕ) (hn : 0 < d n) :
      planeRescale (c n) (d n) '' (HP ∩ ball z₀ (r/2)) =
        HP ∩ ball (planeRescale (c n) (d n) z₀) (d n*r/2) := by
    simpa only [planeRescale,boundaryHalfPlane,mul_div_assoc] using
      (ContinuationLevelClass.positive_signed_affine_relative_half_balls (hcR n) hn z₀ (r/2)).2
  have hInside : ∀ᶠ n in atTop, Tn n ⊆ O :=
    (boundary_fill_compact_affine_collapse (hO.mem_nhds hOne) hc hd₀ hTc).mono
      (fun _ hn z ⟨y,hy,heq⟩ ↦ heq ▸ hn hy)
  have hVol : ∀ᶠ n in atTop, volume.real (Tn n) = (d n)^2*volume.real T := by
    filter_upwards [hd] with n hn
    have h := integral_affineFootprint hTc.measurableSet (c n) hn.ne' (fun _ ↦ (1:ℝ))
    simpa only [Tn,planeRescale,StripCompactness.affineFootprint,mul_one,one_mul,setIntegral_const,
      smul_eq_mul,mul_comm] using h
  have hVol₀ : Tendsto (fun n ↦ volume.real (Tn n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (d n)^2*volume.real T) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
        (hd₀.pow 2).mul_const (volume.real T)
    exact h.congr' (Filter.Eventually.mono hVol fun _ hn ↦ hn.symm)
  have hMP : MeasurePreserving fMap :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top q)
  have hMe : MeasurableEmbedding fMap :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine top q)
  have hAt {x : R2} (hx : x ∈ openStrip) (hxa : x ∈ A) :
      LInv x ∈ (Complex.im ⁻¹' Ioo (0 : ℝ) 1) ∩ L ⁻¹' A := by
    refine ⟨?_,?_⟩
    · change (L (LInv x)).2 ∈ Ioo (0 : ℝ) 1
      rwa [Complex.equivRealProdCLM.apply_symm_apply]
    · change L (LInv x) ∈ A
      rwa [Complex.equivRealProdCLM.apply_symm_apply]
  have hPrepare : ∀ᶠ n in atTop,
      IntegrableOn (localContinuationDensity D' (w n) ∘ B) (Tn n) ∧
        (∫ t in Tn n, localContinuationDensity D' (w n) (B t)) =
          ∫ y in T, (d n)^2 * selectedShiftedBubbleDensity u σ shift n
            (LInv (B (planeRescale (c n) (d n) y))) := by
    filter_upwards [hd,hInside,hData.native] with n hn hIn hNative
    have hHalf : Tn n ⊆ HP := by
      rw [hTn n hn]
      exact inter_subset_left
    have hEqAE : density n =ᵐ[volume.restrict (Tn n)]
        (localContinuationDensity D' (w n) ∘ B) := by
      have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      filter_upwards [ae_restrict_mem (hTnc n).measurableSet,ae_restrict_of_ae hAe] with z hz hne
      have hIm : 0 < z.im := lt_of_le_of_ne (hHalf hz) (Ne.symm hne)
      have hz' : B z ∈ openStrip :=
        boundarySourceAffine_mem_openStrip top hq le_rfl (hIn hz).1 hIm
      change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
        localContinuationDensity D' (w n) (B z)
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
        (hNative _ (hAt hz' (hVA (hIn hz).2))).2
    refine ⟨(((hMP.integrable_comp_emb hMe).2
      (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := Tn n)).congr hEqAE,?_⟩
    have hIntegral :
        (∫ t in Tn n, localContinuationDensity D' (w n) (B t)) =
          ∫ t in Tn n, density n t := by
      simpa only [Function.comp_def] using (integral_congr_ae hEqAE).symm
    refine hIntegral.trans ?_
    have hMap (x : R2) : Complex.measurableEquivRealProd.symm x = LInv x := rfl
    simpa only [Tn,planeRescale,StripCompactness.affineFootprint,density,fMap,
      Function.comp_apply,hMap] using
      integral_affineFootprint hTc.measurableSet (c n) hn.ne' (density n)
  let limitGraph (y : ℂ) := e (G.symm (q,f y))
  have hRead : Continuous (fun x : R2 × M ↦ e (G.symm x)) :=
    heS.continuous.comp G.symm.contMDiff.continuous
  have hLimitCont : ContinuousOn limitGraph HP :=
    hRead.comp_continuousOn (continuousOn_const.prodMk hfCont)
  obtain ⟨a,ha,hNearLimit⟩ := Metric.continuousWithinAt_iff.1
    (hLimitCont z₀ hz₀) (margin/2) (half_pos hmargin)
  obtain ⟨y,hy,hyZ⟩ := boundary_fill_good_point Z hz₀ (lt_min (half_pos hr) ha)
  have hySmall : y ∈ HP ∩ ball z₀ (r/2) :=
    ⟨hy.1,ball_subset_ball (min_le_left _ _) hy.2⟩
  have hLimitNear : dist (limitGraph y) (limitGraph z₀) < margin/2 :=
    hNearLimit hy.1 ((mem_ball.1 hy.2).trans_le (min_le_right _ _))
  have hCentre₀ : Tendsto (fun n ↦ planeRescale (c n) (d n) y) atTop (𝓝 0) := by
    simpa only [planeRescale,zero_smul,add_zero] using hc.add (hd₀.smul_const y)
  have hSource : Tendsto (fun n ↦ B (planeRescale (c n) (d n) y)) atTop (𝓝 q) := by
    simpa only [Function.comp_def,B,boundarySourceAffine_zero] using (hBc.tendsto 0).comp hCentre₀
  have hAnchor : Tendsto (fun n ↦ e (G.symm
      (B (planeRescale (c n) (d n) y),w n (B (planeRescale (c n) (d n) y)))))
      atTop (𝓝 (limitGraph y)) :=
    (hRead.tendsto (q,f y)).comp (hSource.prodMk_nhds (hVal y ⟨hy.1,hyZ⟩))
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hd,hInside,hData.native,hTrace,hPrepare,hSmallMass,
    hVol₀.eventually (Iio_mem_nhds (half_pos hθ)),
    hAnchor.eventually (ball_mem_nhds _ (half_pos hmargin))]
      with n hn hIn hNative hTraceN hPrep hMassN hVolN hAnchorN z hz
  have hEq (x : R2) (hx : x ∈ openStrip ∩ V) : LocalContinuationEquation D' (w n) x := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (hNative _ (hAt hx.1 (hVA hx.2))).1
  have hTrace' (x : R2) (hx : x ∈ V) (hxq : x.2 = q.2) :
      G.symm (x,w n x) ∈ range jG :=
    hTr n x hxq (hTraceN x hx hxq)
  have hSample : planeRescale (c n) (d n) y ∈
      HP ∩ ball (planeRescale (c n) (d n) z₀) (d n*r/2) := by
    rw [← hOpen n hn]
    exact mem_image_of_mem _ hySmall
  have hNear : dist (e (G.symm
      (B (planeRescale (c n) (d n) y),w n (B (planeRescale (c n) (d n) y)))))
      (e (G.symm (q,f z₀))) < margin := by
    change dist (e (G.symm
      (B (planeRescale (c n) (d n) y),w n (B (planeRescale (c n) (d n) y)))))
      (limitGraph z₀) < margin
    have h := dist_triangle
      (e (G.symm (B (planeRescale (c n) (d n) y),w n (B (planeRescale (c n) (d n) y)))))
      (limitGraph y) (limitGraph z₀)
    linarith [mem_ball.1 hAnchorN]
  have hInt := hPrep.1
  have hSmall : volume.real (Tn n) +
      (∫ t in Tn n, localContinuationDensity D' (w n) (B t)) < θ := by
    rw [hPrep.2]
    dsimp only [T]
    linarith only [hMassN,hVolN]
  have hDomain : HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n*r) ⊆ O := by
    rw [← hTn n hn]
    exact hIn
  rw [hTn n hn] at hInt hSmall
  have hMap := hControl hV hVA
    (((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left)
    ((hConf n).mono_left inter_subset_left) hEq hTrace'
    (c := planeRescale (c n) (d n) z₀) (a := planeRescale (c n) (d n) y) (r := d n*r)
    (mul_pos hn hr) hDomain hSample hNear hInt hSmall
  apply hMap
  rw [← hOpen n hn]
  exact mem_image_of_mem _ hz

end HalfDisc

section Actual

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]


/-- An unrepresented attachment of the exact signed boundary chart has
whole original neighborhoods entering its completed terminal value. -/
theorem frozen_actual_boundary_whole_neighborhood_of_no_old_descendant
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N) {site : ℂ} (hSite : site ∈ P.attachment parent)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (top : Bool) (hEdge : (hActual.shapes.shape parent).edge = some top)
    (hSiteDomain : site ∈ P.domain parent)
    (hNoDescendant : ¬ ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 site) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0))
    :
    ∀ Vmark ∈ 𝓝 (P.map parent site), ∃ r > 0, ∀ᶠ n in atTop,
      MapsTo (nativeOriginalPhysicalAffineMap u P.subsequence
        (P.center parent) (P.scale parent) n) (P.domain parent ∩ ball site r) Vmark := by
  classical
  let root := Q.root parent
  let q := p root
  let shift := a (level root) ∘ R.select
  let c (n : ℕ) : ℂ := if top then
    ((q.1-((P.center parent n).re-shift n) : ℝ) : ℂ)
    else ((((P.center parent n).re-shift n)-q.1 : ℝ) : ℂ)
  let d (n : ℕ) : ℝ := if top then -P.scale parent n else P.scale parent n
  let B := boundarySourceAffine top q
  let w := selectedBubbleWindowMap u P.subsequence shift
  have hDomain : P.domain parent = HP := by
    simpa only [hEdge,compactRootDomain] using (hActual.shapes.shape parent).domain_eq
  have hz : site ∈ HP := hDomain ▸ hSiteDomain
  have hAnchor := hActual.shapes.anchors.anchor parent
  have hLiteral := (hActual.shapes.shape parent).literalEdge top hEdge
  have hSign := (hActual.shapes.shape parent).signedEdge top hEdge
  have hIm : Tendsto (fun n ↦ (P.center parent n).im) atTop (𝓝 q.2) := by
    have h := (Complex.continuous_im.tendsto (LInv q)).comp hAnchor.1
    simpa only [Function.comp_def,Complex.sub_im,Complex.ofReal_im,sub_zero,
      Complex.equivRealProdCLM_symm_apply_im] using h
  have hConst : Tendsto (fun n ↦ (P.center parent n).im) atTop
      (𝓝 (if top then (1 : ℝ) else 0)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono hLiteral fun _ hn ↦ hn.symm)
  have hqTop : q.2 = if top then 1 else 0 := tendsto_nhds_unique hIm hConst
  have hRe : Tendsto (fun n ↦ (P.center parent n).re-shift n) atTop (𝓝 q.1) := by
    have h := (Complex.continuous_re.tendsto (LInv q)).comp hAnchor.1
    simpa only [shift,Function.comp_def,Complex.sub_re,Complex.ofReal_re,
      Complex.equivRealProdCLM_symm_apply_re] using h
  have hc : Tendsto c atTop (𝓝 0) := by
    cases top
    · have h : Tendsto (fun n ↦ ((P.center parent n).re-shift n)-q.1) atTop (𝓝 0) := by
        simpa only [sub_self] using hRe.sub_const q.1
      exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
    · have h : Tendsto (fun n ↦ q.1-((P.center parent n).re-shift n)) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ q.1) atTop (𝓝 q.1)).sub hRe
      exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
  have hcR (n : ℕ) : (c n).im = 0 := by
    cases top <;> simp only [c,ite_false,ite_true,Complex.ofReal_im,Bool.false_eq_true]
  have hd : ∀ᶠ n in atTop, 0 < d n := by
    cases top
    · simpa only [d,Bool.false_eq_true,ite_false] using hSign
    · simpa only [d,ite_true,neg_pos] using hSign
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    cases top
    · exact hAnchor.2
    · simpa only [d,ite_true,neg_zero] using hAnchor.2.neg
  have hdSq (n : ℕ) : (d n)^2 = (P.scale parent n)^2 := by
    cases top <;> simp only [d,Bool.false_eq_true,ite_false,ite_true,neg_sq]
  have hBase : ∀ᶠ n in atTop, LInv (B (c n))+(shift n : ℂ) = P.center parent n := by
    filter_upwards [hLiteral] with n hn
    cases top
    · apply Complex.ext
      · change q.1+(((P.center parent n).re-shift n)-q.1)+shift n = (P.center parent n).re
        ring
      · change q.2+0+0 = (P.center parent n).im
        simpa only [add_zero] using hqTop.trans hn.symm
    · apply Complex.ext
      · change q.1+-(q.1-((P.center parent n).re-shift n))+shift n = (P.center parent n).re
        ring
      · change q.2+-0+0 = (P.center parent n).im
        simpa only [neg_zero,add_zero] using hqTop.trans hn.symm
  have hCoord : ∀ᶠ n in atTop, ∀ y : ℂ,
      LInv (B (planeRescale (c n) (d n) y))+(shift n : ℂ) =
        planeRescale (P.center parent n) (P.scale parent n) y := by
    filter_upwards [hBase] with n hn y
    have hComp := congrFun (boundarySourceAffine_comp_planeRescale top q (c n) (d n)) y
    dsimp only [Function.comp_apply] at hComp
    have hScale : (if top then -d n else d n) = P.scale parent n := by
      cases top <;> simp only [d,Bool.false_eq_true,ite_false,ite_true,neg_neg]
    change LInv (boundarySourceAffine top q (planeRescale (c n) (d n) y)) +
      (shift n : ℂ) = planeRescale (P.center parent n) (P.scale parent n) y
    rw [hComp,Complex.equivRealProdCLM.symm_apply_apply,hScale]
    dsimp only [planeRescale]
    calc
      _ = (LInv (B (c n))+(shift n : ℂ))+(P.scale parent n) • y := by abel
      _ = _ := by rw [hn]
  have hValueEq : ∀ᶠ n in atTop, ∀ y : ℂ,
      w n (B (planeRescale (c n) (d n) y)) =
        nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent) n y := by
    filter_upwards [hCoord] with n hn y
    dsimp only [w]
    rw [selectedBubbleWindowMap_eq]
    change stripMap (u (P.subsequence n)).map
      (B (planeRescale (c n) (d n) y)+(shift n,0)) =
      stripMap (u (P.subsequence n)).map (L (planeRescale (P.center parent n) (P.scale parent n) y))
    apply congrArg (stripMap (u (P.subsequence n)).map)
    have h := congrArg L (hn y)
    have hReal : L (shift n : ℂ) = (shift n,0) := by
      simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    simpa only [map_add,Complex.equivRealProdCLM.apply_symm_apply,hReal] using h
  have hVal : ∀ y ∈ HP \ (P.attachment parent : Set ℂ),
      Tendsto (fun n ↦ w n (B (planeRescale (c n) (d n) y))) atTop (𝓝 (P.map parent y)) := by
    intro y hy
    have hy' : y ∈ P.domain parent \ (P.attachment parent : Set ℂ) := by
      simpa only [hDomain] using hy
    apply ((hActual.maps parent).values.tendsto_at hy').congr'
    exact hValueEq.mono fun n hn ↦ (hn y).symm
  have hMass : ∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ y in HP ∩ closedBall site r, (d n)^2 * selectedShiftedBubbleDensity u P.subsequence shift n
        (LInv (B (planeRescale (c n) (d n) y)))) < θ := by
    intro θ hθ
    obtain ⟨r,hr,hMass⟩ := frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant
      hf gap Q R hMax hActual parent hSite G he₀ he₀' he he' hReadS hLag₀ hLag₁
      hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB hNoDescendant HP θ hθ
    refine ⟨r,hr,?_⟩
    filter_upwards [hMass,hCoord] with n hn hcn
    simpa only [selectedShiftedBubbleDensity,hcn,hdSq,affineDensityPullback] using hn
  let eE : R2 × M → EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := toEuclidean ∘ e
  have heE : IsEmbedding eE := (toEuclidean (E := W)).toHomeomorph.isEmbedding.comp he.isEmbedding
  have heES : ContMDiff Ig 𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ∞ eE :=
    (toEuclidean (E := W)).contDiff.contMDiff.comp he'.contMDiff
  have hfCont : ContinuousOn (P.map parent) HP := by
    simpa only [hDomain] using (Q.terminal parent).continuousOn_affine
  have hValueK : P.map parent site ∈ K' (Q.root parent) :=
    boundary_fill_terminal_confined (Q.terminal parent) hSiteDomain
  have hTraceAt : ∀ᶠ n in atTop, ∀ x ∈ ball q 1, x.2 = q.2 →
      ((x.2 = 0 → (G.symm (x,w n x)).2 ∈ range j₀) ∧
       (x.2 = 1 → (G.symm (x,w n x)).2 ∈ range j₁)) := by
    filter_upwards [hTrace] with n hn x hx hxq
    have hxS : x ∈ closedStrip := by
      change x.2 ∈ Icc (0 : ℝ) 1
      rw [hxq,hqTop]
      cases top <;> norm_num
    have hzS : LInv x ∈ complexStrip ∩ L ⁻¹' ball q 1 := by
      refine ⟨?_,?_⟩
      · have hxI : x.2 ∈ Icc (0 : ℝ) 1 := hxS
        simpa only [complexStrip,Set.mem_ofPred_eq,Complex.equivRealProdCLM_symm_apply_im] using hxI
      · change L (LInv x) ∈ ball q 1
        rwa [Complex.equivRealProdCLM.apply_symm_apply]
    have hh := hn (LInv x) hzS
    simpa only [selectedWindowGaugedComplexGraph,fixedPhysicalGraph,Function.comp_apply,
      Complex.equivRealProdCLM.apply_symm_apply,Complex.equivRealProdCLM_symm_apply_im] using hh
  have hWhole : ∀ Vmark ∈ 𝓝 (P.map parent site), ∃ r > 0, ∀ᶠ n in atTop,
      MapsTo (fun y ↦ w n (B (planeRescale (c n) (d n) y)))
        (HP ∩ ball site r) Vmark := by
    cases top
    · exact original_boundary_small_mass_whole_neighborhood hf u P.subsequence shift (D' root) G
        hFirst hLag₀ hClosed₀ heE heES false hqTop hK hConf hInput
        (hTraceAt.mono fun n hn x hx hxq ↦ (hn x hx hxq).1 (hxq.trans hqTop))
        hc hcR hd hd₀ (P.attachment parent) hfCont hVal hz hValueK hMass
    · exact original_boundary_small_mass_whole_neighborhood hf u P.subsequence shift (D' root) G
        hFirst hLag₁ hClosed₁ heE heES true hqTop hK hConf hInput
        (hTraceAt.mono fun n hn x hx hxq ↦ (hn x hx hxq).2 (hxq.trans hqTop))
        hc hcR hd hd₀ (P.attachment parent) hfCont hVal hz hValueK hMass
  intro Vmark hMark
  obtain ⟨r,hr,hMap⟩ := hWhole Vmark hMark
  refine ⟨r,hr,?_⟩
  filter_upwards [hMap,hValueEq] with n hn heq y hy
  rw [← heq y]
  exact hn ⟨hDomain ▸ hy.1,hy.2⟩

/-- The same original boundary rescalings converge locally uniformly
after removing only sites with a represented smaller old chart.
Harmless finite exceptions are filled without another selection. -/
theorem frozen_actual_boundary_values_away_from_represented_sites
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (top : Bool) (hEdge : (hActual.shapes.shape parent).edge = some top) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent))
      (P.map parent) atTop
      (P.domain parent \ {site | site ∈ P.attachment parent ∧
        ∃ child : Fin N, child ≠ parent ∧
          Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
            atTop (𝓝 site) ∧
          Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)}) := by
  let S := P.domain parent \ {site | site ∈ P.attachment parent ∧
    ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 site) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)}
  change TendstoLocallyUniformlyOn
    (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent))
    (P.map parent) atTop S
  refine ContinuationLevelClass.original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform
    (S := S) (F := (P.attachment parent : Set ℂ)) (P.attachment parent).finite_toSet.isClosed
    ((Q.terminal parent).continuousOn_affine.mono sdiff_subset) ?_ ?_
  · exact (hActual.maps parent).values.mono (fun _ hz ↦ ⟨hz.1.1,hz.2⟩)
  · intro site hsite Vmark hMark
    obtain ⟨r,hr,hImage⟩ := frozen_actual_boundary_whole_neighborhood_of_no_old_descendant
      hf gap Q R hMax hActual parent hsite.2 G he₀ he₀' he he' hReadS hLag₀ hLag₁
      hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB
      top hEdge hsite.1.1 (fun h ↦ hsite.1.2 ⟨hsite.2,h⟩) Vmark hMark
    refine ⟨S ∩ ball site r,inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)),?_⟩
    filter_upwards [hImage] with n hn y hy
    exact hn ⟨hy.1.1,hy.2⟩

/-- A graph leaf of the actual nearest-source forest has whole-domain
locally uniform original value convergence. The nearest rows turn any
represented site into a recorded direct child of this same forest. -/
theorem frozen_actual_boundary_graph_leaf_values_locally_uniform
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (top : Bool) (hEdge : (hActual.shapes.shape parent).edge = some top)
    {ρ : Type} {roots : ρ → NativeBubbleRootDatum form}
    (F : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows F)
    (hLeaf : ∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (parent,site)) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent))
      (P.map parent) atTop (P.domain parent) := by
  have hAway := frozen_actual_boundary_values_away_from_represented_sites
    hf gap Q R hMax hActual parent G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB top hEdge
  have hEmpty : {site | site ∈ P.attachment parent ∧
      ∃ child : Fin N, child ≠ parent ∧
        Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
          atTop (𝓝 site) ∧
        Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)} =
      (∅ : Set ℂ) := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro site ⟨hSite,child,_,hAt,hSmall⟩
    obtain ⟨direct,hDirect⟩ := hNearest.exists_direct_child_at_represented_puncture
      parent hSite child hAt hSmall
    exact hLeaf direct site hDirect
  simpa only [hEmpty,sdiff_empty] using hAway

end Actual

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_whole_neighborhood_of_no_old_descendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_whole_neighborhood_of_no_old_descendant

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_values_away_from_represented_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_values_away_from_represented_sites

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_graph_leaf_values_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_graph_leaf_values_locally_uniform
