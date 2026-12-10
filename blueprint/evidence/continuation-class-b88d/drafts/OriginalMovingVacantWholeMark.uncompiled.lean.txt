module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass

/-! Whole original image control on a moving vacant boundary band.

The actual compact graph, native density and original outer rays supply
the native annulus localization theorem. Current padded-mass exclusion
then gives uniform image control for each fixed pair of cuts on the same
clock. No target diameter or modified-map equation is assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))
local notation "HP" => boundaryHalfPlane

theorem cylindrical_selected_vacant_half_annuli_whole_mark
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x : Target} (hx : x ∈ K) (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0)) (hReal : ∀ n, (c n).im = 0)
    {parent : ℝ → Target} (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ (κ n)))
          (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (τ (κ n)))).map z) atTop (𝓝 0))
    {Vmark : Set Target} (hMark : Vmark ∈ 𝓝 x) :
    ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
      MapsTo (selectedBubbleWindowMap u σ shift n ∘ boundarySourceAffine top q)
        (boundaryNeckHalfAnnulus (c n) (ε n*A) (ρ n*b)) Vmark := by
  classical
  let A := closedBall q 1
  let V := ball q 1
  let B := boundarySourceAffine top q
  let O := ball (0 : ℂ) 1 ∩ B ⁻¹' V
  let w := selectedBubbleWindowMap u σ shift
  let e := cylindricalNeckEuclideanReadback (edge := edge)
  have he := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  have hV : IsOpen V := isOpen_ball
  have hVA : V ⊆ A := ball_subset_closedBall
  have hBcont : Continuous B := (boundarySourceAffine_smooth top q).continuous
  have hOne : (0 : ℂ) ∈ O := ⟨mem_ball_self one_pos,by
    change B 0 ∈ V
    rw [show B 0 = q from boundarySourceAffine_zero top q]
    exact mem_ball_self one_pos⟩
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage hBcont)
  obtain ⟨C,hC,U,hKU,htame⟩ := hData.tame_neighborhood
  let Ωg := (graphPlaneForm C hC.ne').prod Ω
  have hΩg : Ωg.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  let jG := Prod.map (graphBoundaryLine q.2) j
  have hLG : hΩg.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' q.2 hω hLag
  have hCG : IsClosed (range jG) := graphProductLabel_closed q.2 hClosed
  have hTr (z : R2) (hz : z.2 = q.2) (v : Target) (hv : (g.symm (z,v)).2 ∈ range j) :
      g.symm (z,v) ∈ range jG := by
    rw [show range jG = {a : R2 | a.2 = q.2} ×ˢ range j from graphProductLabel_range q.2 j]
    have hf := (hFirst (g.symm (z,v))).symm.trans (congrArg Prod.fst (g.apply_symm_apply (z,v)))
    exact ⟨(congrArg Prod.snd hf).trans hz,hv⟩
  obtain ⟨η,hη,θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_signed_neck_whole_mark_control
      hω D' g hΩg U htame hLG hCG he.isEmbedding he.contMDiff
      (isCompact_closedBall q 1) hK hKU top hq (mem_closedBall_self zero_le_one)
      hx (hTr q rfl x hxTr) hMark
  obtain ⟨a₀,ha₀,b₁,hb₁,hPadded⟩ :=
    cylindrical_selected_vacant_padded_half_annuli_small_mass
      u σ shift D' g hFirst hLag hClosed top hq hK hConf hData hTrace hx hxTr
      hc hε hρ hρ₀ hRatio hReal hParent hrParent hOut hClean hθ
  let read : R2 × Target → _ := fun y ↦ e (g.symm y)
  have hRead : Continuous read := he.contMDiff.continuous.comp g.symm.contMDiff.continuous
  have hPx : Continuous (fun v : Target ↦ read (q,v)) :=
    hRead.comp (continuous_const.prodMk continuous_id)
  have hPar := ((hPx.tendsto x).comp hParent).eventually (ball_mem_nhds (read (q,x)) hη)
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
  have hNearLimit : read (q,parent b) ∈ ball (read (q,x)) η := by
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
  have hSource : Tendsto (fun n ↦ B (c n + ((ρ n*b : ℝ) : ℂ))) atTop (𝓝 q) := by
    simpa only [Function.comp_def,B,boundarySourceAffine_zero] using (hBcont.tendsto 0).comp hSum
  have hAnchor : ∀ᶠ n in atTop,
      dist (e (g.symm (B (c n + ((ρ n*b : ℝ) : ℂ)),
        w n (B (c n + ((ρ n*b : ℝ) : ℂ)))))) (e (g.symm (q,x))) < η :=
    ((hRead.tendsto (q,parent b)).comp
      (hSource.prodMk_nhds (hOut b ⟨hb.1,hb.2.trans hb₀p⟩))).eventually
        (isOpen_ball.mem_nhds hNearLimit)
  let T (n : ℕ) := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
  have hWide : ∀ᶠ n in atTop, T n ⊆ O := by
    obtain ⟨s,hs,hBs⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hOne)
    have hSize : Tendsto (fun n ↦ ‖c n‖+2*(ρ n*b)) atTop (𝓝 0) := by
      simpa only [norm_zero,zero_mul,mul_zero,zero_add] using
        hc.norm.add ((hρ₀.mul_const b).const_mul 2)
    filter_upwards [hSize.eventually (Iio_mem_nhds hs)] with n hn z hz
    apply hBs
    rw [mem_ball,dist_zero_right]
    have hNorm : ‖z‖ ≤ ‖z-c n‖+‖c n‖ := by
      calc
        ‖z‖ = ‖(z-c n)+c n‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hz.2.2]
  have hModulus : ∀ᶠ n in atTop, ε n*a ≤ ρ n*b := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*a) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const a
    filter_upwards [h0.eventually (Iio_mem_nhds hb.1)] with n hn
    rw [show (ε n/ρ n)*a = (ε n*a)/ρ n by ring] at hn
    simpa only [mul_comm b (ρ n)] using ((div_lt_iff₀ (hρ n)).1 hn).le
  let fMap := Complex.measurableEquivRealProd.symm ∘ B
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ fMap
  have hMP : MeasurePreserving fMap :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top q)
  have hMe : MeasurableEmbedding fMap :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine top q)
  have hAt {z : R2} (hz : z ∈ openStrip) (hza : z ∈ A) :
      LInv z ∈ SO ∩ L ⁻¹' A := by
    refine ⟨?_,?_⟩
    · change (L (LInv z)).2 ∈ Ioo (0 : ℝ) 1
      rwa [Complex.equivRealProdCLM.apply_symm_apply]
    · change L (LInv z) ∈ A
      rwa [Complex.equivRealProdCLM.apply_symm_apply]
  filter_upwards [hWide,hModulus,hAnchor,hData.native,hTrace,hPadded a ha b hb']
    with n hIn hMod hAn hNative hTraceN hSmall
  have hEq (z : R2) (hz : z ∈ openStrip ∩ V) : LocalContinuationEquation D' (w n) z := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (hNative _ (hAt hz.1 (hVA hz.2))).1
  have hTr' (z : R2) (hz : z ∈ V) (hzq : z.2 = q.2) :
      g.symm (z,w n z) ∈ range jG :=
    hTr z hzq (w n z) (hTraceN z (hVA hz) hzq)
  have hStrip : MapsTo B (T n) Floer.closedStrip := fun z hz ↦
    boundarySourceAffine_mem_strip top hq le_rfl ⟨hz.1,(hIn hz).1⟩
  have hEqAE : f n =ᵐ[volume.restrict (T n)] (localContinuationDensity D' (w n) ∘ B) := by
    have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet,
      ae_restrict_of_ae hAe] with z hz hne
    have hIm : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hne)
    have hz' : B z ∈ openStrip :=
      boundarySourceAffine_mem_openStrip top hq le_rfl (hIn hz).1 hIm
    change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
      localContinuationDensity D' (w n) (B z)
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (hNative _ (hAt hz' (hVA (hIn hz).2))).2
  have hInt := (((hMP.integrable_comp_emb hMe).2
    (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := T n)).congr hEqAE
  have hIntegral : (∫ z in T n,localContinuationDensity D' (w n) (B z)) =
      ∫ z in originalNeckProbeFootprint B (shift n) (T n),
        continuationDensity D (u (σ n)).map z := by
    have hI : (∫ z in T n,localContinuationDensity D' (w n) (B z)) =
        ∫ z in T n,f n z := by
      simpa only [Function.comp_def] using (integral_congr_ae hEqAE).symm
    exact hI.trans (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine top q) (measurableEmbedding_boundarySourceAffine top q) hStrip)
  have hSmall' : volume.real (T n) + (∫ z in T n,localContinuationDensity D' (w n) (B z)) < θ := by
    rw [hIntegral]
    exact hSmall.2
  exact hControl hV hVA (((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left)
    ((hConf n).mono_left inter_subset_left) hEq hTr' (hReal n) (mul_pos (hε n) ha')
    hMod hIn hAn hInt hSmall'

/-- Every vacant band of an already retained readout has the same
whole-image control around its actual outer mark. No readout or clock
is selected again. -/
theorem cylindrical_selected_ordered_vacant_half_annuli_whole_mark
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x y : Target} {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < width i n) (hw₀ : ∀ i, Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ)
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u σ shift) c width K
      {v | (g.symm (q,v)).2 ∈ range j} x y Z)
    (hClean : ∀ (k : Fin m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ width k.castSucc (ψ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/width k.succ (ψ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (shift (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (ψ (κ n)))).map z) atTop (𝓝 0)) :
    ∀ (k : Fin m) (Vmark : Set Target), Vmark ∈ 𝓝 (Rmark.mark k.succ) →
      ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
        MapsTo (selectedBubbleWindowMap u σ shift n ∘ boundarySourceAffine top q)
          (boundaryNeckHalfAnnulus (c n) (width k.castSucc n*A) (width k.succ n*b)) Vmark := by
  intro k Vmark hMark
  have hK0 : k.succ ≠ 0 := Fin.succ_ne_zero _
  obtain ⟨parent,_,hParent,r,hr,hOut⟩ := Rmark.outer k.succ hK0
  exact cylindrical_selected_vacant_half_annuli_whole_mark
    u σ shift D' g hFirst hLag hClosed top hq hK hConf hData hTrace
    (Rmark.confined k.succ) (Rmark.label k.succ hK0)
    hc (hw k.castSucc) (hw k.succ) (hw₀ k.succ)
    (hRadial k.castSucc k.succ (by change k.val < k.val+1; omega))
    hcR hParent hr hOut (hClean k) hMark

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_vacant_half_annuli_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_vacant_half_annuli_whole_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_vacant_half_annuli_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_vacant_half_annuli_whole_mark
