module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeSignedHalfDiscWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRelativeHalfBallsAffine
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
import all JainFirst.StripBubble2Separation

/-! Locally uniform original moving readback on an occupied clean lens.

Pointwise ghost values and vanishing original mass on complete compact
tests off the finite old sites imply locally uniform convergence there,
including the real edge. The original continuation equation is used only
before any surgery. No further subsequence or new ghost is chosen, and
nothing is asserted at the excluded sites or across a junction.
-/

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

/-- Upgrade actual pointwise ghost readback to locally uniform readback
on the complete clean relative half-plane, retaining the original clock.
The native mass hypothesis concerns every compact test off the given
finite sites and is the existing occupied-lens producer output. -/
theorem cylindrical_selected_occupied_boundary_lens_locally_uniform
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
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (Z : Finset ℂ) {x : Target} (hx : x ∈ K)
    (hVoid : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top q) (shift n)
        (planeRescale (c n) (d n) '' T), continuationDensity D (u (σ n)).map z) atTop (𝓝 0))
    (hVal : ∀ z ∈ HP \ (Z : Set ℂ),
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (planeRescale (c n) (d n) z))) atTop (𝓝 x)) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (planeRescale (c n) (d n) z)))
      (fun _ ↦ x) atTop (HP \ (Z : Set ℂ)) := by
  classical
  let A := closedBall q 1
  let V := ball q 1
  let B := boundarySourceAffine top q
  let O := ball (0 : ℂ) 1 ∩ B ⁻¹' V
  let w := selectedBubbleWindowMap u σ shift
  let e := cylindricalNeckEuclideanReadback (edge := edge)
  let fMap : ℂ → ℂ := Complex.measurableEquivRealProd.symm ∘ B
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ fMap
  have hV : IsOpen V := isOpen_ball
  have hVA : V ⊆ A := ball_subset_closedBall
  have hBcont : Continuous B := (boundarySourceAffine_smooth top q).continuous
  have hOne : (0 : ℂ) ∈ O := ⟨mem_ball_self one_pos,by
    change B 0 ∈ V
    rw [show B 0 = q from boundarySourceAffine_zero top q]
    exact mem_ball_self one_pos⟩
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage hBcont)
  have hPH : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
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
  have he := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  have hMP : MeasurePreserving fMap :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top q)
  have hMe : MeasurableEmbedding fMap :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine top q)
  have hAt {z : R2} (hz : z ∈ openStrip) (hza : z ∈ A) : LInv z ∈ SO ∩ L ⁻¹' A := by
    have hz' := Complex.equivRealProdCLM.apply_symm_apply z
    refine ⟨?_,?_⟩
    · change (L (LInv z)).2 ∈ Ioo (0 : ℝ) 1
      rwa [hz']
    · change L (LInv z) ∈ A
      rwa [hz']
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z₀ hz₀
  obtain ⟨r₀,hr₀,hCleanBall⟩ := Metric.mem_nhds_iff.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz₀.2)
  let r := r₀/2
  have hr : 0 < r := half_pos hr₀
  let T := HP ∩ closedBall z₀ r
  have hTc : IsCompact T := (isCompact_closedBall z₀ r).inter_left hPH
  have hTZ : T ⊆ HP \ (Z : Set ℂ) := by
    intro z hz
    exact ⟨hz.1,hCleanBall ((closedBall_subset_ball (by dsimp [r]; linarith)) hz.2)⟩
  let Tn (n : ℕ) := planeRescale (c n) (d n) '' T
  have hTn (n : ℕ) : Tn n = HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n*r) := by
    simpa only [Tn,T,planeRescale,boundaryHalfPlane] using
      (ContinuationLevelClass.positive_signed_affine_relative_half_balls (hcR n) (hd n) z₀ r).1
  have hTnc (n : ℕ) : IsCompact (Tn n) := isCompact_affineFootprint hTc (c n) (d n)
  have hInside : ∀ᶠ n in atTop, Tn n ⊆ O := by
    filter_upwards [compact_comparable_affine_eventually_maps (hO.mem_nhds hOne) hc hd hd₀ hTc]
      with n hn z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact hn hy
  have hVol (n : ℕ) : volume.real (Tn n) = (d n)^2*volume.real T := by
    have h := integral_affineFootprint hTc.measurableSet (c n) (hd n).ne' (fun _ ↦ (1:ℝ))
    simpa only [Tn,planeRescale,StripCompactness.affineFootprint,mul_one,one_mul,setIntegral_const,
      smul_eq_mul,mul_comm] using h
  have hVol₀ : Tendsto (fun n ↦ volume.real (Tn n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (d n)^2*volume.real T) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
        (hd₀.pow 2).mul_const (volume.real T)
    exact h.congr (fun n ↦ (hVol n).symm)
  have hTotal : Tendsto (fun n ↦ volume.real (Tn n) +
      (∫ z in originalNeckProbeFootprint B (shift n) (Tn n),
        continuationDensity D (u (σ n)).map z)) atTop (𝓝 0) := by
    simpa only [add_zero] using hVol₀.add (hVoid T hTc hTZ)
  have hPrepare : ∀ᶠ n in atTop,
      IntegrableOn (localContinuationDensity D' (w n) ∘ B) (Tn n) ∧
        (∫ z in Tn n, localContinuationDensity D' (w n) (B z)) =
          ∫ z in originalNeckProbeFootprint B (shift n) (Tn n),
            continuationDensity D (u (σ n)).map z := by
    filter_upwards [hInside,hData.native] with n hn hNative
    have hHalf : Tn n ⊆ HP := by
      rw [hTn n]
      exact inter_subset_left
    have hStrip : MapsTo B (Tn n) Floer.closedStrip := fun z hz ↦
      boundarySourceAffine_mem_strip top hq le_rfl ⟨hHalf hz,(hn hz).1⟩
    have hEqAE : f n =ᵐ[volume.restrict (Tn n)] (localContinuationDensity D' (w n) ∘ B) := by
      have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      filter_upwards [ae_restrict_mem (hTnc n).measurableSet,ae_restrict_of_ae hAe] with z hz hne
      have hIm : 0 < z.im := lt_of_le_of_ne (hHalf hz) (Ne.symm hne)
      have hz' : B z ∈ openStrip :=
        boundarySourceAffine_mem_openStrip top hq le_rfl (hn hz).1 hIm
      change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
        localContinuationDensity D' (w n) (B z)
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
        (hNative _ (hAt hz' (hVA (hn hz).2))).2
    refine ⟨(((hMP.integrable_comp_emb hMe).2
      (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := Tn n)).congr hEqAE,?_⟩
    have hIntegral :
        (∫ z in Tn n, localContinuationDensity D' (w n) (B z)) =
          ∫ z in Tn n, f n z := by
      simpa only [Function.comp_def] using (integral_congr_ae hEqAE).symm
    exact hIntegral.trans (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine top q) (measurableEmbedding_boundarySourceAffine top q) hStrip)
  obtain ⟨margin,hmargin,θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_signed_half_disc_whole_mark_control
      hω D' g hΩg U htame hLG hCG he.isEmbedding he.contMDiff
      (isCompact_closedBall q 1) hK hKU top hq (mem_closedBall_self zero_le_one) hx
      (ball_mem_nhds x hε)
  have hCentre₀ : Tendsto (fun n ↦ planeRescale (c n) (d n) z₀) atTop (𝓝 0) := by
    simpa only [planeRescale,zero_smul,add_zero] using hc.add (hd₀.smul_const z₀)
  have hSource : Tendsto (fun n ↦ B (planeRescale (c n) (d n) z₀)) atTop (𝓝 q) := by
    simpa only [Function.comp_def,B,boundarySourceAffine_zero] using (hBcont.tendsto 0).comp hCentre₀
  have hRead : Continuous (fun y : R2 × Target ↦ e (g.symm y)) :=
    he.contMDiff.continuous.comp g.symm.contMDiff.continuous
  have hAnchor : Tendsto (fun n ↦ e (g.symm
      (B (planeRescale (c n) (d n) z₀),w n (B (planeRescale (c n) (d n) z₀)))))
      atTop (𝓝 (e (g.symm (q,x)))) :=
    (hRead.tendsto (q,x)).comp (hSource.prodMk_nhds (hVal z₀ hz₀))
  refine ⟨HP ∩ ball z₀ (r/2),inter_mem
    (mem_of_superset self_mem_nhdsWithin (fun _ hz ↦ hz.1))
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr))),?_⟩
  filter_upwards [hInside,hData.native,hTrace,hPrepare,
    hTotal.eventually (gt_mem_nhds hθ),hAnchor.eventually (ball_mem_nhds _ hmargin)]
      with n hIn hNative hTraceN hPrep hSmall hNear y hy
  have hEq (z : R2) (hz : z ∈ openStrip ∩ V) : LocalContinuationEquation D' (w n) z := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hNative _ (hAt hz.1 (hVA hz.2))).1
  have hTrace' (z : R2) (hz : z ∈ V) (hzq : z.2 = q.2) :
      g.symm (z,w n z) ∈ range jG :=
    hTr z hzq (w n z) (hTraceN z (hVA hz) hzq)
  have hDomain : HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n*r) ⊆ O := by
    rw [← hTn n]
    exact hIn
  have hCentre : planeRescale (c n) (d n) z₀ ∈ HP := by
    have h := mem_image_of_mem (planeRescale (c n) (d n))
      (show z₀ ∈ T from ⟨hz₀.1,mem_closedBall_self hr.le⟩)
    change planeRescale (c n) (d n) z₀ ∈ Tn n at h
    rw [hTn n] at h
    exact h.1
  have hInt := hPrep.1
  have hSmall' : volume.real (Tn n) +
      (∫ z in Tn n, localContinuationDensity D' (w n) (B z)) < θ := by
    rw [hPrep.2]
    exact hSmall
  rw [hTn n] at hInt hSmall'
  have hMap := hControl hV hVA
    (((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left)
    ((hConf n).mono_left inter_subset_left) hEq hTrace'
    (c := planeRescale (c n) (d n) z₀) (a := planeRescale (c n) (d n) z₀) (r := d n*r)
    (mul_pos (hd n) hr) hDomain
    ⟨hCentre,mem_ball_self (half_pos (mul_pos (hd n) hr))⟩ (mem_ball.1 hNear) hInt hSmall'
  have hY : planeRescale (c n) (d n) y ∈
      HP ∩ ball (planeRescale (c n) (d n) z₀) (d n*r/2) := by
    have hImg := mem_image_of_mem (planeRescale (c n) (d n)) hy
    have hOpen : planeRescale (c n) (d n) '' (HP ∩ ball z₀ (r/2)) =
        HP ∩ ball (planeRescale (c n) (d n) z₀) (d n*(r/2)) := by
      simpa only [planeRescale,boundaryHalfPlane] using
        (ContinuationLevelClass.positive_signed_affine_relative_half_balls (hcR n) (hd n) z₀ (r/2)).2
    rw [hOpen] at hImg
    simpa only [mul_div_assoc] using hImg
  change dist x (w n (B (planeRescale (c n) (d n) y))) < ε
  rw [dist_comm]
  exact mem_ball.1 (hMap hY)

/-- Use the very same occupied ghost marks returned in an actual
ordered readout. Their pointwise field is strengthened on every complete
clean relative half-plane, without choosing a new mark or clock. -/
theorem cylindrical_selected_ordered_ghosts_locally_uniform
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
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ k n, 0 < width k n) (hw₀ : ∀ k, Tendsto (width k) atTop (𝓝 0))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ) {x y : Target}
    (R : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u σ shift) c width K
      {v | (g.symm (q,v)).2 ∈ range j} x y Z)
    (hVoid : ∀ k T, IsCompact T → T ⊆ HP \ (Z k : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top q) (shift n)
        (planeRescale (c n) (width k.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) :
    ∀ k : SignedBoundaryNeckMiddleIndex m,
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u σ shift n
          (boundarySourceAffine top q (planeRescale (c n) (width k.1 n) z)))
        (fun _ ↦ R.mark k.1) atTop (HP \ (Z k : Set ℂ)) := by
  intro k
  exact cylindrical_selected_occupied_boundary_lens_locally_uniform
    u σ shift D' g hFirst hLag hClosed top hq hK hConf hData hTrace
    hc hcR (hw k.1) (hw₀ k.1) (Z k) (R.confined k.1) (hVoid k) (R.ghost k)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_occupied_boundary_lens_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_occupied_boundary_lens_locally_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_ghosts_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_ghosts_locally_uniform
