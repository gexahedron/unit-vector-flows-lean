module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedData
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeSignedHalfDiscWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRelativeHalfBallsAffine
import all JainFirst.StripBubble2Separation

/-! The original compact signed occupied lenses converge locally uniformly
on their complete clean relative half-plane. The local continuation datum
is used through its existing actual open windows, so the complex unit ball
is never identified with a real-product unit ball. The original strip,
signed source, finite excluded set, selected clock and supplied ghost
readout are retained. No estimate is asserted at an excluded site. -/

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

/-- Vanishing original native mass on every fixed clean relative test
upgrades the same compact pointwise ghost to locally uniform convergence,
including the real boundary. No subsequence is chosen. -/
theorem compact_selected_occupied_boundary_lens_locally_uniform
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (D' : ContinuationData Ω) (top : Bool)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀)) {p : R2}
    (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ shift D' p)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0))
    (hcR : ∀ n, (c n).im = 0)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (Z : Finset ℂ) {x : X}
    (hVoid : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top p) (shift n)
        (planeRescale (c n) (d n) '' T), continuationDensity D (u (σ n)).map z) atTop (𝓝 0))
    (hVal : ∀ z ∈ HP \ (Z : Set ℂ),
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top p (planeRescale (c n) (d n) z))) atTop (𝓝 x)) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top p (planeRescale (c n) (d n) z)))
      (fun _ ↦ x) atTop (HP \ (Z : Set ℂ)) := by
  classical
  let A := closedBall p 1
  let B := boundarySourceAffine top p
  let w := selectedBubbleWindowMap u σ shift
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  let e := compactNeckEuclideanReadback (E := E)
  let fMap : ℂ → ℂ := Complex.measurableEquivRealProd.symm ∘ B
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ fMap
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBr
  let _ := hCmp
  obtain ⟨V,hV,hVA,hW,hEq,hNative,hTrace,hFull,_⟩ :=
    exists_compact_comparable_boundary_native_windows u σ shift D'
      top hp hData hc hd hd₀
  let O (n : ℕ) := ball (0 : ℂ) 1 ∩ B ⁻¹' V n
  have hBcont : Continuous B := (boundarySourceAffine_smooth top p).continuous
  have hPH : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨C,hC,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J
    (physicalGraph_horizontal (hΩ).isNondegenerate D')
    (physicalGraph_vertical_tame (hΩ).isNondegenerate D')
    (hA.prod (isCompact_univ : IsCompact (univ : Set X)))
  let formG := (graphPlaneForm C hC.ne').prod Ω
  have hΩG : formG.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  have hTame' : (U : Set (R2 × X)) ⊆
      graphTameLocus formG (SmoothAlmostComplexStructure.pullback G J) := by
    intro z hz a ha
    simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hTame z hz a ha
  let j := Prod.map (graphBoundaryLine p.2) Br.embedding
  have hj : hΩG.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod Br.model) j :=
    graphProductLabel_isLagrangian C hC.ne' p.2 (hΩ).isNondegenerate hLag
  have hcj : IsClosed (range j) :=
    graphProductLabel_closed p.2 (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
  have hrj : range j = {q : R2 | q.2 = p.2} ×ˢ (if top then L₁ else L₀) := by
    rw [show j = _ from rfl,graphProductLabel_range]
    change _ ×ˢ Br.support = _
    rw [hRange]
  have hTrace' (n : ℕ) (q : R2) (_hq : q ∈ V n) (hq₂ : q.2 = p.2) :
      G.symm (q,w n q) ∈ range j := by
    change (q,w n q) ∈ range j
    rw [hrj]
    exact ⟨hq₂,hTrace n q hq₂⟩
  have hKU' : G.symm '' (A ×ˢ (univ : Set X)) ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact hKU hq
  have he := compact_neck_euclidean_smoothEmbedding (E := E)
  have hMP : MeasurePreserving fMap :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top p)
  have hMe : MeasurableEmbedding fMap :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine top p)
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
  have hTn (n : ℕ) : Tn n =
      HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n*r) := by
    simpa only [Tn,T,planeRescale,boundaryHalfPlane] using
      (ContinuationLevelClass.positive_signed_affine_relative_half_balls (hcR n) (hd n) z₀ r).1
  have hTnc (n : ℕ) : IsCompact (Tn n) := isCompact_affineFootprint hTc (c n) (d n)
  have hInside : ∀ᶠ n in atTop, Tn n ⊆ O n := by
    filter_upwards [hFull T hTc] with n hn z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact hn hy
  have hVol (n : ℕ) : volume.real (Tn n) = (d n)^2*volume.real T := by
    have h := integral_affineFootprint hTc.measurableSet (c n) (hd n).ne' (fun _ ↦ (1:ℝ))
    simpa only [Tn,planeRescale,StripCompactness.affineFootprint,mul_one,one_mul,
      setIntegral_const,smul_eq_mul,mul_comm] using h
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
    filter_upwards [hInside] with n hn
    have hHalf : Tn n ⊆ HP := by
      rw [hTn n]
      exact inter_subset_left
    have hStrip : MapsTo B (Tn n) Floer.closedStrip := fun z hz ↦
      boundarySourceAffine_mem_strip top hp le_rfl ⟨hHalf hz,(hn hz).1⟩
    have hEqAE : f n =ᵐ[volume.restrict (Tn n)] (localContinuationDensity D' (w n) ∘ B) := by
      have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      filter_upwards [ae_restrict_mem (hTnc n).measurableSet,ae_restrict_of_ae hAe] with z hz hne
      have hIm : 0 < z.im := lt_of_le_of_ne (hHalf hz) (Ne.symm hne)
      have hz' : B z ∈ openStrip :=
        boundarySourceAffine_mem_openStrip top hp le_rfl (hn hz).1 hIm
      change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
        localContinuationDensity D' (w n) (B z)
      exact hNative n _ ⟨hz',(hn hz).2⟩
    refine ⟨(((hMP.integrable_comp_emb hMe).2
      (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := Tn n)).congr hEqAE,?_⟩
    have hIntegral :
        (∫ z in Tn n, localContinuationDensity D' (w n) (B z)) =
          ∫ z in Tn n, f n z := by
      simpa only [Function.comp_def] using (integral_congr_ae hEqAE).symm
    exact hIntegral.trans (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine top p) (measurableEmbedding_boundarySourceAffine top p) hStrip)
  obtain ⟨margin,hmargin,θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_signed_half_disc_whole_mark_control
      (hΩ).isNondegenerate D' G hΩG U hTame' hj hcj he.isEmbedding he.contMDiff
      hA isCompact_univ hKU' top hp (mem_closedBall_self zero_le_one) (mem_univ x)
      (ball_mem_nhds x hε)
  have hCentre₀ : Tendsto (fun n ↦ planeRescale (c n) (d n) z₀) atTop (𝓝 0) := by
    simpa only [planeRescale,zero_smul,add_zero] using hc.add (hd₀.smul_const z₀)
  have hSource : Tendsto (fun n ↦ B (planeRescale (c n) (d n) z₀)) atTop (𝓝 p) := by
    simpa only [Function.comp_def,B,boundarySourceAffine_zero] using (hBcont.tendsto 0).comp hCentre₀
  have hRead : Continuous (fun y : R2 × X ↦ e (G.symm y)) :=
    he.contMDiff.continuous.comp G.symm.contMDiff.continuous
  have hAnchor : Tendsto (fun n ↦ e (G.symm
      (B (planeRescale (c n) (d n) z₀),w n (B (planeRescale (c n) (d n) z₀)))))
      atTop (𝓝 (e (G.symm (p,x)))) :=
    (hRead.tendsto (p,x)).comp (hSource.prodMk_nhds (hVal z₀ hz₀))
  refine ⟨HP ∩ ball z₀ (r/2),inter_mem
    (mem_of_superset self_mem_nhdsWithin (fun _ hz ↦ hz.1))
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr))),?_⟩
  filter_upwards [hInside,hPrepare,hTotal.eventually (gt_mem_nhds hθ),
    hAnchor.eventually (ball_mem_nhds _ hmargin)] with n hIn hPrep hSmall hNear y hy
  have hDomain : HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n*r) ⊆ O n := by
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
  have hMap := hControl (hV n) (hVA n) (hW n) (mapsTo_univ _ _)
    (hEq n) (hTrace' n)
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

/-- Keep the supplied ordered readout and strengthen all of its middle
ghosts on their original clean relative half-planes. -/
theorem compact_selected_ordered_boundary_ghosts_locally_uniform
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (D' : ContinuationData Ω) (top : Bool)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀)) {p : R2}
    (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ shift D' p)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ k n, 0 < width k n) (hw₀ : ∀ k, Tendsto (width k) atTop (𝓝 0))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ) {x y : X}
    (R : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top p)
      (selectedBubbleWindowMap u σ shift) c width univ (if top then L₁ else L₀) x y Z)
    (hVoid : ∀ k T, IsCompact T → T ⊆ HP \ (Z k : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top p) (shift n)
        (planeRescale (c n) (width k.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) :
    ∀ k : SignedBoundaryNeckMiddleIndex m,
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u σ shift n
          (boundarySourceAffine top p (planeRescale (c n) (width k.1 n) z)))
        (fun _ ↦ R.mark k.1) atTop (HP \ (Z k : Set ℂ)) := by
  intro k
  exact compact_selected_occupied_boundary_lens_locally_uniform
    u σ shift D' top hBrane hp hData hc hcR (hw k.1) (hw₀ k.1) (Z k)
    (hVoid k) (R.ghost k)

/-- Consume the fixed-test field of the actual compact clean-band
producer on any already supplied later strict clock. This retains the
same bands, finite sets and ordered readout; no new mass premise or
selector is introduced. -/
theorem CompactOriginalSignedRootCleanBands.ghosts_locally_uniform
    {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
    {top : Bool} {p : R2} {shift : ℕ → ℝ} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (C : CompactOriginalSignedRootCleanBands P top p shift c ε ρ)
    (D' : ContinuationData Ω)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence shift D' p)
    (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x y : X}
    (R : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top p)
      (selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ τ) (shift ∘ C.select ∘ τ))
      (c ∘ C.select ∘ τ) (fun k ↦ C.width k ∘ τ) univ (if top then L₁ else L₀) x y C.F) :
    ∀ k : SignedBoundaryNeckMiddleIndex C.m,
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ τ)
          (shift ∘ C.select ∘ τ) n
          (boundarySourceAffine top p
            (planeRescale (c (C.select (τ n))) (C.width k.1 (τ n)) z)))
        (fun _ ↦ R.mark k.1) atTop (HP \ (C.F k : Set ℂ)) := by
  have hLocal : CompactBubbleLocalDatum u (P.subsequence ∘ C.select ∘ τ)
      (shift ∘ C.select ∘ τ) D' p :=
    (C.strict.comp hτ).tendsto_atTop.eventually hData
  apply compact_selected_ordered_boundary_ghosts_locally_uniform
    u (P.subsequence ∘ C.select ∘ τ) (shift ∘ C.select ∘ τ) D' top hBrane hp hLocal
    (hc.comp (C.strict.comp hτ).tendsto_atTop) (fun n ↦ hcR (C.select (τ n)))
    (fun k ↦ C.width k ∘ τ) (fun k n ↦ C.width_pos k (τ n))
    (fun k ↦ (C.width_zero k).comp hτ.tendsto_atTop) C.F R
  intro k T hT hTZ
  simpa only [Function.comp_def] using ((C.tests k T hT hTZ).2).comp hτ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_occupied_boundary_lens_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_occupied_boundary_lens_locally_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_boundary_ghosts_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_boundary_ghosts_locally_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.ghosts_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.ghosts_locally_uniform
