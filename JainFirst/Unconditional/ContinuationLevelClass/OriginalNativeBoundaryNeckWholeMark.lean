module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentCompact
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualOpen
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentSignedData

/-! Whole original image control on a vacant boundary annulus.

The existing boundary chart localization theorem supplies the analytic
shell and power estimate. Shrinking its compact coordinate ball into a
prescribed target neighborhood turns that localization into whole-image
control. The native version transports the actual equation, trace and
density through the actual signed source chart and inverse graph gauge.
No image-diameter or chart-confinement premise is imposed on the neck.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles ContinuationRemovable ContinuationCentralSmallEnergy
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)

/-- A sufficiently small padded area and one near outer anchor place the
entire closed annulus in any prescribed neighborhood of its boundary mark. -/
theorem exists_boundary_neck_whole_mark_control
    {E H M F H' N W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {p : M} (hpL : p ∈ range j) {Vmark : Set M} (hMark : Vmark ∈ 𝓝 p) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℂ → M} {O : Set ℂ}, IsOpen O →
      ContMDiffOn IC I 3 u (HP ∩ O) →
      (∀ z ∈ HP ∩ O, mfderivWithin IC I u HP z Complex.I =
        J (u z) (mfderivWithin IC I u HP z (1 : ℂ))) →
      (∀ z ∈ O, z.im = 0 → u z ∈ range j) →
      MapsTo u (HP ∩ O) K → ∀ {c : ℂ} {a b : ℝ},
      c.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus c (a/2) (2*b) ⊆ O →
      dist (e (u (c + (b : ℂ)))) (e p) < η →
      (∫ z in boundaryNeckHalfAnnulus c (a/2) (2*b), boundaryAreaDensity form u HP z) < θ →
      MapsTo u (boundaryNeckHalfAnnulus c a b) Vmark := by
  obtain ⟨pN,rfl⟩ := hpL
  obtain ⟨ψ,r,hp,hp0,hr,hB,hPlane,hStd,hTame,_⟩ :=
    exists_neck_adapted_boundary_chart hω.isNondegenerate hJ hL pN
  let BC := BoundaryCoordinates (Module.finrank ℝ F)
  have h0 : (0 : BC) ∈ ψ.target := hp0 ▸ ψ.map_source hp
  have hInv : ψ.symm 0 = j pN := by
    rw [← hp0]
    exact ψ.left_inv hp
  have hBack : ContinuousAt ψ.symm (0 : BC) :=
    ψ.symm.contMDiffOn.continuousOn.continuousAt (ψ.open_target.mem_nhds h0)
  have hN : ψ.symm ⁻¹' Vmark ∈ 𝓝 (0 : BC) :=
    hBack.preimage_mem_nhds (by rwa [hInv])
  obtain ⟨s,hs,hBs⟩ := Metric.mem_nhds_iff.1 hN
  let r' := min r (s/2)
  have hr' : 0 < r' := lt_min hr (half_pos hs)
  have hRr : r' ≤ r := min_le_left _ _
  have hRs : r' < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  let Kc := closedBall (0 : BC) r'
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hKcr : Kc ⊆ closedBall (0 : BC) r := closedBall_subset_closedBall hRr
  have hKcV : MapsTo ψ.symm Kc Vmark :=
    fun _ hz ↦ hBs (closedBall_subset_ball hRs hz)
  have hpN' : Kc ∈ 𝓝 (ψ (j pN)) := by
    rw [hp0]
    exact closedBall_mem_nhds _ hr'
  obtain ⟨η,hη,θ,hθ,hLocal⟩ := exists_boundary_neck_chart_localization hω hJ hL hLC he heS hK
    ψ hPlane hKc (hKcr.trans hB) hStd (fun z hz ↦ hTame z (hKcr hz)) hp hpN'
  refine ⟨η,hη,θ,hθ,?_⟩
  intro u O hO hu hCR hTrace hConf c a b hc ha hab hWide hNear hSmall
  obtain ⟨hSource,hCoord⟩ := hLocal hO hu hCR hTrace hConf hc ha hab hWide hNear hSmall
  intro z hz
  have hh := hKcV (hCoord hz)
  change ψ.symm (ψ (u z)) ∈ Vmark at hh
  rwa [ψ.left_inv (hSource hz)] at hh

/-- The same whole-annulus control on a compactly confined, locally tame
open graph. Its equation is required only in the actual open half-plane. -/
theorem exists_open_boundary_graph_neck_whole_mark_control
    {E H M F H' N W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hω : form.IsSymplectic) (U : Opens M)
    (hT : ∀ x ∈ U, ∀ v ≠ 0, 0 < form.eval₂ x v (J x v))
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {p : M} (hp : p ∈ K) (hpL : p ∈ range j)
    {Vmark : Set M} (hMark : Vmark ∈ 𝓝 p) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℂ → M} {O : Set ℂ},
      IsOpen O → O ⊆ {z : ℂ | z.im < 1} →
      ContMDiffOn IC I ∞ u (HP ∩ O) → MapsTo u (HP ∩ O) K →
      (∀ z ∈ O, 0 < z.im → mfderiv IC I u z Complex.I =
        J (u z) (mfderiv IC I u z (1 : ℂ))) →
      (∀ z ∈ O, z.im = 0 → u z ∈ range j) →
      ∀ {c : ℂ} {a b : ℝ}, c.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus c (a/2) (2*b) ⊆ O →
      dist (e (u (c + (b : ℂ)))) (e p) < η →
      (∫ z in boundaryNeckHalfAnnulus c (a/2) (2*b), boundaryAreaDensity form u HP z) < θ →
      MapsTo u (boundaryNeckHalfAnnulus c a b) Vmark := by
  let base : U := ⟨p,hKU hp⟩
  let ΩU := (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form : SmoothTwoForm I U)
  let eU : U → W := e ∘ Subtype.val
  let KU : Set U := Subtype.val ⁻¹' K
  let jU := openGraphLabel U hL.isImmersion.contMDiff.continuous
  have hRange : range jU = (Subtype.val : U → M) ⁻¹' range j := openGraphLabel_range ..
  have hpU : base ∈ range jU := by rw [hRange]; exact hpL
  have hK' : IsCompact KU := by
    apply IsEmbedding.subtypeVal.isCompact_iff.2
    have hImg : (Subtype.val : U → M) '' KU = K := by
      ext z
      constructor
      · rintro ⟨z',hz',rfl⟩
        exact hz'
      · intro hz
        exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
    rw [hImg]
    exact hK
  have hMark' : (Subtype.val : U → M) ⁻¹' Vmark ∈ 𝓝 base :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hMark
  obtain ⟨η,hη,θ,hθ,hMarkU⟩ := exists_boundary_neck_whole_mark_control
    (J := restrictGraphStructure J U) (hω.mpullback_subtype_val U) (restrictGraphStructure_tame U hT)
    (openGraphLabel_isLagrangian U hω.isNondegenerate hL)
    (openGraphLabel_closed U hL.isImmersion.contMDiff.continuous hLC)
    (he.comp IsEmbedding.subtypeVal) (heS.comp contMDiff_subtype_val) hK' hpU hMark'
  refine ⟨η,hη,θ,hθ,?_⟩
  intro u O hO hO1 hu huK hEq hTrace c a b hc ha hab hWide hNear hSmall
  obtain ⟨f,hf,hRead,hfEq,hArea⟩ := exists_open_boundary_graph_window_lift
    (form := form) (J := J) U base hO hO1 hu (huK.mono_right hKU) hEq
  let S := boundaryNeckHalfAnnulus c a b
  let T := boundaryNeckHalfAnnulus c (a/2) (2*b)
  have hb : 0 < b := ha.trans_le hab
  have hST : S ⊆ T := fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hInside : S ⊆ HP ∩ O := fun _ hz ↦ ⟨hz.1,hWide (hST hz)⟩
  have hAnchor : c + (b : ℂ) ∈ S := by
    refine ⟨by simp [hc],?_⟩
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact ⟨hab,le_rfl⟩
  have hNear' : dist (eU (f (c + (b : ℂ)))) (eU base) < η := by
    change dist (e (f (c + (b : ℂ)) : M)) (e p) < η
    rwa [show (f (c + (b : ℂ)) : M) = u (c + (b : ℂ)) from hRead (hInside hAnchor)]
  have hConf : MapsTo f (HP ∩ O) KU := fun z hz ↦ by
    change (f z : M) ∈ K
    rw [show (f z : M) = u z from hRead hz]
    exact huK hz
  have hTr (z : ℂ) (hz : z ∈ O) (hIm : z.im = 0) : f z ∈ range jU := by
    rw [hRange]
    change (f z : M) ∈ range j
    rw [show (f z : M) = u z from hRead ⟨hIm.ge,hz⟩]
    exact hTrace z hz hIm
  have hArea' : (∫ z in T,boundaryAreaDensity ΩU f HP z) =
      ∫ z in T,boundaryAreaDensity form u HP z := by
    apply integral_congr_ae
    have hTc : MeasurableSet T := (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet
    have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem hTc,ae_restrict_of_ae hAe] with z hz hIm
    exact hArea z (hWide hz) (lt_of_le_of_ne hz.1 (Ne.symm hIm))
  have hResult := hMarkU hO (hf.of_le (by simp)) hfEq hTr hConf hc ha hab hWide hNear'
    (hArea'.trans_lt hSmall)
  intro z hz
  have hzV : (f z : M) ∈ Vmark := hResult hz
  rwa [show (f z : M) = u z from hRead (hInside hz)] at hzV

/-- Literal source area and original continuation density control the
whole signed annulus. The reference mark and label use the actual gauge. -/
theorem exists_original_native_signed_neck_whole_mark_control
    {E H M F H' N W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {form : SmoothTwoForm I M}
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮ModelWithCorners.prod IR I,ModelWithCorners.prod IR I⟯ (R2 × M))
    {Ω : SmoothTwoForm (ModelWithCorners.prod IR I) (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : ∀ x ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ x v
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D) x v))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsEmbedding e)
    (heS : ContMDiff (ModelWithCorners.prod IR I) 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hKU : G.symm '' (A ×ˢ K) ⊆ U)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0) (hqA : q ∈ A)
    {p : M} (hp : p ∈ K) (hpL : G.symm (q,p) ∈ range j)
    {Vmark : Set M} (hMark : Vmark ∈ 𝓝 p) :
    let B := boundarySourceAffine top q
    ∃ η > 0, ∃ θ > 0, ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
      ContMDiffOn IR I ∞ v (closedStrip ∩ V) → MapsTo v (closedStrip ∩ V) K →
      (∀ z ∈ openStrip ∩ V, LocalContinuationEquation D v z) →
      (∀ z ∈ V, z.2 = q.2 → G.symm (z,v z) ∈ range j) →
      ∀ {c : ℂ} {a b : ℝ}, c.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus c (a/2) (2*b) ⊆ ball (0 : ℂ) 1 ∩ B ⁻¹' V →
      dist (e (G.symm (B (c + (b : ℂ)),v (B (c + (b : ℂ)))))) (e (G.symm (q,p))) < η →
      IntegrableOn (localContinuationDensity D v ∘ B) (boundaryNeckHalfAnnulus c (a/2) (2*b)) →
      volume.real (boundaryNeckHalfAnnulus c (a/2) (2*b)) +
        (∫ z in boundaryNeckHalfAnnulus c (a/2) (2*b),localContinuationDensity D v (B z)) < θ →
      MapsTo (v ∘ B) (boundaryNeckHalfAnnulus c a b) Vmark := by
  dsimp only
  let B := boundarySourceAffine top q
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let KG := G.symm '' (A ×ˢ K)
  let pG := G.symm (q,p)
  let recover : R2 × M → M := Prod.snd ∘ G
  have hpK : pG ∈ KG := ⟨(q,p),⟨hqA,hp⟩,rfl⟩
  have hKc : IsCompact KG := (hA.prod hK).image G.symm.contMDiff.continuous
  have hN : recover ⁻¹' Vmark ∈ 𝓝 pG := by
    apply (continuous_snd.comp G.contMDiff.continuous).continuousAt.preimage_mem_nhds
    simpa only [recover,pG,Function.comp_apply,Diffeomorph.apply_symm_apply] using hMark
  obtain ⟨η,hη,δ,hδ,hControl⟩ := exists_open_boundary_graph_neck_whole_mark_control
    (J := J) hω U hT hL hLC he heS hKc hKU hpK hpL hN
  obtain ⟨C,hC,hSigned⟩ := exists_signed_gauged_boundary_neck_data hf D G Ω hA hK top hq
  refine ⟨η,hη,δ/C,div_pos hδ hC,?_⟩
  intro v V hV hVA hv hvK hEq hTrace c a b hc ha hab hWide hNear hInt hSmall
  let T := boundaryNeckHalfAnnulus c (a/2) (2*b)
  let O := ball (0 : ℂ) 1 ∩ B ⁻¹' V
  let w := (fun z ↦ G.symm (z,v z)) ∘ B
  obtain ⟨hO,hO1,hMap,hSmooth,hCR,hArea⟩ := hSigned hV hv hEq hvK hVA hWide hInt
  have hKmap : MapsTo w (HP ∩ O) KG := fun z hz ↦
    ⟨(B z,v (B z)),⟨hVA (hMap hz).2,hvK (hMap hz)⟩,rfl⟩
  have hTr (z : ℂ) (hz : z ∈ O) (hi : z.im = 0) : w z ∈ range j :=
    hTrace (B z) hz.2 (boundarySourceAffine_trace top q hi)
  have hAreaSmall : (∫ z in T,boundaryAreaDensity Ω w HP z) < δ :=
    hArea.trans_lt (by simpa only [mul_comm C] using (lt_div_iff₀ hC).1 hSmall)
  intro z hz
  have h := hControl hO hO1 hSmooth hKmap hCR hTr hc ha hab hWide hNear hAreaSmall hz
  change recover (w z) ∈ Vmark at h
  simpa only [recover,w,Function.comp_apply,Diffeomorph.apply_symm_apply] using h

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_boundary_neck_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_boundary_neck_whole_mark_control

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_open_boundary_graph_neck_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_open_boundary_graph_neck_whole_mark_control

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_signed_neck_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_signed_neck_whole_mark_control
