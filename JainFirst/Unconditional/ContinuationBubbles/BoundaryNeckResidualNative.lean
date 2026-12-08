module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualOpen
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentSignedData

/-! The original selected continuation data on either edge satisfy the
residual-energy alternative in literal native physical mass, plus the
geometric source area. The graph gauge only supplies the proof. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E H M F H' N W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "HP" => boundaryHalfPlane

theorem exists_native_boundary_neck_small_area_or_charged_ball
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K) (hpL : G.symm (s,p) ∈ range j) :
    let L := boundarySourceAffine upper s
    ∃ η > 0, ∀ {θ : ℝ}, 0 < θ → ∃ δ > 0,
      ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
      ContMDiffOn IR I ∞ v (closedStrip ∩ V) → MapsTo v (closedStrip ∩ V) K →
      (∀ q ∈ openStrip ∩ V, LocalContinuationEquation D v q) →
      (∀ q ∈ V, q.2 = s.2 → G.symm (q,v q) ∈ range j) →
      ∀ {c : ℂ} {a b : ℝ}, c.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus c (a/2) (2*b) ⊆ ball (0 : ℂ) 1 →
      MapsTo L (boundaryNeckHalfAnnulus c (a/2) (2*b)) V →
      IntegrableOn (localContinuationDensity D v ∘ L) (boundaryNeckHalfAnnulus c (a/2) (2*b)) →
      (let z := L (c + (b : ℂ)); dist (e (G.symm (z,v z))) (e (G.symm (s,p)))) < η →
      (let S := boundaryNeckHalfAnnulus c a b
       volume.real S + (∫ w in S,localContinuationDensity D v (L w)) < θ) ∨
      ∃ z ∈ boundaryNeckHalfAnnulus c a b,
        let B := HP ∩ closedBall z (‖z-c‖/2)
        δ ≤ volume.real B + (∫ w in B,localContinuationDensity D v (L w)) := by
  let L := boundarySourceAffine upper s
  let Jg := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure Jg U
  let jU := openGraphLabel U hL.isImmersion.contMDiff.continuous
  let eU : U → W := e ∘ Subtype.val
  let Kg := G.symm '' (A ×ˢ K)
  let KU : Set U := Subtype.val ⁻¹' Kg
  have hKg : IsCompact Kg := (hA.prod hK).image G.symm.contMDiff.continuous
  have hKU : IsCompact KU := by
    have hImg : (Subtype.val : U → R2 × M) '' KU = Kg := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩; exact hq
      · intro hx; exact ⟨⟨x,hUK hx⟩,hx,rfl⟩
    exact IsEmbedding.subtypeVal.isCompact_iff.2 (hImg ▸ hKg)
  let base : U := ⟨G.symm (s,p),hUK ⟨(s,p),⟨hsA,hp⟩,rfl⟩⟩
  have hjR : range jU = (Subtype.val : U → R2 × M) ⁻¹' range j := openGraphLabel_range ..
  obtain ⟨pU,hpU⟩ : base ∈ range jU := hjR.symm ▸ hpL
  have heU : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ eU := he.comp_subtypeVal U
  obtain ⟨η,hη,hAlt⟩ := exists_boundary_neck_small_area_or_charged_ball
    (hω.mpullback_subtype_val U) (restrictGraphStructure_tame U hT)
    (openGraphLabel_isLagrangian U hω.isNondegenerate hL)
    (openGraphLabel_closed U hL.isImmersion.contMDiff.continuous hLC) heU hKU pU
  obtain ⟨Cb,hCb,hLower⟩ := exists_local_native_area_le_gauged_graph G hf D Ω U hT hA hK hUK
  obtain ⟨Cg,hCg,hUpper⟩ := exists_local_gauged_graph_area_le G hf D Ω hA hK
  obtain ⟨C,hC,hSigned⟩ := exists_signed_gauged_boundary_neck_data hf D G Ω hA hK upper hs
  refine ⟨η,hη,?_⟩
  intro θ hθ
  obtain ⟨δ,hδ,hAlt'⟩ := hAlt (div_pos hθ hCb)
  refine ⟨δ/Cg,div_pos hδ hCg,?_⟩
  intro v V hV hVA hv hvK hEq hTrace c a b hc ha hab hTV hTL hInt hAnchor
  let S := boundaryNeckHalfAnnulus c a b
  let T := boundaryNeckHalfAnnulus c (a/2) (2*b)
  let O := ball (0 : ℂ) 1 ∩ L ⁻¹' V
  let g : R2 → R2 × M := fun z ↦ G.symm (z,v z)
  let u := g ∘ L
  have hTO : T ⊆ O := fun z hz ↦ ⟨hTV hz,hTL hz⟩
  obtain ⟨hO,hO1,hMap,hSmooth,hCR,hArea⟩ := hSigned hV hv hEq hvK hVA hTO hInt
  have hGK : MapsTo u (HP ∩ O) Kg :=
    fun z hz ↦ ⟨(L z,v (L z)),⟨hVA (hMap hz).2,hvK (hMap hz)⟩,rfl⟩
  obtain ⟨w,hw,hRead,hEq',hAreaEq⟩ := exists_open_boundary_graph_window_lift
    (form := Ω) U base hO hO1 hSmooth (hGK.mono_right hUK) hCR
  have hWK : MapsTo w (HP ∩ O) KU := by
    intro z hz
    change (w z : R2 × M) ∈ Kg
    rw [show (w z : R2 × M) = u z from hRead hz]
    exact hGK hz
  have hTr' (z : ℂ) (hz : z ∈ O) (him : z.im = 0) : w z ∈ range jU := by
    rw [hjR]
    change (w z : R2 × M) ∈ range j
    rw [show (w z : R2 × M) = u z from hRead ⟨him.ge,hz⟩]
    exact hTrace _ hz.2 (boundarySourceAffine_trace upper s him)
  have hb : 0 < b := ha.trans_le hab
  have hRay : c + (b : ℂ) ∈ T := by
    refine ⟨by simp [hc],?_⟩
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact ⟨by linarith,by linarith⟩
  have hAnchor' : dist (eU (w (c + (b : ℂ)))) (eU (jU pU)) < η := by
    change dist (e (w (c + (b : ℂ)) : R2 × M)) (e (jU pU : R2 × M)) < η
    rw [show (w (c + (b : ℂ)) : R2 × M) = u (c + (b : ℂ)) from hRead ⟨hRay.1,hTO hRay⟩,hpU]
    exact hAnchor
  have hIntG := boundary_neck_integrable_area (form := ΩU) hO (hw.of_le (by simp))
    (boundaryNeckHalfAnnulus_isCompact c (a/2) (2*b)) (fun z (hz : z ∈ T) ↦ ⟨hz.1,hTO hz⟩)
  have hCompare {B : Set ℂ} (hB : MeasurableSet B) (hBT : B ⊆ T) :
      volume.real B + (∫ z in B,localContinuationDensity D v (L z)) ≤
        Cb * (∫ z in B,boundaryAreaDensity ΩU w HP z) ∧
      (∫ z in B,boundaryAreaDensity ΩU w HP z) ≤
        Cg * (volume.real B + ∫ z in B,localContinuationDensity D v (L z)) := by
    have hOne : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) B :=
      integrableOn_const ((measure_mono hBT).trans_lt
        (boundaryNeckHalfAnnulus_isCompact c (a/2) (2*b)).measure_lt_top).ne
    have hI : IntegrableOn (fun z ↦ (1 : ℝ) + localContinuationDensity D v (L z)) B :=
      hOne.add (hInt.mono_set hBT)
    have hGi := hIntG.mono_set hBT
    have hAe : ∀ᵐ z ∂volume.restrict B, z ∈ B ∧ z.im ≠ 0 := by
      have h0 : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      exact (ae_restrict_mem hB).and (ae_restrict_of_ae h0)
    have hh : ∀ᵐ z ∂volume.restrict B,
        1 + localContinuationDensity D v (L z) ≤ Cb * boundaryAreaDensity ΩU w HP z ∧
        boundaryAreaDensity ΩU w HP z ≤ Cg * (1 + localContinuationDensity D v (L z)) := by
      filter_upwards [hAe] with z hz
      have hzT := hBT hz.1
      have hzO := hTO hzT
      have him : 0 < z.im := lt_of_le_of_ne hzT.1 (Ne.symm hz.2)
      have hZO : L z ∈ openStrip ∩ V :=
        ⟨boundarySourceAffine_mem_openStrip upper hs le_rfl hzO.1 him,hzO.2⟩
      have hNh : closedStrip ∩ V ∈ 𝓝 (L z) :=
        mem_of_superset (((isOpen_Ioo.preimage continuous_snd).inter hV).mem_nhds hZO)
          (fun s (hs : s ∈ openStrip ∩ V) ↦ ⟨⟨hs.1.1.le,hs.1.2.le⟩,hs.2⟩)
      have hvD := ((hv _ (hMap ⟨him.le,hzO⟩)).contMDiffAt hNh).mdifferentiableAt (by simp)
      have hgD : MDifferentiableAt IR IG g (L z) :=
        (G.symm.contMDiff.mdifferentiableAt (by simp)).comp (L z) (mdifferentiableAt_id.prodMk hvD)
      rw [hAreaEq z hzO him,boundarySourceAffine_area_eq upper s Ω hgD him]
      exact ⟨hLower hvD (hEq _ hZO) (hVA hZO.2) (hvK (hMap ⟨him.le,hzO⟩)),
        hUpper hvD (hEq _ hZO) (hVA hZO.2) (hvK (hMap ⟨him.le,hzO⟩))⟩
    have hmass := integral_add hOne (hInt.mono_set hBT)
    change (∫ z in B,(1 : ℝ) + localContinuationDensity D v (L z)) =
      (∫ _ in B,(1 : ℝ)) + ∫ z in B,localContinuationDensity D v (L z) at hmass
    simp only [setIntegral_const,smul_eq_mul,mul_one] at hmass
    constructor
    · have h := integral_mono_ae hI (hGi.const_mul Cb) (hh.mono fun _ hh' ↦ hh'.1)
      rwa [hmass,integral_const_mul] at h
    · have h := integral_mono_ae hGi (hI.const_mul Cg) (hh.mono fun _ hh' ↦ hh'.2)
      rwa [integral_const_mul,hmass] at h
  have hST : S ⊆ T := fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  rcases hAlt' hO (hw.of_le (by simp)) hWK hTr' hEq' hc ha hab hTO hAnchor' with hSmall|hCharged
  · left
    have h := (hCompare (boundaryNeckHalfAnnulus_isCompact c a b).measurableSet hST).1
    exact h.trans_lt (by
      have hh := (lt_div_iff₀ hCb).1 hSmall
      simpa only [mul_comm Cb] using hh)
  · right
    obtain ⟨z,hz,hzMass⟩ := hCharged
    let B := HP ∩ closedBall z (‖z-c‖/2)
    have hBT : B ⊆ T := by
      intro q hq
      have hqz : ‖q-z‖ ≤ ‖z-c‖/2 := by simpa only [mem_closedBall,dist_eq_norm] using hq.2
      have hlo := norm_sub_le_norm_sub_add_norm_sub z q c
      have hhi := norm_sub_le_norm_sub_add_norm_sub q z c
      rw [norm_sub_rev z q] at hlo
      exact ⟨hq.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    have hB : MeasurableSet B :=
      (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_closedBall
    refine ⟨z,hz,(div_le_iff₀ hCg).2 ?_⟩
    simpa only [mul_comm Cg] using hzMass.trans (hCompare hB hBT).2

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_boundary_neck_small_area_or_charged_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_boundary_neck_small_area_or_charged_ball
