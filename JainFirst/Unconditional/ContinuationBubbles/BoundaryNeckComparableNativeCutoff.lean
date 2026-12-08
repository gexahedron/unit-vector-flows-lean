module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentSignedData
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualOpen
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Building the exact comparable input cutoff from original native
continuation density on either physical edge. Both directions of the
quantitative comparison are retained, and no graph mass is assigned
outside the actual original chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy ContinuationCentralEquationPassage StripCompactness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

omit [I.Boundaryless] in
theorem exists_signed_native_gauged_comparable_cutoff
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (Ω : SmoothTwoForm IG (R2 × M)) (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) :
    let L := boundarySourceAffine upper s
    let Jg := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
    ∃ Cg > 0, ∃ Cb > 0, ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
      ContMDiffOn IR I ∞ v (closedStrip ∩ V) → MapsTo v (closedStrip ∩ V) K →
      (∀ z ∈ openStrip ∩ V, LocalContinuationEquation D v z) →
      let O := ball (0 : ℂ) 1 ∩ L ⁻¹' V
      let S := HP ∩ O
      let w := (fun z ↦ G.symm (z,v z)) ∘ L
      let g := S.indicator (boundaryAreaDensity Ω w HP)
      IntegrableOn (localContinuationDensity D v ∘ L) S →
      IsOpen O ∧ ContMDiffOn IC IG ∞ w S ∧ MapsTo w S (G.symm '' (A ×ˢ K)) ∧
      (∀ z ∈ S, mfderivWithin IC IG w HP z Complex.I =
        Jg (w z) (mfderivWithin IC IG w HP z (1 : ℂ))) ∧
      EqOn g (boundaryAreaDensity Ω w HP) S ∧ Integrable g ∧ (∀ z, 0 ≤ g z) ∧
      (∫ z,g z) ≤ Cg*(volume.real S + ∫ z in S,localContinuationDensity D v (L z)) ∧
      ∀ Q : Set ℂ, MeasurableSet Q → Q ⊆ S →
        volume.real Q + (∫ z in Q,localContinuationDensity D v (L z)) ≤ Cb*(∫ z in Q,g z) ∧
        (∫ z in Q,g z) ≤ Cg*(volume.real Q +
          ∫ z in Q,localContinuationDensity D v (L z)) := by
  let L := boundarySourceAffine upper s
  let Jg := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  obtain ⟨Cg,hCg,hUpper⟩ := exists_local_gauged_graph_area_le G hf D Ω hA hK
  obtain ⟨Cb,hCb,hLower⟩ := exists_local_native_area_le_gauged_graph G hf D Ω U hT hA hK hUK
  obtain ⟨Cg',hCg',hSigned⟩ := exists_signed_gauged_boundary_neck_data hf D G Ω hA hK upper hs
  refine ⟨Cg,hCg,Cb,hCb,?_⟩
  intro v V hV hVA hv hvK hEq O S w g hInt
  have hEmpty : boundaryNeckHalfAnnulus 0 1 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    linarith only [hx.2.1,hx.2.2]
  obtain ⟨hO,hO1,hMap,hw,hIntCR,_⟩ := hSigned hV hv hEq hvK hVA
    (c := 0) (a := 1) (b := 0) (by rw [hEmpty]; exact empty_subset _) (by rw [hEmpty]; exact integrableOn_empty)
  have hKG : MapsTo w S (G.symm '' (A ×ˢ K)) :=
    fun z hz ↦ ⟨(L z,v (L z)),⟨hVA (hMap hz).2,hvK (hMap hz)⟩,rfl⟩
  have hS : S = complexStrip ∩ O := by
    ext z
    change (0 ≤ z.im ∧ z ∈ O) ↔ (z.im ∈ Icc (0 : ℝ) 1 ∧ z ∈ O)
    exact ⟨fun h ↦ ⟨⟨h.1,(show z.im < 1 from hO1 h.2).le⟩,h.2⟩,
      fun h ↦ ⟨h.1.1,h.2⟩⟩
  have hGCR (z : ℂ) (hz : z ∈ S) :
      mfderivWithin IC IG w HP z Complex.I = Jg (w z) (mfderivWithin IC IG w HP z (1 : ℂ)) := by
    have h := closed_graph_equation_of_interior (J := Jg) hO (hS ▸ hw)
      (fun z hz ↦ hIntCR z hz.2 hz.1.1) z (hS ▸ hz)
    rw [← hS,mfderivWithin_inter (hO.mem_nhds hz.2)] at h
    exact h
  have hGM : EqOn g (boundaryAreaDensity Ω w HP) S := fun z hz ↦ indicator_of_mem hz _
  have hNonneg (z : ℂ) (hz : z ∈ S) : 0 ≤ boundaryAreaDensity Ω w HP z := by
    rw [boundaryAreaDensity,hGCR z hz]
    by_cases h : mfderivWithin IC IG w HP z (1 : ℂ) = 0
    · simp [h]
    · exact (hT (hUK (hKG hz)) _ h).le
  have hg₀ (z : ℂ) : 0 ≤ g z := by
    by_cases hz : z ∈ S
    · rw [hGM hz]; exact hNonneg z hz
    · rw [show g z = 0 from indicator_of_notMem hz _]
  have hD : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hO
  have hDensC : ContinuousOn (boundaryAreaDensity Ω w HP) S := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity Ω hD (hw.of_le (by simp))).congr ?_
    intro z hz
    change boundaryAreaDensity Ω w HP z = boundaryAreaDensity Ω w (HP ∩ O) z
    have hOn : O ∈ 𝓝 z := hO.mem_nhds hz.2
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_inter hOn]
  have hSM : MeasurableSet S := (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
    hO.measurableSet
  let E : ℂ → ℝ := fun z ↦ (1 : ℝ) + localContinuationDensity D v (L z)
  have hOne : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) S :=
    integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono
      (fun z (hz : z ∈ S) ↦ hz.2.1)))
  have hIE : IntegrableOn E S := hOne.add hInt
  have hEqMass : ∀ᵐ z ∂volume.restrict S,
      E z ≤ Cb * boundaryAreaDensity Ω w HP z ∧ boundaryAreaDensity Ω w HP z ≤ Cg * E z := by
    have hA : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem hSM,ae_restrict_of_ae hA] with z hz hIm
    have hi : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hIm)
    have hOp : L z ∈ openStrip ∩ V :=
      ⟨boundarySourceAffine_mem_openStrip upper hs le_rfl hz.2.1 hi,hz.2.2⟩
    have hNear : closedStrip ∩ V ∈ 𝓝 (L z) :=
      mem_of_superset (((isOpen_Ioo.preimage continuous_snd).inter hV).mem_nhds hOp)
        (fun q (hq : q ∈ openStrip ∩ V) ↦ ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2⟩)
    have hvD := ((hv _ (hMap hz)).contMDiffAt hNear).mdifferentiableAt (by simp)
    have hgD : MDifferentiableAt IR IG (fun q ↦ G.symm (q,v q)) (L z) :=
      (G.symm.contMDiff.mdifferentiableAt (by simp)).comp (L z) (mdifferentiableAt_id.prodMk hvD)
    rw [boundarySourceAffine_area_eq upper s Ω hgD hi]
    exact ⟨hLower hvD (hEq _ hOp) (hVA hOp.2) (hvK (hMap hz)),
      hUpper hvD (hEq _ hOp) (hVA hOp.2) (hvK (hMap hz))⟩
  have hGI : IntegrableOn (boundaryAreaDensity Ω w HP) S := by
    apply (hIE.const_mul Cg).mono' (hDensC.aestronglyMeasurable hSM)
    filter_upwards [hEqMass,ae_restrict_mem hSM] with z hz hz'
    rw [Real.norm_eq_abs,abs_of_nonneg (hNonneg z hz')]
    exact hz.2
  have hG : Integrable g := (integrable_indicator_iff hSM).2 hGI
  have hEInt (Q : Set ℂ) (hQ : MeasurableSet Q) (hQS : Q ⊆ S) :
      (∫ z in Q,E z) = volume.real Q + ∫ z in Q,localContinuationDensity D v (L z) := by
    have h := integral_add (hOne.mono_set hQS) (hInt.mono_set hQS)
    change (∫ z in Q,E z) = (∫ _ in Q,(1 : ℝ)) + ∫ z in Q,localContinuationDensity D v (L z) at h
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using h
  refine ⟨hO,hw,hKG,hGCR,hGM,hG,hg₀,?_,?_⟩
  · have h := integral_mono_ae hGI (hIE.const_mul Cg) (hEqMass.mono fun _ hz ↦ hz.2)
    rwa [integral_const_mul,hEInt S hSM subset_rfl,← integral_indicator hSM] at h
  · intro Q hQ hQS
    have hAE := hEqMass.filter_mono (ae_mono (Measure.restrict_mono_set volume hQS))
    have hEqQ := setIntegral_congr_fun (μ := volume) hQ (fun z hz ↦ hGM (hQS hz))
    constructor
    · have h := integral_mono_ae (hIE.mono_set hQS) ((hGI.mono_set hQS).const_mul Cb)
        (hAE.mono fun _ hz ↦ hz.1)
      rwa [hEInt Q hQ hQS,integral_const_mul,← hEqQ] at h
    · have h := integral_mono_ae (hGI.mono_set hQS) ((hIE.mono_set hQS).const_mul Cg)
        (hAE.mono fun _ hz ↦ hz.2)
      rwa [integral_const_mul,hEInt Q hQ hQS,← hEqQ] at h

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_signed_native_gauged_comparable_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_signed_native_gauged_comparable_cutoff
