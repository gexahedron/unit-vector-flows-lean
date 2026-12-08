module

public import JainFirst.Unconditional.ContinuationLevelClass.OpenBoundaryGraphHalfDiscWholeMark
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentSignedData

/-! True original continuation density plus literal source area control
the whole smaller relative half-disc in its original physical label. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationCentralSmallEnergy ContinuationBubbles ContinuationRemovable ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane



local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)

theorem exists_original_native_signed_half_disc_whole_mark_control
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
    (G : (R2 × M) ≃ₘ^∞⟮(𝓘(ℝ,R2)).prod I,(𝓘(ℝ,R2)).prod I⟯ (R2 × M))
    {Ω : SmoothTwoForm ((𝓘(ℝ,R2)).prod I) (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : ∀ x ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ x v
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D) x v))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsEmbedding e)
    (heS : ContMDiff ((𝓘(ℝ,R2)).prod I) 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hKU : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K) {Vmark : Set M} (hMark : Vmark ∈ 𝓝 p) :
    let L := boundarySourceAffine upper s
    ∃ margin > (0:ℝ), ∃ θ > (0:ℝ),
      ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
        ContMDiffOn IR I ∞ v (closedStrip ∩ V) → MapsTo v (closedStrip ∩ V) K →
        (∀ z ∈ openStrip ∩ V, LocalContinuationEquation D v z) →
        (∀ z ∈ V, z.2 = s.2 → G.symm (z,v z) ∈ range j) →
        ∀ {c a : ℂ} {r : ℝ}, 0 < r →
          HP ∩ closedBall c r ⊆ ball (0:ℂ) 1 ∩ L ⁻¹' V →
          a ∈ HP ∩ ball c (r/2) →
          dist (e (G.symm (L a,v (L a)))) (e (G.symm (s,p))) < margin →
          IntegrableOn (localContinuationDensity D v ∘ L) (HP ∩ closedBall c r) →
          volume.real (HP ∩ closedBall c r) +
            (∫ z in HP ∩ closedBall c r,localContinuationDensity D v (L z)) < θ →
          MapsTo (v ∘ L) (HP ∩ ball c (r/2)) Vmark := by
  dsimp only
  let L := boundarySourceAffine upper s
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let KG := G.symm '' (A ×ˢ K)
  let pG := G.symm (s,p)
  let recover : R2 × M → M := Prod.snd ∘ G
  have hpK : pG ∈ KG := ⟨(s,p),⟨hsA,hp⟩,rfl⟩
  have hKc : IsCompact KG := (hA.prod hK).image G.symm.contMDiff.continuous
  have hh : Continuous recover := continuous_snd.comp G.contMDiff.continuous
  have hN : recover ⁻¹' Vmark ∈ 𝓝 pG := by
    apply hh.continuousAt.preimage_mem_nhds
    simpa only [recover,pG,Function.comp_apply,Diffeomorph.apply_symm_apply] using hMark
  obtain ⟨margin,hmargin,δ,hδ,hClosed⟩ := exists_open_boundary_graph_half_disc_whole_mark_control
    (J := J) hω U hT hL hLC he heS hKc hKU hpK hN
  obtain ⟨B,hB,hSigned⟩ := exists_signed_gauged_boundary_neck_data hf D G Ω hA hK upper hs
  refine ⟨margin,hmargin,δ/B,div_pos hδ hB,?_⟩
  intro v V hV hVA hv hVK hEq hTrace c a r hr hD ha hNear hInt hSmall
  let T := HP ∩ closedBall c r
  let O := ball (0:ℂ) 1 ∩ L ⁻¹' V
  let w := (fun z ↦ G.symm (z,v z)) ∘ L
  have hT0 : boundaryNeckHalfAnnulus c 0 r = T := by
    ext z
    change (0 ≤ z.im ∧ 0 ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ r) ↔ (0 ≤ z.im ∧ dist z c ≤ r)
    simp only [norm_nonneg,true_and,dist_eq_norm]
  obtain ⟨hO,hO1,hMap,hSmooth,hCR,hArea⟩ := hSigned hV hv hEq hVK hVA
    (c := c) (a := 0) (b := r) (hT0.symm ▸ hD) (hT0.symm ▸ hInt)
  have hKmap : MapsTo w (HP ∩ O) KG := fun z hz ↦
    ⟨(L z,v (L z)),⟨hVA (hMap hz).2,hVK (hMap hz)⟩,rfl⟩
  have hTr (z : ℂ) (hz : z ∈ O) (hi : z.im = 0) : w z ∈ range j :=
    hTrace (L z) hz.2 (boundarySourceAffine_trace upper s hi)
  have hAreaSmall : (∫ z in T,boundaryAreaDensity Ω w HP z) < δ := by
    rw [hT0] at hArea
    exact hArea.trans_lt (by simpa only [mul_comm B] using (lt_div_iff₀ hB).1 hSmall)
  intro z hz
  have h := hClosed hO hO1 hSmooth hKmap hCR hTr hr hD ha hNear hAreaSmall hz
  change recover (w z) ∈ Vmark at h
  simpa only [recover,w,Function.comp_apply,Diffeomorph.apply_symm_apply] using h

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_signed_half_disc_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_signed_half_disc_whole_mark_control
