module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingWindow

/-! The literal original, possibly Hamiltonian-perturbed, continuation
maps furnish the boundary neck graph equation and its area bound. Both
edges use the same orientation-preserving source affine chart; the upper
edge reverses both source directions. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

omit [I.Boundaryless] in
theorem exists_signed_gauged_boundary_neck_data
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M)) (Ω : SmoothTwoForm IG (R2 × M))
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) :
    let L := boundarySourceAffine upper s
    let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
    ∃ C > 0, ∀ {v : R2 → M} {V : Set R2}, IsOpen V →
      ContMDiffOn IR I ∞ v (closedStrip ∩ V) →
      (∀ z ∈ openStrip ∩ V, LocalContinuationEquation D v z) →
      MapsTo v (closedStrip ∩ V) K → V ⊆ A →
      ∀ {c : ℂ} {a b : ℝ},
        let T := boundaryNeckHalfAnnulus c a b
        let O := ball (0 : ℂ) 1 ∩ L ⁻¹' V
        let u := (fun z ↦ G.symm (z,v z)) ∘ L
        T ⊆ O → IntegrableOn (localContinuationDensity D v ∘ L) T →
        IsOpen O ∧ O ⊆ {z | z.im < 1} ∧
        MapsTo L (HP ∩ O) (closedStrip ∩ V) ∧
        ContMDiffOn IC IG ∞ u (HP ∩ O) ∧
        (∀ z ∈ O, 0 < z.im → mfderiv IC IG u z Complex.I =
          J (u z) (mfderiv IC IG u z (1 : ℂ))) ∧
        (∫ z in T,boundaryAreaDensity Ω u HP z) ≤
          C * (volume.real T + ∫ z in T,localContinuationDensity D v (L z)) := by
  dsimp only
  obtain ⟨C,hC,hArea⟩ := exists_local_gauged_graph_area_le G hf D Ω hA hK
  refine ⟨C,hC,?_⟩
  intro v V hV hv hEq hvK hVA c a b hTO hMass
  let T := boundaryNeckHalfAnnulus c a b
  let O := ball (0 : ℂ) 1 ∩ (boundarySourceAffine upper s) ⁻¹' V
  let u := (fun q ↦ G.symm (q,v q)) ∘ boundarySourceAffine upper s
  let L := boundarySourceAffine upper s
  let w : R2 → R2 × M := fun q ↦ G.symm (q,v q)
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  have hL : ContMDiff IC IR ∞ L := boundarySourceAffine_smooth upper s
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage hL.continuous)
  have hO1 (z : ℂ) (hz : z ∈ O) : z.im < 1 :=
    (le_abs_self z.im).trans_lt ((Complex.abs_im_le_norm z).trans_lt
      (by simpa only [mem_ball,dist_zero_right] using hz.1))
  have hLO : MapsTo L (HP ∩ O) (closedStrip ∩ V) :=
    fun _ hz ↦ ⟨boundarySourceAffine_mem_strip upper hs le_rfl ⟨hz.1,hz.2.1⟩,hz.2.2⟩
  have hw : ContMDiffOn IR IG ∞ w (closedStrip ∩ V) :=
    G.symm.contMDiff.comp_contMDiffOn (contMDiff_id.contMDiffOn.prodMk hv)
  have hu : ContMDiffOn IC IG ∞ u (HP ∩ O) := hw.comp hL.contMDiffOn hLO
  have hOpen (z : ℂ) (hz : z ∈ O) (hi : 0 < z.im) : L z ∈ openStrip ∩ V :=
    ⟨boundarySourceAffine_mem_openStrip upper hs le_rfl hz.1 hi,hz.2⟩
  have hVd (z : ℂ) (hz : z ∈ O) (hi : 0 < z.im) : MDifferentiableAt IR I v (L z) := by
    have hm : closedStrip ∩ V ∈ 𝓝 (L z) :=
      mem_of_superset (((isOpen_Ioo.preimage continuous_snd).inter hV).mem_nhds (hOpen z hz hi))
        (fun q (hq : q ∈ openStrip ∩ V) ↦ ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2⟩)
    exact ((hv _ (hLO ⟨hi.le,hz⟩)).contMDiffAt hm).mdifferentiableAt (by simp)
  have hWd (z : ℂ) (hz : z ∈ O) (hi : 0 < z.im) : MDifferentiableAt IR IG w (L z) :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp (L z)
      (mdifferentiableAt_id.prodMk (hVd z hz hi))
  refine ⟨hO,hO1, hLO, hu, ?_, ?_⟩
  · exact fun z hz hi ↦ boundarySourceAffine_graph_equation upper s J (hWd z hz hi)
      (local_gauged_graph_equation G hf (hVd z hz hi) (hEq _ (hOpen z hz hi)))
  · have hTc : IsCompact T := boundaryNeckHalfAnnulus_isCompact _ _ _
    have hOne : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) T :=
      integrableOn_const hTc.measure_lt_top.ne
    have hAreaInt : IntegrableOn (boundaryAreaDensity Ω u HP) T :=
      boundary_neck_integrable_area hO (hu.of_le (by simp)) hTc
        (fun z hz ↦ ⟨hz.1,hTO hz⟩)
    have hh : ∫ z in T,boundaryAreaDensity Ω u HP z ≤
        ∫ z in T,C * (1 + localContinuationDensity D v (L z)) := by
      apply integral_mono_ae hAreaInt ((hOne.add hMass).const_mul C)
      have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      filter_upwards [ae_restrict_mem hTc.measurableSet,ae_restrict_of_ae hAe] with z hz hi
      have hzo := hTO hz
      have hpos : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hi)
      change boundaryAreaDensity Ω (w ∘ L) HP z ≤ _
      rw [boundarySourceAffine_area_eq upper s Ω (hWd z hzo hpos) hpos]
      exact hArea (hVd z hzo hpos) (hEq _ (hOpen z hzo hpos)) (hVA hzo.2)
        (hvK (hLO ⟨hpos.le,hzo⟩))
    refine hh.trans_eq ?_
    have hI := integral_add hOne hMass
    change (∫ z in T,(1 : ℝ) + localContinuationDensity D v (L z)) =
      (∫ _ in T,(1 : ℝ)) + ∫ z in T,localContinuationDensity D v (L z) at hI
    rw [integral_const_mul,hI]
    simp [T,L]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_signed_gauged_boundary_neck_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_signed_gauged_boundary_neck_data
