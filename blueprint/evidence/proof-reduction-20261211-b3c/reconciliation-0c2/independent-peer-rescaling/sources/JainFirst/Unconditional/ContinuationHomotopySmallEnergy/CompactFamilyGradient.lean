module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.HolomorphicGraphCentralGradient

/-!
# Uniform small energy for a compact smooth family

The compact parameter is a constant coordinate in the target. Thus one fixed
holomorphic-curve estimate supplies constants for every parameter, including
both original boundary labels. Tameness is required only pointwise on the
compact physical carrier; the open tame neighborhood is constructed here.
No uniform chart bound or small-energy estimate is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open ContinuationCentralSmallEnergy Extraction.SmallEnergy Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M F₀ B₀ N₀ F₁ B₁ N₁ Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace B₀] {I₀ : ModelWithCorners ℝ F₀ B₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace B₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace B₁] {I₁ : ModelWithCorners ℝ F₁ B₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace B₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ip" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Restriction to the open tame locus gives the confined estimate under
pointwise positivity on the compact carrier alone. -/
theorem exists_confined_locally_tame_gradient
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i) (hie : IsEmbedding i)
    (J : SmoothAlmostComplexStructure I M)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {K : Set M} (hK : IsCompact K) (hTame : K ⊆ graphTameLocus form J) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃u : R2 → M⦄ ⦃z : R2⦄ ⦃r : ℝ⦄,
      z ∈ closedStrip → |z.1| ≤ 5 / 4 → 0 < r → r ≤ 1 / 4 →
      ContMDiffOn Ib I 3 u closedStrip →
      (∀ q ∈ ball z r, q ∈ openStrip → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (u q)) (mfderiv Ib I u q).toLinearMap) →
      (∀ q ∈ ball z r, q.2 = 0 → u q ∈ range j₀) →
      (∀ q ∈ ball z r, q.2 = 1 → u q ∈ range j₁) →
      MapsTo u (ball z r ∩ closedStrip) K →
      IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u)
        (ball z r ∩ closedStrip) →
      r ^ 2 + ∫ q in ball z r ∩ closedStrip,
        form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ u) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in ball z r ∩ closedStrip,
          form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u q) := by
  let U : Opens M := ⟨graphTameLocus form J, graphTameLocus_isOpen form J⟩
  let ΩU : SmoothTwoForm I U :=
    SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form
  let JU := restrictGraphStructure J U
  have hΩU : ΩU.IsNondegenerate := hf.mpullback_subtype_val U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun _ h ↦ h)
  let jU₀ := openGraphLabel U hj₀.isImmersion.contMDiff.continuous
  let jU₁ := openGraphLabel U hj₁.isImmersion.contMDiff.continuous
  have hU₀ := openGraphLabel_isLagrangian U hf hj₀
  have hU₁ := openGraphLabel_isLagrangian U hf hj₁
  have hcU₀ : IsClosed (range jU₀) := openGraphLabel_closed U _ hc₀
  have hcU₁ : IsClosed (range jU₁) := openGraphLabel_closed U _ hc₁
  let KU : Set U := Subtype.val ⁻¹' K
  have hKU : IsCompact KU := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2
    have he : (Subtype.val : U → M) '' KU = K := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hx
        exact ⟨⟨x,hTame hx⟩,hx,rfl⟩
    exact he.symm ▸ hK
  let iU : U → Y := i ∘ Subtype.val
  have hiU : ContMDiff I 𝓘(ℝ, Y) 1 iU := hi.comp contMDiff_subtype_val
  have hieU : IsEmbedding iU := hie.comp U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  obtain ⟨δ,hδ,C,hC,hgrad⟩ := exists_holomorphic_graph_central_gradient
    hΩU hiU hieU hJU hU₀ hU₁ hcU₀ hcU₁ hKU
  refine ⟨δ,hδ,C,hC,?_⟩
  intro u z r hz hsz hr hr4 hu he hL hR hConf hInt hE
  let B := ball z r ∩ closedStrip
  have hzB : z ∈ B := ⟨mem_ball_self hr,hz⟩
  have hConfU : MapsTo u B U := fun _ h ↦ hTame (hConf h)
  let w := openGraphLift U ⟨u z,hConfU hzB⟩ u
  have hw : ContMDiffOn Ib I 3 w B :=
    openGraphLift_smooth_on U _ (hu.mono inter_subset_right) hConfU
  have hread (p : R2) (hp : p ∈ B) : (w p : M) = u p :=
    openGraphLift_read U _ u (hConfU hp)
  have hwConf : MapsTo w B KU := by
    intro p hp
    change (w p : M) ∈ K
    rw [hread p hp]
    exact hConf hp
  have hLocal (p : R2) (hp : p ∈ ball z r) (hpo : p ∈ openStrip) :
      ∀ᶠ q in 𝓝 p, u q ∈ U := by
    have hN := (isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨hp,hpo⟩
    exact Filter.mem_of_superset hN (fun _ h ↦ hConfU ⟨h.1,h.2.1.le,h.2.2.le⟩)
  have hwEq (p : R2) (hp : p ∈ ball z r) (hpo : p ∈ openStrip) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (JU.almostComplexStructureAt (w p)) (mfderiv Ib I w p).toLinearMap :=
    openGraphLift_preserves_graph_equation U _ (hLocal p hp hpo) (he p hp hpo)
  have hwL (p : R2) (hp : p ∈ ball z r) (hp0 : p.2 = 0) : w p ∈ range jU₀ := by
    have hpB : p ∈ B := ⟨hp,by simp [closedStrip,hp0]⟩
    rw [openGraphLabel_range, mem_preimage, hread p hpB]
    exact hL p hp hp0
  have hwR (p : R2) (hp : p ∈ ball z r) (hp1 : p.2 = 1) : w p ∈ range jU₁ := by
    have hpB : p ∈ B := ⟨hp,by simp [closedStrip,hp1]⟩
    rw [openGraphLabel_range, mem_preimage, hread p hpB]
    exact hR p hp hp1
  have hDensity :
      ΩU.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w =ᵐ[volume.restrict B]
        form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u := by
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter
      (isClosed_Icc.preimage continuous_snd).measurableSet),
      ae_restrict_of_ae (closedStrip_ae_le_openStrip (S := B) inter_subset_right)] with p hp hpo
    exact openGraphLift_preserves_density U _ (hLocal p hp.1 (hpo hp)) form
  have h := hgrad hz hsz hr hr4 hw hwEq hwL hwR hwConf
    (hInt.congr hDensity.symm) (by rw [integral_congr_ae hDensity]; exact hE)
  rw [integral_congr_ae hDensity] at h
  have hnd : ball z r ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_self hr)
  have hd0 (f : R2 → Y) : fderivWithin ℝ f B z = fderivWithin ℝ f closedStrip z := by
    change fderivWithin ℝ f (ball z r ∩ closedStrip) z = _
    rw [inter_comm, fderivWithin_inter hnd]
  have hfd : fderivWithin ℝ (iU ∘ w) closedStrip z =
      fderivWithin ℝ (i ∘ u) closedStrip z := by
    rw [← hd0 (iU ∘ w), ← hd0 (i ∘ u)]
    exact fderivWithin_congr (fun p hp ↦ congrArg i (hread p hp)) (congrArg i (hread z hzB))
  simpa only [hfd] using h

/-- A compact smooth real family has one closed-strip small-energy
threshold and one derivative constant on its common physical carrier. The
constants are chosen before the original parameter and the curve. -/
theorem exists_compact_family_holomorphic_gradient
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i) (hie : IsEmbedding i)
    (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {A : Set ℝ} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hTame : ∀ a ∈ A, ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 →
      0 < form.eval₂ x v (J.tangentEndomorphism ((a,0),x) v)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ a ∈ A, ∀ ⦃u : R2 → M⦄ ⦃z : R2⦄ ⦃r : ℝ⦄,
      z ∈ closedStrip → |z.1| ≤ 5 / 4 → 0 < r → r ≤ 1 / 4 →
      ContMDiffOn Ib I 3 u closedStrip →
      (∀ q ∈ ball z r, q ∈ openStrip → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt ((a,0),u q)) (mfderiv Ib I u q).toLinearMap) →
      (∀ q ∈ ball z r, q.2 = 0 → u q ∈ range j₀) →
      (∀ q ∈ ball z r, q.2 = 1 → u q ∈ range j₁) →
      MapsTo u (ball z r ∩ closedStrip) K →
      IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u)
        (ball z r ∩ closedStrip) →
      r ^ 2 + ∫ q in ball z r ∩ closedStrip,
        form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ u) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in ball z r ∩ closedStrip,
          form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u q) := by
  let Ω : SmoothTwoForm Ip (R2 × M) := (graphPlaneForm 1 one_ne_zero).prod form
  have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate 1 one_ne_zero).prod hf
  let Jp := frozenFamilyStructure J
  let Kp : Set (R2 × M) := (graphBoundaryLine 0 '' A) ×ˢ K
  have hKp : IsCompact Kp :=
    (hA.image (continuous_id.prodMk continuous_const)).prod hK
  have hJp : Kp ⊆ graphTameLocus Ω Jp := by
    rintro ⟨p,x⟩ ⟨⟨a,ha,rfl⟩,hx⟩
    exact frozenFamilyStructure_tame_at form J ((a,0),x) (hTame a ha x hx)
  let jp₀ := Prod.map (graphBoundaryLine 0) j₀
  let jp₁ := Prod.map (graphBoundaryLine 0) j₁
  have hjp₀ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) jp₀ :=
    graphProductLabel_isLagrangian 1 one_ne_zero 0 hf hj₀
  have hjp₁ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₁) jp₁ :=
    graphProductLabel_isLagrangian 1 one_ne_zero 0 hf hj₁
  let ip : R2 × M → R2 × Y := Prod.map id i
  have hip : ContMDiff Ip 𝓘(ℝ, R2 × Y) 1 ip :=
    (contMDiff_fst : ContMDiff Ip Ib 1 (Prod.fst : R2 × M → R2)).prodMk_space
      (hi.comp contMDiff_snd)
  have hipE : IsEmbedding ip := IsEmbedding.id.prodMap hie
  obtain ⟨δ,hδ,C,hC,hgrad⟩ := exists_confined_locally_tame_gradient hΩ hip hipE Jp
    hjp₀ hjp₁ (graphProductLabel_closed 0 hc₀) (graphProductLabel_closed 0 hc₁) hKp hJp
  refine ⟨δ,hδ,C,hC,?_⟩
  intro a ha u z r hz hsz hr hr4 hu he hL hR hConf hInt hE
  let B := ball z r ∩ closedStrip
  let up := frozenFamilyLift a u
  have huDiff (q : R2) (hq : q ∈ openStrip) : MDifferentiableAt Ib I u q := by
    have hqS : q ∈ closedStrip := ⟨hq.1.le,hq.2.le⟩
    exact (hu q hqS).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
        (fun _ h ↦ ⟨h.1.le,h.2.le⟩))
  have hupEq (q : R2) (hq : q ∈ ball z r) (hqo : q ∈ openStrip) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jp.almostComplexStructureAt (up q)) (mfderiv Ib Ip up q).toLinearMap :=
    frozenFamilyLift_holomorphic J (huDiff q hqo) a (he q hq hqo)
  have hupL (q : R2) (hq : q ∈ ball z r) (hq0 : q.2 = 0) : up q ∈ range jp₀ := by
    rw [graphProductLabel_range]
    exact ⟨rfl,hL q hq hq0⟩
  have hupR (q : R2) (hq : q ∈ ball z r) (hq1 : q.2 = 1) : up q ∈ range jp₁ := by
    rw [graphProductLabel_range]
    exact ⟨rfl,hR q hq hq1⟩
  have hupConf : MapsTo up B Kp :=
    fun _ h ↦ ⟨⟨a,ha,rfl⟩,hConf h⟩
  have hDensity :
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) up =ᵐ[volume.restrict B]
        form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u := by
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter
      (isClosed_Icc.preimage continuous_snd).measurableSet),
      ae_restrict_of_ae (closedStrip_ae_le_openStrip (S := B) inter_subset_right)] with q hq hqo
    exact frozenFamilyLift_density form (huDiff q (hqo hq)) a
  have h := hgrad hz hsz hr hr4 (frozenFamilyLift_smooth_on hu a)
    hupEq hupL hupR hupConf (hInt.congr hDensity.symm)
    (by rw [integral_congr_ae hDensity]; exact hE)
  rw [integral_congr_ae hDensity] at h
  have hdiff : DifferentiableWithinAt ℝ (i ∘ u) closedStrip z :=
    ((contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn (hu.of_le (by norm_num)))).differentiableOn
      one_ne_zero) z hz
  have hder : fderivWithin ℝ (ip ∘ up) closedStrip z =
      (0 : R2 →L[ℝ] R2).prod (fderivWithin ℝ (i ∘ u) closedStrip z) := by
    exact ((hasFDerivWithinAt_const ((a,0) : R2) z closedStrip).prodMk
      hdiff.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z hz)
  have hnorm : ‖fderivWithin ℝ (ip ∘ up) closedStrip z‖ =
      ‖fderivWithin ℝ (i ∘ u) closedStrip z‖ := by
    rw [hder, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    simp
  change r ^ 2 * ‖fderivWithin ℝ (ip ∘ up) closedStrip z‖ ^ 2 ≤
    C * (r ^ 2 + ∫ q in ball z r ∩ closedStrip,
      form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u q) at h
  rw [hnorm] at h
  exact h

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
