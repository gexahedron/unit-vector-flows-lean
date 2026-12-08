module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingGraphGradientTransfer
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLift
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.HolomorphicGraphCentralGradient
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphVerticalTame

/-! Uniform gradient bound for the original central moving comparison
strips, with the genuine two branes and original continuation density. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιg" => (Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F))
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

theorem exists_original_moving_central_gradient
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile P)
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) P)
        (fun _ ↦ range j₁) input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → |z.1| ≤ 5 / 4 → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p) := by
  let A : Set R2 := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  by_cases hKempty : K.Nonempty
  swap
  · refine ⟨1,zero_lt_one,0,le_rfl,?_⟩
    intro input output u hconf
    exact (hKempty ⟨stripMap u.map (0,0), hconf (by simp [closedStrip])⟩).elim
  let J := continuationGaugedGraphACS W forward hf D
  let KG := confinedGraphSet W forward A K
  have hKG : IsCompact KG := confinedGraphSet_isCompact W forward hA hK
  obtain ⟨Cbase,hCbase,U,hGU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph
    form J (gaugedGraphACS_horizontal W forward hf D) (gaugedGraphACS_vertical_tame W forward hf D) hKG
  let Ω := (graphPlaneForm Cbase hCbase.ne').prod form
  let ΩU : SmoothTwoForm Ig U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate Cbase hCbase.ne').prod hf
  have hΩU : ΩU.IsNondegenerate := hΩ.mpullback_subtype_val U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun _ hp v hv ↦ hTame _ hp v hv)
  let jG₀ := Prod.map (graphBoundaryLine 0) j₀
  let jG₁ := Prod.map (graphBoundaryLine 1) j₁
  have hG₀ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) jG₀ := by
    exact graphProductLabel_isLagrangian Cbase hCbase.ne' 0 hf hj₀
  have hG₁ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₁) jG₁ :=
    graphProductLabel_isLagrangian Cbase hCbase.ne' 1 hf hj₁
  let jU₀ := openGraphLabel U hG₀.isImmersion.contMDiff.continuous
  let jU₁ := openGraphLabel U hG₁.isImmersion.contMDiff.continuous
  have hU₀ := openGraphLabel_isLagrangian U hΩ hG₀
  have hU₁ := openGraphLabel_isLagrangian U hΩ hG₁
  have hcU₀ : IsClosed (range jU₀) :=
    openGraphLabel_closed U _ (graphProductLabel_closed 0 hclosed₀)
  have hcU₁ : IsClosed (range jU₁) :=
    openGraphLabel_closed U _ (graphProductLabel_closed 1 hclosed₁)
  let KU : Set U := Subtype.val ⁻¹' KG
  have hKU : IsCompact KU := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2
    have he : (Subtype.val : U → R2 × M) '' KU = KG := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hx
        exact ⟨⟨x,hGU hx⟩,hx,rfl⟩
    have hh : IsCompact ((Subtype.val : U → R2 × M) '' KU) := he.symm ▸ hKG
    exact hh
  let iU : U → R2 × Y := ιg ∘ Subtype.val
  have hig : ContMDiff Ig 𝓘(ℝ, R2 × Y) ∞ ιg := by
    exact (contMDiff_fst : ContMDiff Ig Ib ∞ (Prod.fst : R2 × M → R2)).prodMk_space
      ((ι).contMDiff.comp contMDiff_snd)
  have hiU : ContMDiff Ig 𝓘(ℝ, R2 × Y) 1 iU := (hig.of_le (by simp)).comp contMDiff_subtype_val
  have hie : IsEmbedding iU :=
    (IsEmbedding.id.prodMap (ι).isEmbedding).comp U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  obtain ⟨δg,hδg,Cg,hCg,hgrad⟩ :=
    exists_holomorphic_graph_central_gradient hΩU hiU hie hJU hU₀ hU₁ hcU₀ hcU₁ hKU
  have hball {z : R2} {r : ℝ} (hz : |z.1| ≤ 5/4) (hr : r ≤ 1/4) :
      ball z r ∩ closedStrip ⊆ A := by
    intro q hq
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    exact ⟨⟨by linarith [(abs_lt.1 hd.1).1,(abs_le.1 hz).1],
      by linarith [(abs_lt.1 hd.1).2,(abs_le.1 hz).2]⟩,hq.2⟩
  obtain ⟨CE,hCE,henergy⟩ := exists_movingGraph_energy_density_le W forward hf D Ω hA hK
  have hgraphNonneg : ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) P)
        (fun _ ↦ range j₁) input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ p ∈ A ∩ openStrip, 0 ≤ Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (straightenedSourceGraph W forward u.map) p := by
    intro input output u hConf p hp
    have hpS : p ∈ closedStrip := ⟨hp.2.1.le,hp.2.2.le⟩
    let w := straightenedSourceGraph W forward u.map
    have hwK : w p ∈ KG := straightenedSourceGraph_mapsTo_confined W forward
      (u := u.map) (S := A ∩ closedStrip) inter_subset_left inter_subset_right
      (fun _ h ↦ hConf h.2) ⟨hp.1,hpS⟩
    have hEq := continuation_gauged_graph_equation W forward hf u hp.2
    rw [isComplexLinearMap_stdComplexLine_iff] at hEq
    simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hEq
    change 0 ≤ Ω.floerEnergyDensity _ _ w p
    erw [SmoothTwoForm.floerEnergyDensity_zero, hEq]
    by_cases h : mfderiv Ib Ig w p stdComplexLineReal = 0
    · simp only [h, SmoothBundleForm.eval₂_zero_left, le_refl]
    · exact (hTame (w p) (hGU hwK) _ h).le
  have hGraph : ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) P)
        (fun _ ↦ range j₁) input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      ball z r ∩ closedStrip ⊆ A → |z.1| ≤ 5 / 4 →
      r ^ 2 + ∫ p in ball z r ∩ closedStrip, Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (straightenedSourceGraph W forward u.map) p < δg →
      r ^ 2 * ‖fderivWithin ℝ (ιg ∘ straightenedSourceGraph W forward u.map) closedStrip z‖ ^ 2 ≤ Cg *
        (r ^ 2 + ∫ p in ball z r ∩ closedStrip, Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (straightenedSourceGraph W forward u.map) p) := by
    intro input output u hConf z r hz hr hr4 hBA hsz hE
    let B := ball z r ∩ closedStrip
    let w := straightenedSourceGraph W forward u.map
    have hConfG : MapsTo w B KG :=
      straightenedSourceGraph_mapsTo_confined W forward hBA inter_subset_right (fun _ h ↦ hConf h.2)
    have hConfU : MapsTo w B U := fun _ h ↦ hGU (hConfG h)
    have hzB : z ∈ B := ⟨mem_ball_self hr,hz⟩
    let wU := openGraphLift U ⟨w z,hConfU hzB⟩ w
    have hw := straightenedSourceGraph_smooth W forward u.map u.smooth
    have hwU : ContMDiffOn Ib Ig 3 wU B :=
      openGraphLift_smooth_on U _ ((hw.of_le (by simp)).mono inter_subset_right) hConfU
    have hread : EqOn ((Subtype.val : U → R2 × M) ∘ wU) w B :=
      fun _ h ↦ openGraphLift_read U _ w (hConfU h)
    have hread' (p : R2) (hp : p ∈ B) : (wU p : R2 × M) = w p := hread hp
    have hconfU : MapsTo wU B KU := by
      intro p hp
      change (wU p : R2 × M) ∈ KG
      rw [hread' p hp]
      exact hConfG hp
    have hLocal (p : R2) (hp : p ∈ ball z r) (hpI : p ∈ openStrip) :
        ∀ᶠ q in 𝓝 p, w q ∈ U := by
      have hN := (isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨hp,hpI⟩
      exact Filter.mem_of_superset hN (fun _ h ↦ hConfU ⟨h.1,h.2.1.le,h.2.2.le⟩)
    have hEqU (p : R2) (hp : p ∈ ball z r) (hpI : p ∈ openStrip) :
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (JU.almostComplexStructureAt (wU p)) (mfderiv Ib Ig wU p).toLinearMap :=
      openGraphLift_preserves_graph_equation U _ (hLocal p hp hpI)
        (continuation_gauged_graph_equation W forward hf u hpI)
    have hL (p : R2) (hp : p ∈ ball z r) (hp0 : p.2 = 0) : wU p ∈ range jU₀ := by
      have hpB : p ∈ B := ⟨hp,by simp [closedStrip,hp0]⟩
      rw [openGraphLabel_range, mem_preimage, hread' p hpB, graphProductLabel_range, hLower]
      exact straightenedSourceGraph_lower W forward u.map P hp0 (u.atLower _)
    have hU' (p : R2) (hp : p ∈ ball z r) (hp1 : p.2 = 1) : wU p ∈ range jU₁ := by
      have hpB : p ∈ B := ⟨hp,by simp [closedStrip,hp1]⟩
      rw [openGraphLabel_range, mem_preimage, hread' p hpB, graphProductLabel_range]
      exact straightenedSourceGraph_upper W forward u.map hp1 (u.atUpper _)
    have hDensity :
        ΩU.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) wU =ᵐ[volume.restrict B]
          Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w := by
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter
        (isClosed_Icc.preimage continuous_snd).measurableSet),
        ae_restrict_of_ae (closedStrip_ae_le_openStrip (S := B) inter_subset_right)] with p hp hpo
      exact openGraphLift_preserves_density U _ (hLocal p hp.1 (hpo hp)) Ω
    have hInt : IntegrableOn (Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) B := by
      -- Established by the original compact energy bound on the interiors.
      apply graph_relative_energy_integrable (e := continuationDensity D u.map) (C := CE) hr
      · exact u.finiteEnergy.mono_set_ae (closedStrip_ae_le_openStrip inter_subset_right)
      · exact by
          have hO : IsOpen (ball z r ∩ openStrip) := isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd)
          apply Ω.continuousOn_floerEnergyDensity hO ((hw.of_le (by simp)).mono
            (fun _ h ↦ ⟨h.2.1.le,h.2.2.le⟩))
          all_goals
            simp_rw [SmoothTwoForm.hamiltonianVectorField_const]
            exact ((contMDiff_zeroSection (IB := Ig) (n := ∞) ℝ (TangentSpace Ig)).continuous.comp continuous_snd).continuousOn
      · exact by
          intro p hp
          have hpB : p ∈ B := ⟨hp.1,hp.2.1.le,hp.2.2.le⟩
          have hpA := hBA hpB
          exact ⟨hgraphNonneg u hConf p ⟨hpA,hp.2⟩, henergy u hp.2 hpA (hConf hpB.2)⟩
    have hIu := hInt.congr hDensity.symm
    have h := hgrad hz hsz hr hr4 hwU hEqU hL hU' hconfU hIu (by
      rw [integral_congr_ae hDensity]; exact hE)
    rw [integral_congr_ae hDensity] at h
    have hnd : ball z r ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_self hr)
    have hfd : fderivWithin ℝ (iU ∘ wU) closedStrip z =
        fderivWithin ℝ (ιg ∘ w) closedStrip z := by
      have hd0 (f : R2 → R2 × Y) : fderivWithin ℝ f B z = fderivWithin ℝ f closedStrip z := by
        change fderivWithin ℝ f (ball z r ∩ closedStrip) z = _
        rw [inter_comm, fderivWithin_inter hnd]
      rw [← hd0 (iU ∘ wU), ← hd0 (ιg ∘ w)]
      exact fderivWithin_congr (fun p hp ↦ congrArg ιg (hread' p hp)) (congrArg ιg (hread' z hzB))
    simpa only [hfd] using h
  obtain ⟨δ,hδ,C,hC,h⟩ := transfer_moving_graph_gradient W forward Ω hA hK hf hδg hCg hGraph hgraphNonneg
  refine ⟨δ,hδ,C,hC,?_⟩
  intro input output u hConf z r hz hsz hr hr4 hE
  exact h u hConf hz hr hr4 (hball hsz hr4) hsz hE

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_original_moving_central_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_original_moving_central_gradient
