module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableAscoli
import all JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit

/-! The checked half-plane elliptic estimates are local and therefore
also upgrade the extracted comparable neck limit off collapsed points.
The real edge retains the actual fixed graph Lagrangian. -/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem boundary_comparable_locallyUniform_upgrade
    (hT : form.Tames J) {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {e : M → W} (he : IsEmbedding e) (hei : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hvC : ContinuousOn v (HP ∩ U))
    (hVal : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (HP ∩ U))
    (hLoc : ∀ x ∈ HP ∩ U, ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ HP ∩ O ⊆ HP ∩ U ∧
      ∃ C : ℝ, ∀ᶠ n in atTop, ContMDiffOn IC I ∞ (u n) (HP ∩ O) ∧
        (∀ z ∈ HP ∩ O, mfderivWithin IC I (u n) HP z Complex.I =
          J (u n z) (mfderivWithin IC I (u n) HP z (1 : ℂ))) ∧
        (∀ z ∈ HP ∩ O, ‖fderivWithin ℝ (e ∘ u n) HP z‖ ≤ C) ∧
        (∀ z ∈ O, z.im = 0 → u n z ∈ range j)) :
    ContMDiffOn IC I ∞ v (HP ∩ U) ∧
    (∀ z ∈ HP ∩ U, mfderivWithin IC I v HP z Complex.I =
      J (v z) (mfderivWithin IC I v HP z (1 : ℂ))) ∧
    (∀ z ∈ U, z.im = 0 → v z ∈ range j) ∧
    TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u n) HP)
      (fderivWithin ℝ (e ∘ v) HP) atTop (HP ∩ U) ∧
    (∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) HP) atTop
      ((HP ∩ U) ∩ v ⁻¹' (extChartAt I p).source)) := by
  let S := HP ∩ U
  have hHP : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have huniq : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hthick : HP ⊆ closure (interior HP) := by
    simpa only [boundaryHalfPlane,univ_inter] using
      subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  have hWithin (x : ℂ) (hx : x ∈ S) : 𝓝[S] x = 𝓝[HP] x :=
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hx.2))
  have hvVal (z : ℂ) (hz : z ∈ S) : Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)) :=
    he.isInducing.tendsto_nhds_iff.2 (hVal.tendsto_at hz)
  have hJoint (z : ℂ) (hz : z ∈ S) : Tendsto
      (fun q : ℕ × ℂ ↦ e (u q.1 q.2)) (atTop ×ˢ 𝓝[HP] z) (𝓝 (e (v z))) := by
    rw [← hWithin z hz]
    exact HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hVal
      ((he.continuous.comp_continuousOn hvC) z hz)
  have hvL (z : ℂ) (hz : z ∈ U) (hIm : z.im = 0) : v z ∈ range j := by
    obtain ⟨O,_hO,hzO,_hSub,C,hC⟩ := hLoc z ⟨hIm.ge,hz⟩
    exact hClosed.mem_of_tendsto (hvVal z ⟨hIm.ge,hz⟩) (hC.mono fun _ hn ↦ hn.2.2.2 z hzO hIm)
  have hTarget (p : M) : ∃ A : Set ℂ, IsOpen A ∧ HP ∩ A = S ∩ v ⁻¹' (extChartAt I p).source := by
    have hs : IsOpen (S.domRestrict v ⁻¹' (extChartAt I p).source) :=
      (isOpen_extChartAt_source p).preimage (continuousOn_iff_continuous_domRestrict.1 hvC)
    obtain ⟨V,hV,hVeq⟩ := isOpen_induced_iff.1 hs
    refine ⟨U ∩ V,hU.inter hV,?_⟩
    ext z
    constructor
    · intro hz
      have hzS : z ∈ S := ⟨hz.1,hz.2.1⟩
      refine ⟨hzS,?_⟩
      change (⟨z,hzS⟩ : S) ∈ S.domRestrict v ⁻¹' (extChartAt I p).source
      rw [← hVeq]
      exact hz.2.2
    · intro hz
      refine ⟨hz.1.1,hz.1.2,?_⟩
      change (⟨z,hz.1⟩ : S) ∈ Subtype.val ⁻¹' V
      rw [hVeq]
      exact hz.2
  choose A hA hAeq using hTarget
  have hBounds (p : M) (x : ℂ) (hx : x ∈ HP ∩ A p) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ HP ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) HP z‖ ≤ B := by
    have hx' := (show x ∈ S ∩ v ⁻¹' (extChartAt I p).source by rwa [← hAeq])
    obtain ⟨O,hO,hxO,hOS,C,hC⟩ := hLoc x hx'.1
    obtain ⟨N,hN⟩ := eventually_atTop.1 hC
    have hn (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
    have hs : StrictMono (fun n : ℕ ↦ n+N) := fun _ _ h ↦ Nat.add_lt_add_right h _
    have hl : Tendsto (fun q : ℕ × ℂ ↦ e (u (q.1+N) q.2))
        (atTop ×ˢ 𝓝[HP ∩ O] x) (𝓝 (e (v x))) :=
      ((hJoint x hx'.1).comp (hs.tendsto_atTop.prodMap tendsto_id)).mono_left
        (prod_mono le_rfl (nhdsWithin_mono _ inter_subset_left))
    have hJ (p : M) : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ J.inChart p q.2)
        (univ ×ˢ (extChartAt I p).target) :=
      (J.contDiffOn_inChart p).comp contDiffOn_snd
        (fun _ (h : _ ∈ univ ×ˢ (extChartAt I p).target) ↦ h.2)
    have hJc (k : ℕ) (q : ℂ × E) (hq : q ∈ univ ×ˢ (extChartAt I p).target) :
        TendstoContDiffAt ℝ k (fun _ : ℕ ↦ fun q : ℂ × E ↦ J.inChart p q.2)
          (fun q : ℂ × E ↦ J.inChart p q.2) atTop q :=
      ((hJ p).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hq)
        |>.of_le (by simp)).tendstoContDiffAt_const
    have hh : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ HP ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u (n+N)) HP z‖ ≤ B := by
      by_cases hx₀ : x.im = 0
      · obtain ⟨a,ha⟩ := hvL x hx'.1.2 hx₀
        apply HigherConvergence.exists_local_domain_halfPlane_jets_of_embedded_gradient
          (Jlim := fun _ : ℂ ↦ J) (J := fun _ _ ↦ J)
          he hei hL hT hO hxO hx₀ a p (ha.symm ▸ hx'.2)
          (fun n ↦ (hn n).1) (fun n z hz ↦ (hn n).2.1 z hz)
          (fun n z hz him ↦ (hn n).2.2.2 z hz him) (fun _ _ _ _ ↦ rfl)
          (fun _ ↦ hJ p) (hJ p) hJc
          (fun Q _ hQ ↦ ⟨C,fun n z hz ↦ (hn n).2.2.1 z (hQ hz)⟩)
        simpa only [ha] using hl
      · have hxi : 0 < x.im := lt_of_le_of_ne hx'.1.1 (Ne.symm hx₀)
        let O' := O ∩ {z : ℂ | 0 < z.im}
        have hO' : IsOpen O' := hO.inter (isOpen_lt continuous_const continuous_im)
        have hIncl : O' ⊆ HP ∩ O := fun z hz ↦ ⟨(show 0 < z.im from hz.2).le,hz.1⟩
        have hNHP (z : ℂ) (hz : z ∈ O') : HP ∈ 𝓝 z :=
          mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz.2)
            (fun _ h ↦ h.le)
        obtain ⟨r,hr,hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
          (J := fun _ _ ↦ J) he hei hO' (show x ∈ O' from ⟨hxO,hxi⟩)
          (fun n ↦ (hn n).1.mono hIncl)
          (fun n z hz ↦ by simpa only [mfderivWithin_of_mem_nhds (hNHP z hz)] using (hn n).2.1 z (hIncl hz))
          p (v x) hx'.2 (fun _ ↦ hJ p) (hJ p) hJc
          (fun Q _ hQ ↦ ⟨C,fun n z hz ↦ by
            rw [← fderivWithin_of_mem_nhds (𝕜 := ℝ) (hNHP z (hQ hz))]
            exact (hn n).2.2.1 z (hIncl (hQ hz))⟩)
          (by
            have hHPn := hNHP x ⟨hxO,hxi⟩
            simpa only [nhdsWithin_eq_nhds.2 hHPn, Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq] using
              (hJoint x hx'.1).comp (hs.tendsto_atTop.prodMap tendsto_id))
        obtain ⟨t,ht,htO⟩ := Metric.mem_nhds_iff.1 (hO'.mem_nhds ⟨hxO,hxi⟩)
        refine ⟨min r t/2,half_pos (lt_min hr ht),fun k ↦ ?_⟩
        obtain ⟨B,hB⟩ := hb k
        refine ⟨B,hB.mono fun n hn' z hz ↦ ?_⟩
        have hzO : z ∈ O' := htO (closedBall_subset_ball
          ((half_lt_self (lt_min hr ht)).trans_le (min_le_right _ _)) hz.2)
        rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr (hNHP z hzO)) k,
          iteratedFDerivWithin_univ]
        exact hn' z (closedBall_subset_closedBall
          ((half_le_self (lt_min hr ht).le).trans (min_le_left _ _)) hz.2)
    obtain ⟨r,hr,hb⟩ := hh
    refine ⟨r,hr,fun k ↦ ?_⟩
    obtain ⟨B,hB⟩ := hb k
    obtain ⟨l,hl⟩ := eventually_atTop.1 hB
    exact ⟨B,(eventually_ge_atTop (l+N)).mono fun n hn' z hz ↦ by
      simpa only [Nat.sub_add_cancel (show N ≤ n by omega)] using hl (n-N) (by omega) z hz⟩
  have hSm (p : M) (x : ℂ) (hx : x ∈ HP ∩ A p) :
      ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (extChartAt I p ∘ u n) (HP ∩ ball x r) := by
    have hx' := (show x ∈ S ∩ v ⁻¹' (extChartAt I p).source by rwa [← hAeq])
    obtain ⟨O,hO,hxO,_hOS,C,hC⟩ := hLoc x hx'.1
    have hvM := he.isInducing.tendsto_nhds_iff.2 (hJoint x hx'.1)
    obtain ⟨P,hP,V,hV,hNear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds hx'.2))
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhdsWithin_iff.1
      (hV.and (nhdsWithin_le_nhds (hO.mem_nhds hxO)))
    refine ⟨r,hr,?_⟩
    filter_upwards [hP,hC] with n hn hnu
    have hχ : ContMDiffOn I 𝓘(ℝ,E) ∞ (extChartAt I p) (extChartAt I p).source := by
      simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
    exact contMDiffOn_iff_contDiffOn.1 (hχ.comp
      (hnu.1.mono (fun z hz ↦ ⟨hz.1,(hrV ⟨hz.2,hz.1⟩).2⟩))
      (fun z hz ↦ hNear hn (hrV ⟨hz.2,hz.1⟩).1))
  have hPoint (p : M) (z : ℂ) (hz : z ∈ HP ∩ A p) :
      Tendsto (fun n ↦ extChartAt I p (u n z)) atTop (𝓝 (extChartAt I p (v z))) := by
    have hz' := (show z ∈ S ∩ v ⁻¹' (extChartAt I p).source by rwa [← hAeq])
    exact ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hz'.2)).tendsto.comp (hvVal z hz'.1)
  have hReg (p : M) : ContDiffOn ℝ ∞ (extChartAt I p ∘ v) (HP ∩ A p) :=
    HigherConvergence.contDiffOn_of_local_within_jet_bounds hHP (convex_halfSpace_im_ge 0)
      huniq hthick (hA p) (hPoint p) (hSm p) (hBounds p)
  have hJets (p : M) (k : ℕ) :=
    HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      hHP (convex_halfSpace_im_ge 0) huniq hthick (hA p)
      (hPoint p) (hSm p) (hBounds p) k
  have hVdiff : ContMDiffOn IC I ∞ v S := by
    intro x hx
    let p := v x
    let χ := extChartAt I p
    have hp : v x ∈ χ.source := mem_extChartAt_source p
    have hx' : x ∈ HP ∩ A p := (hAeq p).symm ▸ ⟨hx,hp⟩
    have hh := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
      (contMDiffOn_iff_contDiffOn.2 (hReg p)) (fun z hz ↦ χ.map_source ((hAeq p ▸ hz).2))
    have hLocal : ContMDiffOn IC I ∞ v (HP ∩ A p) :=
      hh.congr (fun z hz ↦ (χ.left_inv ((hAeq p ▸ hz).2)).symm)
    exact (hLocal x hx').mono_of_mem_nhdsWithin
      (inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
        (nhdsWithin_le_nhds ((hA p).mem_nhds hx'.2)))
  have hEbounds (x : ℂ) (hx : x ∈ S) : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ HP ∩ closedBall x r, ‖iteratedFDerivWithin ℝ k (e ∘ u n) HP z‖ ≤ B := by
    let p := v x
    let χ := extChartAt I p
    have hp : v x ∈ χ.source := mem_extChartAt_source p
    have hx' : x ∈ HP ∩ A p := (hAeq p).symm ▸ ⟨hx,hp⟩
    have hχe : ContDiffOn ℝ ∞ (e ∘ χ.symm) χ.target := contMDiffOn_iff_contDiffOn.1
      (hei.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hlimχ := ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp
        (he.isInducing.tendsto_nhds_iff.2 (hJoint x hx))
    have hb := HigherConvergence.exists_local_jets_comp_target huniq
      (isOpen_extChartAt_target p) (χ.map_source hp) hχe (hSm p x hx') hlimχ (hBounds p x hx')
    have hvM := he.isInducing.tendsto_nhds_iff.2 (hJoint x hx)
    obtain ⟨P,hP,V,hV,hNear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds hp))
    obtain ⟨s,hs,hsV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    apply HigherConvergence.exists_local_jets_congr hs _ hb
    exact hP.mono fun n hn z hz ↦ congrArg e (χ.left_inv (hNear hn (hsV ⟨hz.2,hz.1⟩)))
  have hEsm (x : ℂ) (hx : x ∈ S) : ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (e ∘ u n) (HP ∩ ball x r) := by
    obtain ⟨O,hO,hxO,_hOS,C,hC⟩ := hLoc x hx
    obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hxO)
    exact ⟨r,hr,hC.mono fun n hn ↦
      (contMDiffOn_iff_contDiffOn.1 (hei.contMDiff.comp_contMDiffOn hn.1)).mono
        (inter_subset_inter_right _ hrO)⟩
  have hEjets (k : ℕ) :=
    HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      hHP (convex_halfSpace_im_ge 0) huniq hthick hU (fun z hz ↦ hVal.tendsto_at hz) hEsm hEbounds k
  have hDer := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (fun z (hz : z ∈ S) ↦ huniq z hz.1) (hEjets 1)
  refine ⟨hVdiff,?_,hvL,hDer,fun p k ↦ hAeq p ▸ hJets p k⟩
  intro z hz
  let p := v z
  let χ := extChartAt I p
  have hp : v z ∈ χ.source := mem_extChartAt_source p
  have hz' : z ∈ HP ∩ A p := (hAeq p).symm ▸ ⟨hz,hp⟩
  have hcder := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (fun z (hz : z ∈ HP ∩ A p) ↦ huniq z hz.1) (hJets p 1) |>.tendsto_at hz'
  have hcoeff := ((J.contDiffOn_inChart p).continuousOn.continuousAt
    ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hp))).tendsto.comp (hPoint p z hz')
  obtain ⟨O,hO,hzO,_hOS,C,hC⟩ := hLoc z hz
  have hceq : ∀ᶠ n in atTop,
      fderivWithin ℝ (χ ∘ u n) HP z Complex.I = J.inChart p (χ (u n z))
        (fderivWithin ℝ (χ ∘ u n) HP z 1) := by
    filter_upwards [hC,(hvVal z hz).eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with n hn hnp
    apply HigherConvergence.extChart_cauchyRiemann (huniq z hz.1) _ hnp J (hn.2.1 z ⟨hz.1,hzO⟩)
    exact ((hn.1 z ⟨hz.1,hzO⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO.mem_nhds hzO)))).mdifferentiableWithinAt (by simp)
  have hC : Continuous (fun q : (E →L[ℝ] E) × (ℂ →L[ℝ] E) ↦ q.1 (q.2 1)) :=
    continuous_fst.clm_apply ((apply ℝ E (1 : ℂ)).continuous.comp continuous_snd)
  have heq := tendsto_nhds_unique_of_eventuallyEq
    (((apply ℝ E Complex.I).continuous.tendsto _).comp hcder)
    ((hC.tendsto _).comp (hcoeff.prodMk_nhds hcder)) hceq
  have hRead := StableExtraction.fderivWithin_read_extChart (huniq z hz.1)
    (((hVdiff z hz).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU.mem_nhds hz.2)))).mdifferentiableWithinAt (by simp)) hp
  change fderivWithin ℝ (χ ∘ v) HP z Complex.I = J.inChart p (χ (v z))
    (fderivWithin ℝ (χ ∘ v) HP z 1) at heq
  rw [hRead Complex.I,hRead 1,mfderiv_extChartAt_self,J.inChart_extChartAt_self] at heq
  exact heq

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_locallyUniform_upgrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_locallyUniform_upgrade
