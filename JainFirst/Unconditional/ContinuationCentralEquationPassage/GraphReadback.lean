module

public import JainFirst.StripBubbleFlowJetTransport
public import JainFirst.StripBubbleChartJetBounds
public import JainFirst.StripBubble4Regularity
public import JainFirst.Unconditional.EquationPassage.Straightened
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
import all JainFirst.StripCompactnessRescaling

/-! A fixed smooth map of the graph target preserves convergence of every
canonical chart derivative on the original closed source window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} 
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

theorem closed_graph_jets_readback {P : M → N} (hP : ContMDiff I I' ∞ P)
    {u : ℕ → ℂ → M} {v : ℂ → M} {V : Set ℂ} (hV : IsOpen V)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (complexStrip ∩ V))
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (complexStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn u v atTop (complexStrip ∩ V))
    (hj : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    (p : N) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ u n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v) complexStrip) atTop
      ((complexStrip ∩ V) ∩ (P ∘ v) ⁻¹' (extChartAt I' p).source) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  let q := v x
  let χ := extChartAt I q
  let τ := extChartAt I' p
  let S := complexStrip
  let T := χ.source ∩ P ⁻¹' τ.source
  have hTo : IsOpen T := (isOpen_extChartAt_source q).inter
    ((isOpen_extChartAt_source p).preimage hP.continuous)
  have hxT : v x ∈ T := ⟨mem_extChartAt_source q,hx.2⟩
  let G := τ ∘ P ∘ χ.symm
  let U := χ.target ∩ (P ∘ χ.symm) ⁻¹' τ.source
  have hg1 : ContMDiffOn 𝓘(ℝ, E) I' ∞ (P ∘ χ.symm) χ.target :=
    hP.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)
  have hU : IsOpen U := hg1.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target q) (isOpen_extChartAt_source p)
  have hg : ContDiffOn ℝ ∞ G U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := I') (x := p)).comp (hg1.mono inter_subset_left)
      (fun ξ hξ ↦ by simpa only [τ, extChartAt_source] using hξ.2))
  have hjoint (z : ℂ) (hz : z ∈ S ∩ V) :
      Tendsto (fun r : ℕ × ℂ ↦ u r.1 r.2) (atTop ×ˢ 𝓝[S] z) (𝓝 (v z)) := by
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
      (hv.continuousOn z hz)
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hV.mem_nhds hz.2))] at h
  have hnear := (hjoint x hx.1).eventually (hTo.mem_nhds hxT)
  obtain ⟨P₀,hP₀,W₀,hW₀,hw₀⟩ := eventually_prod_iff.1 hnear
  have hvT := (hv.continuousOn x hx.1).preimage_mem_nhdsWithin (hTo.mem_nhds hxT)
  rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hV.mem_nhds hx.1.2))] at hvT
  obtain ⟨R,hR,hR₀⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (inter_mem hW₀ hvT) (nhdsWithin_le_nhds (hV.mem_nhds hx.1.2)))
  let O := ball x R
  have hO : IsOpen O := isOpen_ball
  have hSOV : S ∩ O ⊆ S ∩ V := fun z hz ↦ ⟨hz.1,(hR₀ ⟨hz.2,hz.1⟩).2⟩
  have hSvT (z : ℂ) (hz : z ∈ S ∩ O) : v z ∈ T := (hR₀ ⟨hz.2,hz.1⟩).1.2
  have hSuT : ∀ᶠ n in atTop, MapsTo (u n) (S ∩ O) T :=
    hP₀.mono fun _ hn z hz ↦ hw₀ hn ((hR₀ ⟨hz.2,hz.1⟩).1.1)
  have hcomp (m : M) (hm : m ∈ T) : G (χ m) = τ (P m) := by
    change τ (P (χ.symm (χ m))) = _
    rw [χ.left_inv hm.1]
  have hχU (z : ℂ) (hz : z ∈ S ∩ O) : χ (v z) ∈ U := by
    have hm := hSvT z hz
    refine ⟨χ.map_source hm.1, ?_⟩
    change P (χ.symm (χ (v z))) ∈ τ.source
    simpa only [χ.left_inv hm.1, Set.mem_preimage] using hm.2
  have hfvalue (z : ℂ) (hz : z ∈ S ∩ O) :
      Tendsto (fun r : ℕ × ℂ ↦ (χ ∘ u r.1) r.2) (atTop ×ˢ 𝓝[S] z) (𝓝 ((χ ∘ v) z)) :=
    ((continuousAt_extChartAt' (hSvT z hz).1).tendsto).comp (hjoint z (hSOV hz))
  have hsm (z : ℂ) (hz : z ∈ S ∩ O) : ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (χ ∘ u n) (S ∩ ball z r) := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz.2
    exact ⟨r,hr,hSuT.mono fun n hn ↦ contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_extChartAt (I := I) (x := q)).comp
        ((hu n).mono (fun y hy ↦ hSOV ⟨hy.1,hball hy.2⟩))
        (fun y hy ↦ by simpa only [χ, extChartAt_source, Set.mem_preimage] using
          (hn ⟨hy.1,hball hy.2⟩).1))⟩
  have hbd (z : ℂ) (hz : z ∈ S ∩ O) : ∃ r > 0, ∀ j : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ y ∈ S ∩ closedBall z r, ‖iteratedFDerivWithin ℝ j (χ ∘ u n) S y‖ ≤ B := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz.2
    have hsub : S ∩ ball z r ⊆ S ∩ O := inter_subset_inter_right _ hball
    exact chart_jet_bounds_of_convergence_window isClosed_complexStrip
      Extraction.uniqueDiffOn_complexStrip hz.1 hr (hv.mono (hsub.trans hSOV)) (hSvT z hz).1
      (fun j ↦ (hj q j).mono (fun y hy ↦ ⟨hSOV (hsub hy),(hSvT y (hsub hy)).1⟩))
  have hconv := tendstoLocallyUniformlyOn_within_jets_comp_target isClosed_complexStrip
    EquationPassage.convex_complexStrip' Extraction.uniqueDiffOn_complexStrip
    EquationPassage.complexStrip_subset_closure_interior hO hU hg hχU hfvalue hsm hbd
  have hconv' := tendstoLocallyUniformlyOn_within_jets_congr_local
    (S := S) (T := S ∩ O) inter_subset_left (g := fun n ↦ τ ∘ P ∘ u n) (by
      intro z hz
      obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hO z hz.2
      exact ⟨r,hr,hSuT.mono fun n hn y hy ↦ hcomp (u n y) (hn ⟨hy.1,hball hy.2⟩)⟩)
    hconv
  have hlimit : EqOn (iteratedFDerivWithin ℝ k (G ∘ χ ∘ v) S)
      (iteratedFDerivWithin ℝ k (τ ∘ P ∘ v) S) (S ∩ O) := by
    intro z hz
    have he : G ∘ χ ∘ v =ᶠ[𝓝[S] z] τ ∘ P ∘ v := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hz.2)] with y hy hyO
      exact hcomp (v y) (hSvT y ⟨hy,hyO⟩)
    exact (he.iteratedFDerivWithin ℝ k).eq_of_nhdsWithin hz.1
  let Q := S ∩ closedBall x (R / 2)
  have hc : IsCompact Q := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_complexStrip.inter isClosed_closedBall) inter_subset_right
  have hQO : Q ⊆ S ∩ O := inter_subset_inter_right _ (closedBall_subset_ball (half_lt_self hR))
  refine ⟨Q, ?_, ?_⟩
  · exact inter_mem (mem_of_superset self_mem_nhdsWithin (fun _ hz ↦ hz.1.1))
      (nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hR)))
  · exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).1
      (((hconv' k).congr_right hlimit).mono hQO)

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.closed_graph_jets_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.closed_graph_jets_readback
