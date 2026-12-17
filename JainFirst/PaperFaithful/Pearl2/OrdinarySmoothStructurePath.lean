module

public import JainFirst.Floer.DiscAnalysis
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
import all JainFirst.HigherJetCoordinateTransport
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-! Jointly smooth target structures give the compact-uniform
spatial coefficient limits required by ordinary disc compactness. -/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {A E H M V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (F : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, A) A ⊤)

omit [I.Boundaryless] in
private theorem inChart_frozen_path (x : M) (t : A) :
    (fun y ↦ F.inChart (0, x) (t, y)) = (F.freezeSmooth t).inChart x := by
  funext y
  rw [ContMDiffAlmostComplexStructureFamily.inChart_mk]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  rw [← SmoothAlmostComplexStructure.toContMDiff_inChart (n := ⊤)]
  congr 2
  ext p v
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]

omit [I.Boundaryless] in
private theorem contDiffOn_inChart_frozen_path (x : M) :
    ContDiffOn ℝ ∞ (fun p : A × E ↦ (F.freezeSmooth p.1).inChart x p.2)
      (univ ×ˢ (extChartAt I x).target) := by
  have h := F.contDiffOn_inChart ((0 : A), x)
  have he : F.inChart (0, x) = (fun p : A × E ↦ (F.freezeSmooth p.1).inChart x p.2) :=
    funext fun p ↦ congrFun (inChart_frozen_path F x p.1) p.2
  rw [← he]
  simpa only [extChartAt_prod_target, extChartAt_model_space_eq_id, PartialEquiv.refl_target] using h

/-- The actual compact-uniform spatial jets along a jointly smooth path
converge to those of its frozen structure at the limiting parameter. -/
theorem structuresConverge_of_smooth_frozen_path {t : ℕ → A} {t₀ : A}
    (ht : Tendsto t atTop (𝓝 t₀)) :
    StructuresConverge (F.freezeSmooth ∘ t) (F.freezeSmooth t₀) := by
  intro x K hK hKT k
  let S := (extChartAt I x).target
  let J (p : A × E) := iteratedFDerivWithin ℝ k ((F.freezeSmooth p.1).inChart x) S p.2
  have hS : IsOpen S := isOpen_extChartAt_target x
  have hC : ContinuousOn J (univ ×ˢ S) :=
    (contDiffOn_inChart_frozen_path F x).continuousOn_iteratedFDerivWithin_prod_right
      (isOpen_univ.prod hS).uniqueDiffOn k (by simp)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hzS : z ∈ S := hKT hz
  have h₁ : Tendsto (fun q : ℕ × E ↦ (t q.1, q.2))
      (atTop ×ˢ 𝓝[K] z) (𝓝[univ ×ˢ S] (t₀, z)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(ht.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds),
        (tendsto_snd.eventually self_mem_nhdsWithin).mono fun _ h ↦ ⟨mem_univ _, hKT h⟩⟩
  have h₂ : Tendsto (fun q : ℕ × E ↦ (t₀, q.2))
      (atTop ×ˢ 𝓝[K] z) (𝓝[univ ×ˢ S] (t₀, z)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds),
        (tendsto_snd.eventually self_mem_nhdsWithin).mono fun _ h ↦ ⟨mem_univ _, hKT h⟩⟩
  have hA := (hC (t₀, z) ⟨mem_univ _, hzS⟩).tendsto
  exact ((hA.comp h₂).prodMk_nhds (hA.comp h₁)).mono_right (nhds_le_uniformity _)

open JainFirst.HigherConvergence in
/-- Freezing a jointly smooth path and reading its actual structures
in a fixed smooth target chart keeps joint parameter and target smoothness. -/
theorem contDiffOn_chartPushforward_frozen_path
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    ContDiffOn ℝ ∞ (fun q : A × V ↦ (F.freezeSmooth q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2)
      (univ ×ˢ ψ.target) := by
  intro q hq
  let p := ψ.symm q.2
  let a := smoothChartTransition p ψ
  have hqa : q.2 ∈ a.source := by
    change q.2 ∈ (ψ.symm.trans (extChartPartialDiffeomorph I ∞ p)).source
    rw [PartialDiffeomorph.trans_source, extended_source]
    exact ⟨hq.2, mem_extChartAt_source p⟩
  have ha := contDiffAt_transition a hqa
  have hb := contDiffAt_transition a.symm (a.map_source hqa)
  have hc : ContDiffAt ℝ ∞ (fun q : A × V ↦ (q.1, a q.2)) q :=
    contDiffAt_fst.prodMk (ha.comp q contDiffAt_snd)
  have hIn := (contDiffOn_inChart_frozen_path F p).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds
      (show (q.1, a q.2) ∈ univ ×ˢ (extChartAt I p).target from
        ⟨mem_univ _, mem_extChart_target_of_mem_transition p ψ hqa⟩))
  have hd := ((hb.fderiv_right (m := ∞) (by simp)).comp q
    (ha.comp q contDiffAt_snd)).clm_comp
      ((hIn.comp q hc).clm_comp ((ha.fderiv_right (m := ∞) (by simp)).comp q contDiffAt_snd))
  apply hd.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hq
  filter_upwards [nhdsWithin_le_nhds (((a.open_source).preimage continuous_snd).mem_nhds hqa)]
    with z hz
  exact pushedForward_eq p ψ (F.freezeSmooth z.1) hz

end JainFirst.Floer
