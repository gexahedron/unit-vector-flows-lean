module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseAnalysis
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseChart
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseLocal

/-!
# N0a at the base stage: neck control of the literal vertex-product preglue

Package N0a of `strip-gluing--stage-uniform-frames`, neck part, at the protected base stage
`s = ∅`, for every chord triple, every matching pair `(u, v)` and all axes `a` with the base
Hamiltonian.

Every certificate of the original construction at `∅` is a vertex packet
(`exists_basePacket_of_construction`). On the buffer `|s| ≤ 2`, for all large necks, the
straightened literal preglue at the dart `e⟨j, k⟩` is `toPi (ψ_j.symm (ξ_j R z)) k`
(`straightened_eq_chart`), with the vertex charts `ψ_j` fixed by the middle chord before the
strips and the neck.

* **First derivative.** On the open window the derivative of each dart is the derivative of the
  fixed smooth readout `ofLp ∘ toPi ∘ ψ_j.symm` (bounded on a closed ball inside the target, which
  contains `ξ_j R` for large `R`: `eventually_chordFlowPreglue_coordinate_buffer`) composed with
  `ξ_j R` (derivative bounded uniformly: `exists_baseLocal_neck_fderiv_le`). The bound passes from
  the open window to the derivative within the closed strip on the closed window by continuity
  (`norm_fderivWithin_le_of_window`).
* **Convergence.** `ξ_j R → 0` uniformly on the buffer, `ψ_j.symm` is continuous at `0`, and
  `ψ_j.symm 0` reads the middle chord (`toPi_baseChart_symm_zero`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StageGluing.Frames.BaseNeck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue JainFirst.Pairwise.TrineReindex
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N0a, neck control, base stage (per pair).** -/
theorem neckControl_of_base {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (a : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    PreglueNeckControl G φ P ∅ input middle output u v a := by
  classical
  have h0 (j : V) : (0 : TrineAmbient.TrineArcFibre) ∈ (baseChart G φ P middle j).chart.target :=
    (baseChart G φ P middle j).center_zero ▸
      (baseChart G φ P middle j).chart.map_source (baseChart G φ P middle j).center_mem
  refine ⟨?_, ?_⟩
  · have hRead (j : V) := exists_chartReadout_bound (baseChart G φ P middle j).chart (h0 j)
    choose r hr hBall N hN0 hN using hRead
    have hLoc (j : V) := exists_baseLocal_neck_fderiv_le G φ P input middle output u v j
    choose C hC0 hC using hLoc
    have hBuf (j : V) := eventually_chordFlowPreglue_coordinate_buffer (F.data aL)
      isSymplectic_trineProductForm (baseStrip G φ P j u) (baseStrip G φ P j v)
      (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
      (baseChart G φ P middle j).center_zero (hr j)
    refine ⟨∑ j : V, N j * C j, ?_⟩
    filter_upwards [eventually_all.2 hC, eventually_all.2 hBuf] with R hCR hBR
    intro m h z hz hz1
    obtain ⟨B, hB⟩ := exists_basePacket_of_construction G φ P h
    have hf : ContDiffOn ℝ 1 (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
        (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) w d : Vec3))
        Floer.closedStrip := by
      refine ContDiffOn.of_le (n := ∞) ?_ (by simp)
      apply contDiffOn_pi.2
      intro d
      exact ((contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))).comp_contMDiffOn
        ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened_smooth a)).contDiffOn
    refine norm_fderivWithin_le_of_window hf ?_ hz hz1
    intro w hw1 hw2
    have hdiff : ∀ d : Dart E, DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ WithLp.ofLp
        (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) w d : Vec3)) w :=
      fun d ↦ ((contDiffOn_pi.1 hf d).contDiffAt (closedStrip_mem_nhds hw2)).differentiableAt
        (by simp)
    rw [fderiv_pi hdiff]
    refine ContinuousLinearMap.norm_pi_le_of_le (fun d ↦ ?_)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN0 j) (hC0 j))
    obtain ⟨⟨j, k⟩, rfl⟩ := (Unconditional.PSS.vertexDartEquiv G φ).surjective d
    dsimp only
    have hw : w ∈ chordPreglueWindow := ⟨abs_le.mp hw1, hw2⟩
    have hwB : w ∈ chordPreglueBuffer :=
      ⟨⟨by linarith [(abs_le.mp hw1).1], by linarith [(abs_le.mp hw1).2]⟩,
        Ioo_subset_Icc_self hw2⟩
    have hNbhd : Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 w :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith [(abs_le.mp hw1).1])
        (by linarith [(abs_le.mp hw1).2])) (Ioo_mem_nhds hw2.1 hw2.2)
    have hNB : Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 ⊆ chordPreglueBuffer :=
      fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
    let ξ := chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
      (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R
    let Φ := fun y : TrineAmbient.TrineArcFibre ↦
      WithLp.ofLp (toPi ((baseChart G φ P middle j).chart.symm y) k : Vec3)
    have hEq : (fun w : ℝ × ℝ ↦ WithLp.ofLp
        (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) w
          (Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩) : Vec3)) =ᶠ[𝓝 w] Φ ∘ ξ := by
      filter_upwards [hNbhd] with y hy
      have hyB : y ∈ chordPreglueBuffer := hNB hy
      have hid := straightened_eq_chart G φ P (h.physical G φ P) B hB a hH j k
        (Ioo_subset_Icc_self hy.2) (hBR j y hyB).1 (hBR j y hyB).2.1
      exact congrArg (fun p : UnitSphere ↦ WithLp.ofLp (p : Vec3)) hid
    rw [hEq.fderiv_eq]
    have hξin : ξ w ∈ closedBall (0 : TrineAmbient.TrineArcFibre) (r j) :=
      ball_subset_closedBall (hBR j w hwB).2.2
    have hΦd : DifferentiableAt ℝ Φ (ξ w) :=
      ((contDiffOn_chartReadout (baseChart G φ P middle j).chart k).contDiffAt
        ((baseChart G φ P middle j).chart.open_target.mem_nhds (hBall j hξin))).differentiableAt
        (by simp)
    have hξd : DifferentiableAt ℝ ξ w :=
      ((chordFlowPreglue_coordinate_smoothOn_buffer (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R
        (fun y hy ↦ ⟨(hBR j y hy).1, (hBR j y hy).2.1⟩)).contDiffAt
          (mem_of_superset hNbhd hNB)).differentiableAt (by simp)
    refine (norm_fderiv_comp_le hΦd hξd (hN j k _ hξin) (hCR j w hw)).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ N j * C j)
      (fun j _ ↦ mul_nonneg (hN0 j) (hC0 j)) (Finset.mem_univ j)
  · intro η hη
    have hCont (j : V) : ∃ ρ > (0 : ℝ), ∀ {y : TrineAmbient.TrineArcFibre}, dist y 0 < ρ →
        dist ((baseChart G φ P middle j).chart.symm y)
          ((baseChart G φ P middle j).chart.symm 0) < η :=
      Metric.continuousAt_iff.mp
        (((baseChart G φ P middle j).chart.symm.contMDiffOn.continuousOn).continuousAt
          ((baseChart G φ P middle j).chart.open_target.mem_nhds (h0 j))) η hη
    choose ρ hρ hρη using hCont
    have hBuf (j : V) := eventually_chordFlowPreglue_coordinate_buffer (F.data aL)
      isSymplectic_trineProductForm (baseStrip G φ P j u) (baseStrip G φ P j v)
      (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
      (baseChart G φ P middle j).center_zero (hρ j)
    filter_upwards [eventually_all.2 hBuf] with R hBR
    intro m h z hz hz1
    obtain ⟨B, hB⟩ := exists_basePacket_of_construction G φ P h
    have hzB : z ∈ chordPreglueBuffer :=
      ⟨⟨by linarith [(abs_le.mp hz1).1], by linarith [(abs_le.mp hz1).2]⟩, hz⟩
    refine (dist_pi_le_iff hη.le).2 fun d ↦ ?_
    obtain ⟨⟨j, k⟩, rfl⟩ := (Unconditional.PSS.vertexDartEquiv G φ).surjective d
    rw [straightened_eq_chart G φ P (h.physical G φ P) B hB a hH j k hz (hBR j z hzB).1
      (hBR j z hzB).2.1, ← toPi_baseChart_symm_zero G φ P middle j k]
    exact (dist_toPi_le _ _ k).trans (hρη j (mem_ball.mp (hBR j z hzB).2.2)).le

end JainFirst.Unconditional.StageGluing.Frames.BaseNeck
