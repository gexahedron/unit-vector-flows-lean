module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseNeck
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Small

/-!
# Vanishing first jets on the literal empty-stage neck window

The original trine tail estimates retain their exponential decay under
the literal vertex assembly. A fixed inverse-chart derivative bound then
gives a vanishing derivative bound for the full original-dart map. The
estimate is for every original construction, and for every auxiliary axes
with the original base Hamiltonian. It therefore applies to the actual
retained restored family without changing frames or choosing a new preglue.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue TrineReindex JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.StageGluing.Frames.BaseNeck
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes₀ F aL)
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)

/-- In the actual retained vertex chart, both the local coordinate and its
ordinary derivative become arbitrarily small throughout the neck window. -/
theorem eventually_baseLocal_neck_C1_small (j : V) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ chordPreglueWindow,
      ‖chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R z‖ +
      ‖fderiv ℝ (chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R) z‖ ≤ η := by
  obtain ⟨κ, hκ, hTails⟩ :=
    TrineAmbient.exists_trineHeight_uniform_gluingTailC1 ε P.local_pos P.local_lt_pi
  let i' := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j input)
  let c' := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j middle)
  let o' := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j output)
  let U := (TrineAmbient.nativeLabelStripHomeomorph (x := c') (y := o')).symm
    (baseStrip G φ P j u)
  let W := (TrineAmbient.nativeLabelStripHomeomorph (x := i') (y := c')).symm
    (baseStrip G φ P j v)
  obtain ⟨K, hK, hU, hV⟩ := hTails (F.data aL) (F.height aL) (F.roundEnds aL) i' c' o' U W
    (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
    (baseChart G φ P middle j).center_zero
  obtain ⟨C, -, hSize⟩ := eventually_chordFlowPreglue_coordinate_neck_C1_le_exp
    (I := ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (F.data aL) isSymplectic_trineProductForm U W (baseChart G φ P middle j).chart hκ hK hU hV
  have hDecay : Tendsto (fun R : ℝ ↦ C * Real.exp (-(κ * R))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hκ tendsto_id))
    simpa [Function.comp_def] using h.const_mul C
  filter_upwards [hSize, hDecay.eventually (gt_mem_nhds hη)] with R hR hRη z hz
  exact (hR z hz).trans hRη.le

/-- The derivative within the full closed strip of the actual straightened
base preglue tends uniformly to zero on the fixed closed neck window. The
threshold works for every original packet and every original dart. -/
theorem eventually_baseNeck_fderivWithin_small
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P ∅ input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
          ‖fderivWithin ℝ (rawCore h a) Floer.closedStrip z‖ ≤ η := by
  classical
  have h0 (j : V) : (0 : TrineAmbient.TrineArcFibre) ∈ (baseChart G φ P middle j).chart.target :=
    (baseChart G φ P middle j).center_zero ▸
      (baseChart G φ P middle j).chart.map_source (baseChart G φ P middle j).center_mem
  choose r hr hBall N hN0 hN using fun j : V ↦
    exists_chartReadout_bound (baseChart G φ P middle j).chart (h0 j)
  have hLoc (j : V) := eventually_baseLocal_neck_C1_small G φ P input middle output u v j
    (show 0 < η / (N j + 1) from div_pos hη (by linarith [hN0 j]))
  have hBuf (j : V) := eventually_chordFlowPreglue_coordinate_buffer (F.data aL)
    isSymplectic_trineProductForm (baseStrip G φ P j u) (baseStrip G φ P j v)
    (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
    (baseChart G φ P middle j).center_zero (hr j)
  filter_upwards [eventually_all.2 hLoc, eventually_all.2 hBuf] with R hCR hBR
  intro m h z hz hz1
  obtain ⟨B, hB⟩ := exists_basePacket_of_construction G φ P h
  have hf : ContDiffOn ℝ 1 (rawCore h a) Floer.closedStrip := by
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
  change ‖fderiv ℝ (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
    (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) w d : Vec3)) w‖ ≤ η
  rw [fderiv_pi hdiff]
  refine ContinuousLinearMap.norm_pi_le_of_le (fun d ↦ ?_) hη.le
  obtain ⟨⟨j, k⟩, rfl⟩ := (JainFirst.Unconditional.PSS.vertexDartEquiv G φ).surjective d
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
        (JainFirst.Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩) : Vec3)) =ᶠ[𝓝 w] Φ ∘ ξ := by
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
  have hD : ‖fderiv ℝ ξ w‖ ≤ η / (N j + 1) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hCR j w hw)
  refine (norm_fderiv_comp_le hΦd hξd (hN j k _ hξin) hD).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by linarith [hN0 j])]
  nlinarith [hN0 j]

/-- The full raw value and first derivative vanish on the original closed
base neck, with one eventual threshold before every original construction. -/
theorem eventually_baseNeck_C1_small
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P ∅ input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
          ‖rawCore h a z - rawPoint (middle.val chordStart)‖ ≤ η ∧
          ‖fderivWithin ℝ (rawCore h a) Floer.closedStrip z‖ ≤ η := by
  have hValue := (neckControl_of_base G φ P input middle output u v a hH).2 η hη
  filter_upwards [hValue,
    eventually_baseNeck_fderivWithin_small G φ P input middle output u v a hH hη]
    with R hRV hRD m h z hz hz1
  exact ⟨(norm_rawPoint_sub_le _ _).trans (hRV m h z hz hz1), hRD m h z hz hz1⟩

end JainFirst.Pairwise.NativeBaseStageRetained
