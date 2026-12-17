module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglueResidual
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Native.BlockF2TraceBound

/-!
# N0a at height stages: neck control of the literal preglue

Package N0a of `strip-gluing--stage-uniform-frames`, neck part, at a height stage `s ≠ ∅`.

At a height stage the original construction is the chart preglue in the chart
`ψ = (selectedChart G φ P hs middle).chart` chosen from the middle chord
(`physicalPreglue_of_originalConstruction`). On the buffer `|z.1| ≤ 2` of the closed strip the
literal preglue is the stationary tube over the interpolated chart coordinate `ξ_R`
(`chordFlowPreglue_eq_tube_of_buffer`), so its straightening by axes with the stage Hamiltonian is
`ψ.symm ∘ ξ_R` there (`straightened_eq_chart_symm_of_tube`). Hence

* the first derivative within the closed strip of the raw straightened preglue on the window
  `|z.1| ≤ 1` is bounded by `sup_{closedBall 0 r} ‖D(raw ∘ ψ.symm)‖ · sup_window ‖Dξ_R‖`; the second
  factor is `≤ C e^{-κR} ≤ C` on the open window (`exists_weightedPhysicalPreglue`) and the bound is
  carried to the side traces `t ∈ {0, 1}` by continuity of the derivative within the closed strip
  (`straightened_fderivWithin_le_of_tube`);
* `ξ_R → 0` uniformly on the buffer (`eventually_chordFlowPreglue_coordinate_buffer`, any radius) and
  `ψ.symm 0 = middle.val chordStart`, so the straightened preglue converges uniformly to the middle
  chord point on the window.

The preglue map is unique on the closed strip (`PhysicalPreglue` fixes it), so the bounds hold for
every map and certificate of the pair at the neck length.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## The certificate at a height stage is the chart preglue -/

/-- At a nonempty stage the original construction is the chart preglue in the chart selected from
the middle chord. -/
theorem physicalPreglue_of_originalConstruction {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    (hs : s ≠ ∅) {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : OriginalConstruction G φ P s input middle output u v R m) :
    PhysicalPreglue G φ P (selectedChart G φ P hs middle) u v R m := by
  cases h with
  | base B => exact absurd rfl hs
  | height hs' hm => exact hm

/-! ## The straightened preglue on the buffer -/

/-- Raw coordinates of the inverse of a product chart. -/
def chartSymmRaw {E : Type} [Fintype E]
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (y : Dart E → EuclideanSpace ℝ (Fin 2)) : Dart E → Fin 3 → ℝ :=
  fun d ↦ WithLp.ofLp ((ψ.symm y) d : Vec3)

theorem chartSymmRaw_contDiffOn {E : Type} [Fintype E]
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) :
    ContDiffOn ℝ ∞ (chartSymmRaw ψ) ψ.target := by
  apply contDiffOn_pi.2
  intro d
  exact ((contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))).comp_contMDiffOn
    ψ.symm.contMDiffOn).contDiffOn

/-- The derivative of the raw inverse chart is bounded on a closed ball inside the target. -/
theorem exists_chartSymmRaw_fderiv_bound {E : Type} [Fintype E]
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {r : ℝ}
    (hBall : closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r ⊆ ψ.target) :
    ∃ N : ℝ, ∀ x ∈ closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
      ‖fderiv ℝ (chartSymmRaw ψ) x‖ ≤ N :=
  (isCompact_closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r).exists_bound_of_continuousOn
    (((chartSymmRaw_contDiffOn ψ).continuousOn_fderiv_of_isOpen ψ.open_target
      (by simp)).mono hBall)

/-- Where the literal preglue is the stationary tube over a chart point `x`, its straightening by
axes with the same Hamiltonian is the chart inverse of `x`. -/
theorem straightened_eq_chart_symm_of_tube {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (a : Dart E → Vec3) (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (hp : FullPhysicalPreglue G u v R m)
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) {x : Dart E → EuclideanSpace ℝ (Fin 2)}
    (hx : stripMap m z = chordFlowChartTube A ψ (z.2, x)) :
    stripMap ((FullPhysicalPreglue.core G hp).straightened a) z = ψ.symm x := by
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hflow := mixedStageCompatibleCore_chordFlow_eq a hH
  change chordFlow (mixedStageRoundData a) ((chordParameter z.2 : ChordInterval) : ℝ) 0
    (stripMap m z) = ψ.symm x
  rw [ht, hx, ← hflow]
  change chordFlow A z.2 0 (chordFlow A 0 z.2 (ψ.symm x)) = ψ.symm x
  rw [chordFlow_trans A
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))),
    chordFlow_self]

/-- **The derivative bound on the closed window.** If on the buffer the literal preglue is the tube
over a smooth chart coordinate `η` with values in a ball whose closure lies in the target, and
`‖Dη‖ ≤ K` on the open window, then the derivative within the closed strip of the raw straightened
preglue is bounded on the closed window `|z.1| ≤ 1` (side traces included) by `max N 0 * max K 0`,
`N` a bound of the derivative of the raw inverse chart on the closed ball. -/
theorem straightened_fderivWithin_le_of_tube {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (a : Dart E → Vec3) (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (hp : FullPhysicalPreglue G u v R m)
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (η : ℝ × ℝ → (Dart E → EuclideanSpace ℝ (Fin 2))) {r N K : ℝ}
    (hBall : closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r ⊆ ψ.target)
    (hN : ∀ x ∈ closedBall (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
      ‖fderiv ℝ (chartSymmRaw ψ) x‖ ≤ N)
    (hEta : ContDiffOn ℝ ∞ η chordPreglueBuffer)
    (hMaps : MapsTo η chordPreglueBuffer (ball 0 r))
    (hTube : ∀ z ∈ chordPreglueBuffer, stripMap m z = chordFlowChartTube A ψ (z.2, η z))
    (hWin : ∀ z ∈ chordPreglueWindow, ‖fderiv ℝ η z‖ ≤ K) :
    ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
      ‖fderivWithin ℝ (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
          (stripMap ((FullPhysicalPreglue.core G hp).straightened a) w d : Vec3))
        Floer.closedStrip z‖ ≤ max N 0 * max K 0 := by
  intro z hz hz1
  have hf : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
      (stripMap ((FullPhysicalPreglue.core G hp).straightened a) w d : Vec3)) Floer.closedStrip := by
    apply contDiffOn_pi.2
    intro d
    exact ((contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))).comp_contMDiffOn
      ((FullPhysicalPreglue.core G hp).straightened_smooth a)).contDiffOn
  have hInt : ∀ w ∈ chordPreglueWindow,
      ‖fderivWithin ℝ (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
          (stripMap ((FullPhysicalPreglue.core G hp).straightened a) w d : Vec3))
        Floer.closedStrip w‖ ≤ max N 0 * max K 0 := by
    intro w hw
    let U : Set (ℝ × ℝ) := Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1
    have hU : U ∈ 𝓝 w := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
    have hUB : U ⊆ chordPreglueBuffer :=
      fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
    have hwB : w ∈ chordPreglueBuffer := hUB (mem_of_mem_nhds hU)
    have hS : Floer.closedStrip ∈ 𝓝 w :=
      mem_of_superset hU (fun y hy ↦ show y ∈ Floer.closedStrip from (hUB hy).2)
    have hT : η w ∈ ψ.target := hBall (ball_subset_closedBall (hMaps hwB))
    have hgd : DifferentiableAt ℝ (chartSymmRaw ψ) (η w) :=
      ((chartSymmRaw_contDiffOn ψ).contDiffAt (ψ.open_target.mem_nhds hT)).differentiableAt
        (by simp)
    have hηd : DifferentiableAt ℝ η w :=
      (hEta.contDiffAt (mem_of_superset hU hUB)).differentiableAt (by simp)
    have hEq : (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
        (stripMap ((FullPhysicalPreglue.core G hp).straightened a) w d : Vec3)) =ᶠ[𝓝 w]
          chartSymmRaw ψ ∘ η := by
      filter_upwards [hU] with y hy
      have hyB := hUB hy
      rw [Function.comp_apply, straightened_eq_chart_symm_of_tube G a hH hp ψ
        (show y ∈ Floer.closedStrip from hyB.2) (hTube y hyB)]
      rfl
    rw [fderivWithin_of_mem_nhds hS, hEq.fderiv_eq, fderiv_comp w hgd hηd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hN _ (ball_subset_closedBall (hMaps hwB))).trans (le_max_left _ _))
      ((hWin w hw).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hcl : z ∈ closure chordPreglueWindow := by
    change z ∈ closure (Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    rw [closure_prod_eq, closure_Icc, closure_Ioo zero_ne_one]
    exact ⟨abs_le.mp hz1, hz⟩
  have hsub : chordPreglueWindow ⊆ Floer.closedStrip :=
    fun y hy ↦ show y ∈ Floer.closedStrip from Ioo_subset_Icc_self hy.2
  have hF := hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  exact ContinuousWithinAt.closure_le hcl ((hF z hz).norm.mono hsub) continuousWithinAt_const hInt

/-! ## Neck control of one pair at a height stage -/

/-- **N0a, neck, first clause, height stage.** Uniform bound of the first derivative of the raw
straightened literal preglue on the closed window. -/
theorem preglueNeck_C1_of_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ Λ₁ : ℝ, ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
          ‖fderivWithin ℝ (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
              (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) w d : Vec3))
            Floer.closedStrip z‖ ≤ Λ₁ := by
  have hsH := heightStage_of_chord G φ P hs middle
  obtain ⟨κ, hκ, -, r, -, hBall, hAll⟩ :=
    exists_weightedPhysicalPreglue G φ P hw hsH input middle output (selectedChart G φ P hs middle)
  obtain ⟨C, hC, hEv⟩ := hAll u v
  obtain ⟨N, hN⟩ := exists_chartSymmRaw_fderiv_bound (selectedChart G φ P hs middle).chart hBall
  refine ⟨max N 0 * max C 0, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (0 : ℝ)] with R hR hR0
  intro m h z hz hz1
  obtain ⟨m₀, e, hm₀, hEta, hMaps, hPhys, hWin, -⟩ := hR
  have hm := physicalPreglue_of_originalConstruction G φ P hs h
  have hexp : Real.exp (-(κ * R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ.le hR0))
  refine straightened_fderivWithin_le_of_tube G a hH (h.physical G φ P) _ _ hBall hN hEta hMaps
    ?_ ?_ z hz hz1
  · intro w hw
    have hwS : w ∈ Floer.closedStrip := hw.2
    exact ((hm.1 hwS).trans (hm₀.1 hwS).symm).trans (hPhys w hw)
  · intro w hw
    exact ((le_add_of_nonneg_left (norm_nonneg _)).trans (hWin w hw)).trans
      (mul_le_of_le_one_right hC.le hexp)

/-- **N0a, neck, second clause, height stage.** Uniform convergence of the straightened literal
preglue to the middle chord point on the closed window. -/
theorem preglueNeck_dist_of_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∀ η > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
          dist (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) z)
            (middle.val chordStart) ≤ η := by
  intro η₀ hη₀
  have h0 : (0 : Dart E → EuclideanSpace ℝ (Fin 2)) ∈ (selectedChart G φ P hs middle).chart.target :=
    (selectedChart G φ P hs middle).center_zero ▸
      (selectedChart G φ P hs middle).chart.map_source (selectedChart G φ P hs middle).center_mem
  have hsymm0 : (selectedChart G φ P hs middle).chart.symm 0 = middle.val chordStart :=
    (selectedChart G φ P hs middle).center_zero ▸
      (selectedChart G φ P hs middle).chart.left_inv (selectedChart G φ P hs middle).center_mem
  have hcont : ContinuousAt (selectedChart G φ P hs middle).chart.symm 0 :=
    (selectedChart G φ P hs middle).chart.symm.contMDiffOn.continuousOn.continuousAt
      ((selectedChart G φ P hs middle).chart.open_target.mem_nhds h0)
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 hcont η₀ hη₀
  filter_upwards [eventually_chordFlowPreglue_coordinate_buffer (P.data s)
    (sphereProductForm_isSymplectic (Dart E)) u v (selectedChart G φ P hs middle).chart
    (selectedChart G φ P hs middle).center_mem (selectedChart G φ P hs middle).center_zero hr]
    with R hR
  intro m h z hz hz1
  have hm := physicalPreglue_of_originalConstruction G φ P hs h
  have hzB : z ∈ chordPreglueBuffer :=
    ⟨⟨by linarith [(abs_le.mp hz1).1], by linarith [(abs_le.mp hz1).2]⟩, hz⟩
  obtain ⟨hu, hv, hξ⟩ := hR z hzB
  have hx := (hm.1 hz).trans (chordFlowPreglue_eq_tube_of_buffer (P.data s)
    (sphereProductForm_isSymplectic (Dart E)) u v (selectedChart G φ P hs middle).chart R hu hv)
  rw [straightened_eq_chart_symm_of_tube G a hH (h.physical G φ P)
    (selectedChart G φ P hs middle).chart hz hx, ← hsymm0]
  exact (hr' (mem_ball.mp hξ)).le

/-- **N0a, neck control of one pair at a height stage.** -/
theorem preglueNeckControl_of_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    PreglueNeckControl G φ P s input middle output u v a :=
  ⟨preglueNeck_C1_of_height G φ P hw hs input middle output u v a hH,
    preglueNeck_dist_of_height G φ P hs input middle output u v a hH⟩

end JainFirst.Unconditional.StageGluing.Frames
