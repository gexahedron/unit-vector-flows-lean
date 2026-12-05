module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Interfaces
public import JainFirst.Pairwise.MixedStageCompatibleCoreFredholm
public import JainFirst.StripGluingChartBounds
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting

/-!
# Package XD, part 1: the retained axes and the end geometry of a strip

* `axes_eq_of_roundHamiltonian_eq` (D1): the round height Hamiltonian determines its axes:
  `∑_d ⟪b_d, x_d⟫ = ∑_d ⟪a_d, x_d⟫` for all `x ∈ (S²)^D` forces `b = a` (compare `x` with the
  point whose `d`-th entry is replaced by its antipode).
* `RetainedFrames.axes_eq`: at a stage `s ≠ ∅` the retained axes are the member's axes
  (`W.hamiltonian_eq` and `P.height`).
* `exists_stageEnd_geometry`: at every end of a strip of a height stage of a member with weight `δ`,
  the second clause of `HeightChordAdmissible` (normalized chart centred at the end chord, with
  transverse model and invertible constant model at every weight `|δ'| ≤ δ`) together with `C¹`
  decay at rate `δ` of the straightened strip **in that same chart**: the decay of the third
  clause (another chart, rate above `δ`) is moved to it by
  `StripGluing.exists_exp_end_bound_changeChart`, exactly as in `exists_matchingTailC1`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## D1: the round height Hamiltonian determines its axes -/

/-- **D1.** Two axes with the same round height Hamiltonian are equal. -/
theorem axes_eq_of_roundHamiltonian_eq {E : Type} [Fintype E] [DecidableEq E]
    {a b : Dart E → Vec3}
    (h : (mixedStageRoundData b).hamiltonian = (mixedStageRoundData a).hamiltonian) : b = a := by
  classical
  have hx : ∀ x : Dart E → UnitSphere, sphereProductHeight b x = sphereProductHeight a x := by
    intro x
    exact DFunLike.congr_fun h ((0 : ℝ), x)
  let c : Dart E → Vec3 := b - a
  have hc : ∀ x : Dart E → UnitSphere, ∑ j, inner ℝ (c j) (x j : Vec3) = 0 := by
    intro x
    have h₁ := hx x
    unfold sphereProductHeight sphereHeightComponent at h₁
    simp only [c, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, h₁, sub_self]
  let e : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p₀ : Dart E → UnitSphere := fun _ ↦ e
  have hdir : ∀ (d : Dart E) (w : UnitSphere), inner ℝ (c d) (w : Vec3) = 0 := by
    intro d w
    let w' : UnitSphere := ⟨-(w : Vec3), by simp⟩
    have hplus := hc (Function.update p₀ d w)
    have hminus := hc (Function.update p₀ d w')
    have hdiff : ∑ j, (inner ℝ (c j) ((Function.update p₀ d w j : UnitSphere) : Vec3) -
        inner ℝ (c j) ((Function.update p₀ d w' j : UnitSphere) : Vec3)) =
        inner ℝ (c d) (w : Vec3) - inner ℝ (c d) (w' : Vec3) := by
      rw [Finset.sum_eq_single d]
      · simp only [Function.update_self]
      · intro j _ hj
        simp only [Function.update_of_ne hj, sub_self]
      · intro hd
        exact absurd (Finset.mem_univ d) hd
    rw [Finset.sum_sub_distrib, hplus, hminus, sub_self] at hdiff
    have hw' : inner ℝ (c d) (w' : Vec3) = -inner ℝ (c d) (w : Vec3) := inner_neg_right _ _
    rw [hw'] at hdiff
    linarith
  funext d
  have hcd : c d = 0 := by
    by_contra hne
    have hn : ‖c d‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    let w : UnitSphere := ⟨‖c d‖⁻¹ • c d, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have h₀ := hdir d w
    change inner ℝ (c d) (‖c d‖⁻¹ • c d) = 0 at h₀
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at h₀
    have : ‖c d‖⁻¹ * ‖c d‖ ^ 2 = ‖c d‖ := by field_simp
    rw [this] at h₀
    exact hn h₀
  have := congrFun (show c = b - a from rfl) d
  rw [hcd, Pi.sub_apply] at this
  exact (sub_eq_zero.mp this.symm)

/-- At a stage `s ≠ ∅` the retained axes are the member's axes. -/
theorem retainedFrames_axes_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    (hs : s ≠ ∅) {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) : W.axes = a :=
  axes_eq_of_roundHamiltonian_eq
    (W.hamiltonian_eq.symm.trans (P.height s (heightStage_of_chord G φ P hs middle)))

/-! ## The end geometry of a strip of a height stage -/

/-- **End geometry.** At the end `positive` of a strip `u : Strip (P.data s) i o` of a height stage
(`true`: `s → +∞`, chord `i`; `false`: `s → -∞`, chord `o`), for any axes `b` with the stage
Hamiltonian: the straightened strip is constant equal to the end chord point on the end line, and
the normalized chart of the second clause of `HeightChordAdmissible` (transverse model `c`, both
brane images, principal part, invertible constant model at every `|δ'| ≤ δ`) carries `C¹` decay of
the straightened strip at the rate `δ`. -/
theorem exists_stageEnd_geometry {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o)
    (b : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (positive : Bool) :
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
        𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
        (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
      (c : StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2))),
      (∀ t, (MixedStageCompatibleCoreMap.ofStrip G u).straightened b
          (ite (positive = true) chordFinish chordStart, t) =
        (if positive then i else o).val chordStart) ∧
      (if positive then i else o).val chordStart ∈ ψ.source ∧
      ψ ((if positive then i else o).val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
      ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow (mixedStageRoundData b) 0 1 ⁻¹' edgeStage s) c.upperPlane ∧
      (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        c.principal 0 ∧
      (∀ δ' : ℝ, |δ'| ≤ δ →
        (stripConstantPrincipal (c.principal 0) δ' c.planes 4).IsInvertible) ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in ite (positive = true) (atTop : Filter ℝ) atBot, ∀ t ∈ Icc (0 : ℝ) 1,
        stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) (x, t) ∈ ψ.source ∧
        ‖ψ (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) (x, t))‖ +
          ‖fderivWithin ℝ (ψ ∘ stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b))
            Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-δ * |x|) := by
  have hω := SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
  have hσ := sphereProductForm_isSymplectic (Dart E)
  have hStraight : (MixedStageCompatibleCoreMap.ofStrip G u).straightened b =
      chordFlowStraightenedMap hω u :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq b hH u
  have hδ : 0 < δ := hw.1
  have hb : Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  have hEq : Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) = Floer.closedStrip :=
    le_antisymm hb (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  have hUS := ((chordFlowStraightenedMap_smooth hω u).of_le
    (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono hb
  obtain ⟨hi, ho⟩ := (hw.2.1 s hs i o).1
  cases positive
  · -- the negative end: chord `o`, tail `atBot`
    obtain ⟨ψ, hψ, c, h0, hl, hu, hc, hinv⟩ := ho.2.1
    obtain ⟨γ, hγ, hD⟩ := ho.2.2
    obtain ⟨χ, hχ, hχ0, hDec⟩ := hD true
    obtain ⟨C, hC, hev⟩ := hDec i u δ hδ hγ
    have hev' : ∀ᶠ x in (atBot : Filter ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖χ (stripMap (chordFlowStraightenedMap hω u) (x, t))‖ +
          ‖fderivWithin ℝ (χ ∘ stripMap (chordFlowStraightenedMap hω u))
            (Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)) (x, t)‖ ≤
            C * Real.exp ((fun y : ℝ ↦ -δ * |y|) x) :=
      hev.mono fun _ h t ht ↦ (h t ht).2
    have hlim := chordFlowStraightened_tendsto_end hσ u true
    obtain ⟨B, hB, hB'⟩ := StripGluing.exists_exp_end_bound_changeChart
      χ ψ hχ hψ hχ0 h0 hUS hlim hC (fun y ↦ -δ * |y|) hev'
    refine ⟨ψ, c, fun t ↦ ?_, hψ, h0, hl, ?_, hc, hinv, B, hB, ?_⟩
    · rw [hStraight]
      exact chordFlowStraightenedMap_atOutput hω u t
    · rwa [mixedStageCompatibleCore_chordFlow_eq b hH] at hu
    · filter_upwards [hB'] with x hx t ht
      rw [hStraight, ← hEq]
      exact hx t ht
  · -- the positive end: chord `i`, tail `atTop`
    obtain ⟨ψ, hψ, c, h0, hl, hu, hc, hinv⟩ := hi.2.1
    obtain ⟨γ, hγ, hD⟩ := hi.2.2
    obtain ⟨χ, hχ, hχ0, hDec⟩ := hD false
    obtain ⟨C, hC, hev⟩ := hDec o u δ hδ hγ
    have hev' : ∀ᶠ x in (atTop : Filter ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖χ (stripMap (chordFlowStraightenedMap hω u) (x, t))‖ +
          ‖fderivWithin ℝ (χ ∘ stripMap (chordFlowStraightenedMap hω u))
            (Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)) (x, t)‖ ≤
            C * Real.exp ((fun y : ℝ ↦ -δ * |y|) x) :=
      hev.mono fun _ h t ht ↦ (h t ht).2
    have hlim := chordFlowStraightened_tendsto_end hσ u false
    obtain ⟨B, hB, hB'⟩ := StripGluing.exists_exp_end_bound_changeChart
      χ ψ hχ hψ hχ0 h0 hUS hlim hC (fun y ↦ -δ * |y|) hev'
    refine ⟨ψ, c, fun t ↦ ?_, hψ, h0, hl, ?_, hc, hinv, B, hB, ?_⟩
    · rw [hStraight]
      exact chordFlowStraightenedMap_atInput hω u t
    · rwa [mixedStageCompatibleCore_chordFlow_eq b hH] at hu
    · filter_upwards [hB'] with x hx t ht
      rw [hStraight, ← hEq]
      exact hx t ht

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior
