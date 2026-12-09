module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeProjection
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Literal point recovery in the original fixed-boundary tube, before its
boundary-plane and weighted-state conditions are imposed. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type*}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]


variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "a" => cobordismFixedBoundaryFeature i center A

omit [FiniteDimensional ℝ W] in
/-- The tube's exact physical first jet supplies a genuine native frame:
no extra assumed tangent realization is needed for its ambient columns. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeCenterFrame
    [I.Boundaryless] [IsManifold I ∞ M]
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A) (q : Square) :
    ∃ e : E ≃L[ℝ] TangentSpace I (center q),
      A q = (mfderiv I 𝓘(ℝ, W) i (center q)).comp e.toContinuousLinearMap := by
  let f : E → M := fun v ↦ T.tube (q, v)
  have hf₀ : f 0 = center q := T.center_eq q
  have hn := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : E)) T.radius_pos)
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f 0 :=
    ((T.fiber_smooth q).contMDiffAt hn).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I 𝓘(ℝ, W) i (f 0) := i.contMDiff.mdifferentiableAt (by simp)
  have hD := Floer.V4.hasFDerivAt_fiberDerivative T.smoothReadout (p := (a q, 0))
    (T.readout_smooth.differentiable (by simp) _)
  rw [T.center_deriv q] at hD
  have hEq : (fun v ↦ T.smoothReadout (a q, v)) =ᶠ[𝓝 (0 : E)] i ∘ f := by
    filter_upwards [hn] with v hv
    exact (T.exact_readout q v hv).symm
  have hm : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (i ∘ f) 0 = A q := by
    rw [mfderiv_eq_fderiv]
    exact (hD.congr_of_eventuallyEq hEq.symm).fderiv
  rw [mfderiv_comp _ hi hf] at hm
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I f 0
  have hDinj : Injective D := by
    intro v w hvw
    apply T.readout_deriv_injective q 0 (mem_ball_self T.radius_pos)
    rw [T.center_deriv q, ← hm]
    exact congrArg (mfderiv I 𝓘(ℝ, W) i (f 0)) hvw
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hDinj, LinearMap.injective_iff_surjective.1 hDinj⟩).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  rw [← hf₀]
  exact hm.symm

/-- All sufficiently close genuine native points, uniformly over the closed
centre square, are recovered in the very same tube by a single smooth function
of the original features and ambient displacement. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeDisplacementRecovery
    [I.Boundaryless] [IsManifold I ∞ M]
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (U : Set Features) (Q : Features × W → E) (ρ : ℝ),
      IsOpen U ∧ range a ⊆ U ∧ 0 < ρ ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ q : Square, Q (a q, 0) = 0) ∧
      ∀ (q : Square) (y : M), i y - i (center q) ∈ ball (0 : W) ρ →
        let v := Q (a q, i y - i (center q))
        v ∈ ball (0 : E) (min T.radius r₀) ∧ T.tube (q, v) = y := by
  have hframe := T.exists_nativeCenterFrame
  let L : (E →L[ℝ] W) → W →L[ℝ] E := cobordismFixedBoundary_smoothLeftInverse
  have hAi (q : Square) : Injective (A q) := by
    obtain ⟨e, he⟩ := hframe q
    rw [he]
    exact (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _).comp e.injective
  let P : C(Square, W →L[ℝ] E) :=
    ⟨L ∘ A, contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp_continuous
      A.continuous hAi⟩
  have hP (q : Square) : Injective ((P q).comp (mfderiv I 𝓘(ℝ, W) i (center q))) := by
    obtain ⟨e, he⟩ := hframe q
    have hl := cobordismFixedBoundary_smoothLeftInverse_left (A q) (hAi q)
    intro x y heq
    have he' (v : E) : A q (e.symm v) = mfderiv I 𝓘(ℝ, W) i (center q) v := by
      rw [he]
      change mfderiv I 𝓘(ℝ, W) i (center q) (e (e.symm v)) =
        mfderiv I 𝓘(ℝ, W) i (center q) v
      rw [e.apply_symm_apply]
    have hxy : L (A q) (A q (e.symm x)) = L (A q) (A q (e.symm y)) := by
      rw [he', he']
      exact heq
    rw [hl, hl] at hxy
    exact e.symm.injective hxy
  obtain ⟨ε, hε, huniq⟩ := exists_cobordismFixedBoundary_uniformNativeProjection i center P hP
  obtain ⟨U, Q, σ, _, hU, hKU, hσ, _, _, hQ, hzero, _, hproj⟩ :=
    T.exists_displacementInverse
  let B : Set (Square × W) := univ ×ˢ ball (0 : W) σ
  have hB : IsOpen B := isOpen_univ.prod isOpen_ball
  let v (p : Square × W) : E := Q (a p.1, p.2)
  have hv : ContinuousOn v B := hQ.continuousOn.comp
    ((cobordismFixedBoundaryFeature i center A).continuous.comp continuous_fst |>.prodMk
      continuous_snd).continuousOn (fun p hp ↦ ⟨hKU (mem_range_self p.1), hp.2⟩)
  let d (p : Square × W) : W := T.smoothReadout (a p.1, v p) - i (center p.1)
  have ha : ContinuousOn (fun p : Square × W ↦ a p.1) B :=
    ((cobordismFixedBoundaryFeature i center A).continuous.comp continuous_fst).continuousOn
  have hd : ContinuousOn d B :=
    (T.readout_smooth.continuous.comp_continuousOn (ha.prodMk hv)).sub
      ((i.contMDiff.continuous.comp center.continuous).comp continuous_fst).continuousOn
  let N := B ∩ v ⁻¹' ball (0 : E) r₀ ∩ d ⁻¹' ball (0 : W) ε
  have hN : IsOpen N := (hd.mono inter_subset_left).isOpen_inter_preimage
    (hv.isOpen_inter_preimage hB isOpen_ball) isOpen_ball
  have hN₀ : (univ : Set Square) ×ˢ ({0} : Set W) ⊆ N := by
    rintro ⟨q, b⟩ ⟨_, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hqv : v (q, 0) = 0 := hzero q
    have hqd : d (q, 0) = 0 := by
      change T.smoothReadout (a q, v (q, 0)) - i (center q) = 0
      rw [hqv, ← T.exact_readout q 0 (mem_ball_self T.radius_pos), T.center_eq, sub_self]
    exact ⟨⟨⟨mem_univ _, mem_ball_self hσ⟩, hqv ▸ mem_ball_self hr₀⟩,
      show d (q, 0) ∈ ball (0 : W) ε by rw [hqd]; exact mem_ball_self hε⟩
  obtain ⟨X, Y, _, hY, hX, h0Y, hXY⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hN₀
  obtain ⟨η, hη, hηY⟩ := Metric.mem_nhds_iff.1 (hY.mem_nhds (h0Y rfl))
  let ρ := min η (min σ ε)
  have hρ : 0 < ρ := lt_min hη (lt_min hσ hε)
  have hρσ : ρ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U, Q, ρ, hU, hKU, hρ,
    hQ.mono (prod_mono Subset.rfl (ball_subset_ball hρσ)), hzero, ?_⟩
  intro q y hy
  let b := i y - i (center q)
  have hnb : (q, b) ∈ N := hXY
    ⟨hX (mem_univ _), hηY (ball_subset_ball (min_le_left _ _) hy)⟩
  obtain ⟨hvR, hp⟩ := hproj q b (ball_subset_ball hρσ hy)
  change Q (a q, b) ∈ ball (0 : E) (min T.radius r₀) ∧ T.tube (q, v (q, b)) = y
  refine ⟨mem_ball_zero_iff.2 (lt_min (mem_ball_zero_iff.1 hvR)
    (mem_ball_zero_iff.1 hnb.1.2)), ?_⟩
  have hd' : i (T.tube (q, v (q, b))) - i (center q) ∈ ball (0 : W) ε := by
    rw [T.exact_readout q _ hvR]
    exact hnb.2
  apply huniq q _ y hd' (ball_subset_ball hρε hy)
  change L (A q) (i (T.tube (q, v (q, b)))) = L (A q) (i y)
  dsimp only [b] at hp
  rw [map_sub, map_sub] at hp
  simpa only [sub_add_cancel] using congrArg (fun x : E ↦ x + cobordismFixedBoundary_smoothLeftInverse (A q) (i (center q))) hp

end JainFirst.Pairwise
