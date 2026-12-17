module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotent
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeCompression
public import JainFirst.Pairwise.CobordismFixedBoundaryTraceSliceInverse
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The converse to preservation of a fixed curved boundary: genuinely
nearby native side points have coordinates in the exact pulled-back
tangent plane of the original tube. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]


variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

variable {B H' N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ B H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

local notation "Features" => CobordismFixedBoundaryFeatures E W

/-- Uniform recovery along one whole compactified boundary component in
the actual pulled-back trace planes, using the given tube unchanged. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeTraceRecovery
    (F : CobordismFixedBoundaryAmbientFrame i center)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center F.matrix)
    (j : SmoothEmbedding J I ∞ N M) (t : ChordInterval)
    (hTrace : ∀ s, center (s,t) ∈ range j)
    (hForward : ∀ (s : ChordInterval) (x : N), j x = center (s,t) →
      ∀ v ∈ ball (0 : E) T.radius,
        F.frame (s,t) v ∈ (mfderiv J I j x).range → T.tube ((s,t),v) ∈ range j) :
    ∃ ε > (0 : ℝ), ∀ (s : ChordInterval) (x y : N), j x = center (s,t) →
      i (j y) - i (center (s,t)) ∈ ball (0 : W) ε →
      ∃ v ∈ ball (0 : E) T.radius,
        F.frame (s,t) v ∈ (mfderiv J I j x).range ∧ T.tube ((s,t),v) = j y := by
  let e := cobordismFixedBoundary_compAmbientEmbedding i j
  have he (y : N) : e y = i (j y) := by simp [e, cobordismFixedBoundary_compAmbientEmbedding]
  let a := cobordismFixedBoundaryFeature i center F.matrix
  let a₀ (s : ChordInterval) := a (s,t)
  let K := range a₀
  have ha₀ : Continuous a₀ := a.continuous.comp (continuous_id.prodMk continuous_const)
  have hK : IsCompact K := isCompact_range ha₀
  let x (s : ChordInterval) := (hTrace s).choose
  have hx (s : ChordInterval) : j (x s) = center (s,t) := (hTrace s).choose_spec
  have hxC : Continuous x := j.isSmoothEmbedding.isEmbedding.isInducing.continuous_iff.2 (by
    have hh : j ∘ x = fun s : ChordInterval ↦ center (s,t) := funext hx
    rw [hh]
    exact center.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ρ, hρ, hP⟩ :=
    exists_cobordismFixedBoundary_traceProjectionReadout i j center F t hTrace
  let U : Set Features := {z | Injective z.2.2}
  let π (z : Features) := cobordismFixedBoundary_traceProjectionReadout ρ z.2
  let L (z : Features) := cobordismFixedBoundary_smoothLeftInverse z.2.2
  have hU : IsOpen U := isOpen_cobordismFixedBoundary_injectiveOperator.preimage
    (continuous_snd.comp continuous_snd)
  have hA (s : ChordInterval) : Injective (F.matrix (s,t)) := by
    rw [← T.center_deriv (s,t)]
    exact T.readout_deriv_injective (s,t) 0 (mem_ball_self T.radius_pos)
  have hKU : K ⊆ U := by rintro _ ⟨s,rfl⟩; exact hA s
  have hπ : ContDiffOn ℝ ∞ π U :=
    (contDiffOn_cobordismFixedBoundary_traceProjectionReadout ρ hρ).comp
      contDiff_snd.contDiffOn (fun _ hz ↦ hz)
  have hL : ContDiffOn ℝ ∞ L U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      contDiff_snd.snd.contDiffOn (fun _ hz ↦ hz)
  have hππ : ∀ z ∈ K, ∀ v, π z (π z v) = π z v := by
    rintro _ ⟨s,rfl⟩ v
    obtain ⟨hr, hfix⟩ := hP s (x s) (hx s)
    apply hfix
    rw [← hr]
    exact mem_range_self v
  have hl : ∀ z ∈ K, LeftInverse (L z) (fiberDerivative T.smoothReadout (z, 0)) := by
    rintro _ ⟨s,rfl⟩
    rw [show fiberDerivative T.smoothReadout (a₀ s, 0) = F.matrix (s,t)
      from T.center_deriv (s,t)]
    exact cobordismFixedBoundary_smoothLeftInverse_left (F.matrix (s,t)) (hA s)
  let p (s : ChordInterval) : W →L[ℝ] E := (π (a₀ s)).comp (L (a₀ s))
  have hpC : Continuous p := (hπ.clm_comp hL).continuousOn.comp_continuous ha₀
    (fun s ↦ hKU (mem_range_self s))
  let pC : C(ChordInterval, W →L[ℝ] E) := ⟨p, hpC⟩
  have heD (s : ChordInterval) : mfderiv J 𝓘(ℝ, W) e (x s) =
      (mfderiv I 𝓘(ℝ, W) i (center (s,t))).comp (mfderiv J I j (x s)) := by
    rw [show ⇑e = i ∘ j from funext he, mfderiv_comp _ (i.contMDiff.mdifferentiableAt (by simp))
      (j.contMDiff.mdifferentiableAt (by simp))]
    change (mfderiv I 𝓘(ℝ,W) i (j (x s))).comp (mfderiv J I j (x s)) = _
    rw [hx]
  have hpD (s : ChordInterval) : Injective ((pC s).comp (mfderiv J 𝓘(ℝ, W) e (x s))) := by
    let B := mfderiv J I j (x s)
    let I' := mfderiv I 𝓘(ℝ, W) i (center (s,t))
    let S := F.frame (s,t)
    have hpb (b : TangentSpace J (x s)) : p s (I' (B b)) = S.symm (B b) := by
      let v := S.symm (B b)
      have hA' : F.matrix (s,t) v = I' (B b) := by
        rw [F.matrix_eq]
        change I' (S (S.symm (B b))) = _
        rw [S.apply_symm_apply]
      have hL' := cobordismFixedBoundary_smoothLeftInverse_left (F.matrix (s,t)) (hA s) v
      change L (a₀ s) (F.matrix (s,t) v) = v at hL'
      change π (a₀ s) (L (a₀ s) (I' (B b))) = v
      rw [← hA', hL']
      apply (hP s (x s) (hx s)).2
      change S v ∈ B.range
      rw [show S v = B b from S.apply_symm_apply _]
      exact mem_range_self _
    rw [heD]
    intro b c hbc
    have hbc' : p s (I' (B b)) = p s (I' (B c)) := hbc
    rw [hpb, hpb] at hbc'
    exact j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ (S.symm.injective hbc')
  obtain ⟨η, hη, huniq⟩ := exists_cobordismFixedBoundary_uniformNativeCompression e
    (⟨x, hxC⟩ : C(ChordInterval, N)) pC hpD
  let d (p : Features × E) := T.smoothReadout p - T.smoothReadout (p.1, 0)
  have hd : Continuous d := T.readout_smooth.continuous.sub
    (T.readout_smooth.continuous.comp (continuous_fst.prodMk continuous_const))
  have hcent : K ×ˢ ({0} : Set E) ⊆ d ⁻¹' ball (0 : W) η := by
    rintro ⟨z,v⟩ ⟨_, hv⟩
    have hv' : v = 0 := hv
    subst v
    change d (z, 0) ∈ ball (0 : W) η
    simpa [d] using mem_ball_self (x := (0 : W)) hη
  obtain ⟨B, Y, _, hY, hKB, h0Y, hBY⟩ :=
    generalized_tube_lemma hK isCompact_singleton (isOpen_ball.preimage hd) hcent
  obtain ⟨r', hr', hr'Y⟩ := Metric.mem_nhds_iff.1 (hY.mem_nhds (h0Y rfl))
  let r := min r' T.radius
  have hr : 0 < r := lt_min hr' T.radius_pos
  obtain ⟨_, Q, σ, _, _, hσ, _, _, hQ⟩ :=
    exists_cobordismFixedBoundary_traceSliceInverse T.smoothReadout T.readout_smooth π L
      hU hK hKU hπ hL hππ hl hr
  let ε := min σ η
  refine ⟨ε, lt_min hσ hη, ?_⟩
  intro s x' y hx' hy
  let b := i (j y) - i (center (s,t))
  let v := Q (a₀ s, b)
  obtain ⟨hv, hvp, hpr⟩ := hQ (a₀ s) (mem_range_self s) b (ball_subset_ball (min_le_left _ _) hy)
  have hvT := ball_subset_ball (min_le_right r' T.radius) hv
  have hPlane : F.frame (s,t) v ∈ (mfderiv J I j x').range := by
    change v ∈ (mfderiv J I j x').range.comap (F.frame (s,t)).toContinuousLinearMap.toLinearMap
    rw [← (hP s x' hx').1]
    exact ⟨v, hvp⟩
  have hSide := hForward s x' hx' v hvT hPlane
  obtain ⟨y', hy'⟩ := hSide
  have hc : T.smoothReadout (a₀ s, 0) = i (center (s,t)) := by
    rw [← T.exact_readout (s,t) 0 (mem_ball_self T.radius_pos), T.center_eq]
  have hvRead : T.smoothReadout (a₀ s, v) = i (j y') :=
    (T.exact_readout (s,t) v hvT).symm.trans (congrArg i hy'.symm)
  have hy'Near : e y' - e (x s) ∈ ball (0 : W) η := by
    have hd' := hBY (show (a₀ s, v) ∈ B ×ˢ Y from
      ⟨hKB (mem_range_self s), hr'Y (ball_subset_ball (min_le_left _ _) hv)⟩)
    change T.smoothReadout (a₀ s, v) - T.smoothReadout (a₀ s, 0) ∈ ball (0 : W) η at hd'
    rw [hvRead, hc] at hd'
    simpa only [he, hx] using hd'
  have hyNear : e y - e (x s) ∈ ball (0 : W) η := by
    rw [he, he, hx]
    exact ball_subset_ball (min_le_right _ _) hy
  have hEq : pC s (e y') = pC s (e y) := by
    rw [hvRead, hc] at hpr
    change p s (i (j y') - i (center (s,t))) = p s b at hpr
    dsimp only [b] at hpr
    rw [map_sub, map_sub] at hpr
    rw [he, he]
    change p s (i (j y')) = p s (i (j y))
    simpa only [sub_add_cancel] using congrArg (fun w : E ↦ w + p s (i (center (s,t)))) hpr
  have heq : y' = y := huniq s y' y hy'Near hyNear hEq
  exact ⟨v, hvT, hPlane, hy'.symm.trans (congrArg j heq)⟩

/-- For recovered vectors in the actual tube, sufficiently small ambient
displacement forces the exact trace plane whenever the native point is on
the actual side. This needs only the already verified forward implication. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeTrace_iff
    (F : CobordismFixedBoundaryAmbientFrame i center)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center F.matrix)
    (j : SmoothEmbedding J I ∞ N M) (t : ChordInterval)
    (hTrace : ∀ s, center (s,t) ∈ range j)
    (hForward : ∀ (s : ChordInterval) (x : N), j x = center (s,t) →
      ∀ v ∈ ball (0 : E) T.radius,
        F.frame (s,t) v ∈ (mfderiv J I j x).range → T.tube ((s,t),v) ∈ range j) :
    ∃ ε > (0 : ℝ), ∀ (s : ChordInterval) (x : N), j x = center (s,t) →
      ∀ v ∈ ball (0 : E) T.radius,
        i (T.tube ((s,t),v)) - i (center (s,t)) ∈ ball (0 : W) ε →
        (T.tube ((s,t),v) ∈ range j ↔ F.frame (s,t) v ∈ (mfderiv J I j x).range) := by
  obtain ⟨ε, hε, h⟩ := T.exists_nativeTraceRecovery F j t hTrace hForward
  refine ⟨ε, hε, fun s x hx v hv hsmall ↦ ⟨?_, hForward s x hx v hv⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨w, hw, hPlane, ht⟩ := h s x y hx (by rwa [hy])
  have heq : w = v := T.fiber_injective (s,t) hw hv (ht.trans hy)
  rwa [heq] at hPlane

/-- On one common ambient radius, the original lower and upper curved
traces are equivalent to the corresponding original tangent constraints. -/
theorem CobordismFixedBoundaryCompactTube.exists_twoSidedNativeTrace_iff
    [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
    (F : CobordismFixedBoundaryAmbientFrame i center)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center F.matrix)
    (h₀ : ∀ s, center (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, center (s,chordFinish) ∈ range j₁) :
    ∃ ε > (0 : ℝ),
      (∀ (s : ChordInterval) (x : N₀), j₀ x = center (s,chordStart) →
        ∀ v ∈ ball (0 : E) T.radius,
          i (T.tube ((s,chordStart),v)) - i (center (s,chordStart)) ∈ ball (0 : W) ε →
          (T.tube ((s,chordStart),v) ∈ range j₀ ↔
            F.frame (s,chordStart) v ∈ (mfderiv I₀ I j₀ x).range)) ∧
      (∀ (s : ChordInterval) (x : N₁), j₁ x = center (s,chordFinish) →
        ∀ v ∈ ball (0 : E) T.radius,
          i (T.tube ((s,chordFinish),v)) - i (center (s,chordFinish)) ∈ ball (0 : W) ε →
          (T.tube ((s,chordFinish),v) ∈ range j₁ ↔
            F.frame (s,chordFinish) v ∈ (mfderiv I₁ I j₁ x).range)) := by
  have hL (s : ChordInterval) (x : N₀) (hx : j₀ x = center (s,chordStart))
      (v : E) (hv : v ∈ ball (0 : E) T.radius)
      (hp : F.frame (s,chordStart) v ∈ (mfderiv I₀ I j₀ x).range) :
      T.tube ((s,chordStart),v) ∈ range j₀ := by
    obtain ⟨w, hw⟩ := hp
    apply T.lower_exact s v hv x hx
    refine ⟨w, ?_⟩
    rw [F.matrix_eq, mfderiv_comp _ (i.contMDiff.mdifferentiableAt (by simp))
      (j₀.contMDiff.mdifferentiableAt (by simp))]
    change mfderiv I 𝓘(ℝ, W) i (center (s,chordStart)) (F.frame (s,chordStart) v) =
      mfderiv I 𝓘(ℝ, W) i (j₀ x) (mfderiv I₀ I j₀ x w)
    rw [hx]
    exact congrArg (fun w : E ↦ mfderiv I 𝓘(ℝ, W) i (center (s,chordStart)) w) hw.symm
  have hR (s : ChordInterval) (x : N₁) (hx : j₁ x = center (s,chordFinish))
      (v : E) (hv : v ∈ ball (0 : E) T.radius)
      (hp : F.frame (s,chordFinish) v ∈ (mfderiv I₁ I j₁ x).range) :
      T.tube ((s,chordFinish),v) ∈ range j₁ := by
    obtain ⟨w, hw⟩ := hp
    apply T.upper_exact s v hv x hx
    refine ⟨w, ?_⟩
    rw [F.matrix_eq, mfderiv_comp _ (i.contMDiff.mdifferentiableAt (by simp))
      (j₁.contMDiff.mdifferentiableAt (by simp))]
    change mfderiv I 𝓘(ℝ, W) i (center (s,chordFinish)) (F.frame (s,chordFinish) v) =
      mfderiv I 𝓘(ℝ, W) i (j₁ x) (mfderiv I₁ I j₁ x w)
    rw [hx]
    exact congrArg (fun w : E ↦ mfderiv I 𝓘(ℝ, W) i (center (s,chordFinish)) w) hw.symm
  obtain ⟨ε₀, hε₀, H₀⟩ := CobordismFixedBoundaryCompactTube.exists_nativeTrace_iff (J := I₀) F T j₀ chordStart h₀ hL
  obtain ⟨ε₁, hε₁, H₁⟩ := CobordismFixedBoundaryCompactTube.exists_nativeTrace_iff (J := I₁) F T j₁ chordFinish h₁ hR
  exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁,
    (fun s x hx v hv hsmall ↦ H₀ s x hx v hv (ball_subset_ball (min_le_left _ _) hsmall)),
    (fun s x hx v hv hsmall ↦ H₁ s x hx v hv (ball_subset_ball (min_le_right _ _) hsmall))⟩

end JainFirst.Pairwise
