module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetraction
public import JainFirst.Floer.StripDomain
public import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# One radius for the native curved sides of a fixed cobordism

The compactified strip need not lie in a bounded planar chart chosen in
advance, and neither side is assumed compact. The only sets used for the
two retractions are the actual compact boundary tracks. A single ball
then works on the entire compactification and preserves both literal
embedded sides in their genuine tangent directions.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative exists_compact_fiberDerivative_radius)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

private theorem exists_uniform_fixedBoundaryBall
    {X E W : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [TopologicalSpace W]
    {F : X × E → W} (hF : Continuous F)
    {U : Set W} (hU : IsOpen U) (hu : ∀ z, F (z, 0) ∈ U) :
    ∃ r > (0 : ℝ), ∀ z v, v ∈ ball (0 : E) r → F (z, v) ∈ U := by
  have hc : (univ : Set X) ×ˢ ({0} : Set E) ⊆ F ⁻¹' U := by
    rintro ⟨z, v⟩ ⟨_, hv⟩
    change F (z, v) ∈ U
    have hv' : v = 0 := Set.mem_singleton_iff.mp hv
    rw [hv']
    exact hu z
  obtain ⟨D, V, _, hV, hD, h0, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hU.preimage hF) hc
  have h0V : (0 : E) ∈ V := h0 (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  exact ⟨r, hr, fun z v hv ↦ hprod ⟨hD (mem_univ z), hball hv⟩⟩

section Geometry

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type*}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

private def cobordismFixedBoundary_compAmbientEmbedding
    {B H' N : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ B H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M) :
    SmoothEmbedding J 𝓘(ℝ, W) ∞ N W :=
  SmoothEmbedding.ofIsSmoothEmbedding (i ∘ j)
    ⟨(i.contMDiff.comp j.contMDiff).isImmersion_of_injective_mfderiv (by simp) fun x ↦ by
      rw [mfderiv_comp _ (i.contMDiff.mdifferentiableAt (by simp))
        (j.contMDiff.mdifferentiableAt (by simp))]
      exact (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (j x)).comp
        (j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x),
      i.isSmoothEmbedding.isEmbedding.comp j.isSmoothEmbedding.isEmbedding⟩

/-- The actual smooth embedded strip and its ambient physical frame
supply compact features for the common corrected displacement. -/
def cobordismFixedBoundaryFeature
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (center : C(Square, M))
    (A : C(Square, E →L[ℝ] W)) : C(Square, CobordismFixedBoundaryFeatures E W) :=
  ⟨fun q ↦ (q.2.val, i (center q), A q),
    (continuous_subtype_val.comp continuous_snd).prodMk
      ((i.contMDiff.continuous.comp center.continuous).prodMk A.continuous)⟩

/-- A common smooth native tube over the compactified strip. Its ambient
readout has the exact vertical first jet at the centre, and the derivative
is injective on the whole uniform ball. Side preservation is with respect
to the actual tangent spaces of the literal curved embeddings. -/
structure CobordismFixedBoundaryCompactTube
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (center : C(Square, M)) (A : C(Square, E →L[ℝ] W)) where
  radius : ℝ
  radius_pos : 0 < radius
  tube : Square × E → M
  smoothReadout : CobordismFixedBoundaryFeatures E W × E → W
  readout_smooth : ContDiff ℝ ∞ smoothReadout
  tube_continuous : ContinuousOn tube (univ ×ˢ ball 0 radius)
  fiber_smooth : ∀ q, ContMDiffOn 𝓘(ℝ, E) I ∞ (fun v ↦ tube (q, v)) (ball 0 radius)
  physical_smooth :
    ContDiffOn ℝ ∞ (fun w : Point ↦ A (stripParameter w.1, chordParameter w.2)) closedStrip →
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap center) closedStrip →
    ContMDiffOn 𝓘(ℝ, Point × E) I ∞
      (fun p ↦ tube ((stripParameter p.1.1, chordParameter p.1.2), p.2))
      (closedStrip ×ˢ ball 0 radius)
  center_eq : ∀ q, tube (q, 0) = center q
  exact_readout : ∀ q v, v ∈ ball 0 radius →
    i (tube (q, v)) = smoothReadout (cobordismFixedBoundaryFeature i center A q, v)
  center_deriv : ∀ q, fiberDerivative smoothReadout (cobordismFixedBoundaryFeature i center A q, 0) = A q
  fiber_injective : ∀ q, InjOn (fun v ↦ tube (q, v)) (ball 0 radius)
  readout_deriv_injective : ∀ q v, v ∈ ball 0 radius →
    Injective (fiberDerivative smoothReadout (cobordismFixedBoundaryFeature i center A q, v))
  lower_exact : ∀ (q : ChordInterval) (v : E), v ∈ ball 0 radius → ∀ x : N₀,
    j₀ x = center (q, chordStart) →
    (∃ w : TangentSpace I₀ x, A (q, chordStart) v = mfderiv I₀ 𝓘(ℝ, W) (i ∘ j₀) x w) →
    tube ((q, chordStart), v) ∈ range j₀
  upper_exact : ∀ (q : ChordInterval) (v : E), v ∈ ball 0 radius → ∀ x : N₁,
    j₁ x = center (q, chordFinish) →
    (∃ w : TangentSpace I₁ x, A (q, chordFinish) v = mfderiv I₁ 𝓘(ℝ, W) (i ∘ j₁) x w) →
    tube ((q, chordFinish), v) ∈ range j₁

/-- Build the two-sided native tube around any actual compactified strip
with the selected fixed literal boundaries. The centre model is the given
genuine tangent frame, not a separately chosen operator domain. -/
theorem exists_cobordismFixedBoundary_compactNativeTube
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (center : C(Square, M)) (A : C(Square, E →L[ℝ] W))
    (e : ∀ q, E ≃L[ℝ] TangentSpace I (center q))
    (hA : ∀ q v, A q v = mfderiv I 𝓘(ℝ, W) i (center q) (e q v))
    (h₀ : ∀ s, center (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, center (s, chordFinish) ∈ range j₁) :
    Nonempty (CobordismFixedBoundaryCompactTube i j₀ j₁ center A) := by
  let _ : Nonempty M := ⟨center (chordStart, chordStart)⟩
  let _ : Nonempty N₀ := ⟨(h₀ chordStart).choose⟩
  let _ : Nonempty N₁ := ⟨(h₁ chordStart).choose⟩
  let e₀ := cobordismFixedBoundary_compAmbientEmbedding i j₀
  let e₁ := cobordismFixedBoundary_compAmbientEmbedding i j₁
  have he₀ : ⇑e₀ = i ∘ j₀ := by simp [e₀, cobordismFixedBoundary_compAmbientEmbedding]
  have he₁ : ⇑e₁ = i ∘ j₁ := by simp [e₁, cobordismFixedBoundary_compAmbientEmbedding]
  let X : C(Square, W) := ⟨i ∘ center, i.contMDiff.continuous.comp center.continuous⟩
  let X₀ : C(ChordInterval, W) :=
    ⟨fun q ↦ X (q, chordStart), X.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let X₁ : C(ChordInterval, W) :=
    ⟨fun q ↦ X (q, chordFinish), X.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨U, r, ρ, hU, hX, hr, hir, hρ, hρr⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout i (isCompact_range X.continuous)
      (by rintro _ ⟨q, rfl⟩; exact ⟨center q, rfl⟩)
  obtain ⟨U₀, r₀, ρ₀, hU₀, hx₀, _, hir₀, hρ₀, hρr₀⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e₀ (isCompact_range X₀.continuous)
      (by rintro _ ⟨q, rfl⟩; obtain ⟨x, hx⟩ := h₀ q
          exact ⟨x, (congrFun he₀ x).trans (congrArg i hx)⟩)
  obtain ⟨U₁, r₁, ρ₁, hU₁, hx₁, _, hir₁, hρ₁, hρr₁⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e₁ (isCompact_range X₁.continuous)
      (by rintro _ ⟨q, rfl⟩; obtain ⟨x, hx⟩ := h₁ q
          exact ⟨x, (congrFun he₁ x).trans (congrArg i hx)⟩)
  have hX' (q : Square) : X q ∈ U := hX ⟨q, rfl⟩
  have hx₀' (q : ChordInterval) : X₀ q ∈ U₀ := hx₀ ⟨q, rfl⟩
  have hx₁' (q : ChordInterval) : X₁ q ∈ U₁ := hx₁ ⟨q, rfl⟩
  let C := cobordismFixedBoundaryAmbientTube (E := E) ρ₀ ρ₁
  let feature := cobordismFixedBoundaryFeature i center A
  have hC : ContDiff ℝ ∞ C := contDiff_cobordismFixedBoundaryAmbientTube hρ₀ hρ₁
  let F : CobordismFixedBoundaryFeatures E W × E → W := ρ ∘ C
  have hF : ContDiff ℝ ∞ F := hρ.comp hC
  let c : Square × E → W := fun p ↦ C (feature p.1, p.2)
  have hc : Continuous c := hC.continuous.comp ((feature.continuous.comp continuous_fst).prodMk continuous_snd)
  have hzero (q : Square) : c (q, 0) = X q := cobordismFixedBoundaryAmbientTube_zero _ _ _
  let aff₀ : ChordInterval × E → W := fun p ↦ X₀ p.1 + A (p.1, chordStart) p.2
  let aff₁ : ChordInterval × E → W := fun p ↦ X₁ p.1 + A (p.1, chordFinish) p.2
  have ha₀ : Continuous aff₀ := (X₀.continuous.comp continuous_fst).add
    ((A.continuous.comp (continuous_fst.prodMk continuous_const)).clm_apply continuous_snd)
  have ha₁ : Continuous aff₁ := (X₁.continuous.comp continuous_fst).add
    ((A.continuous.comp (continuous_fst.prodMk continuous_const)).clm_apply continuous_snd)
  obtain ⟨d, hd, hcU⟩ := exists_uniform_fixedBoundaryBall hc hU (fun q ↦ (hzero q).symm ▸ hX' q)
  obtain ⟨d₀, hd₀, ha₀U⟩ := exists_uniform_fixedBoundaryBall ha₀ hU₀ (fun q ↦ by
    change X₀ q + A (q, chordStart) 0 ∈ U₀
    simpa only [map_zero, add_zero] using hx₀' q)
  obtain ⟨d₁, hd₁, ha₁U⟩ := exists_uniform_fixedBoundaryBall ha₁ hU₁ (fun q ↦ by
    change X₁ q + A (q, chordFinish) 0 ∈ U₁
    simpa only [map_zero, add_zero] using hx₁' q)
  have hD (q : Square) : fiberDerivative F (feature q, 0) = A q := by
    have hg := hasFDerivAt_cobordismFixedBoundaryAmbientTube_zero hρ₀ hρ₁ (feature q)
    change HasFDerivAt (fun v : E ↦ C (feature q, v)) (A q) 0 at hg
    have hdρ := (hρ.differentiable (by simp) (c (q, 0))).hasFDerivAt
    have hcomp := hdρ.comp (0 : E) hg
    have heq : (fderiv ℝ ρ (c (q, 0))).comp (A q) = A q := by
      ext v
      rw [ContinuousLinearMap.comp_apply, hzero, hA]
      exact cobordismFixedBoundary_ambientRetraction_tangent i hU r hir ρ hρ hρr (hX' q) (e q v)
    rw [heq] at hcomp
    exact (hasFDerivAt_fiberDerivative F (hF.differentiable (by simp) (feature q, 0))).unique hcomp
  have hAi (q : Square) : Injective (A q) := by
    intro v w h
    apply (e q).injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (center q)
    rwa [← hA, ← hA]
  obtain ⟨b, hb, C₀, hC₀, hquant⟩ := exists_compact_fiberDerivative_radius F
    (isCompact_range feature.continuous) hF (by rintro _ ⟨q, rfl⟩; rw [hD]; exact hAi q)
  let rad := min b (min d (min d₀ d₁))
  have hrad : 0 < rad := lt_min hb (lt_min hd (lt_min hd₀ hd₁))
  have hbd : rad ≤ b := min_le_left _ _
  have hdd : rad ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hdd₀ : rad ≤ d₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdd₁ : rad ≤ d₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrc (q : Square) (v : E) (hv : v ∈ ball 0 rad) : c (q, v) ∈ U := hcU q v (ball_subset_ball hdd hv)
  let tube : Square × E → M := r ∘ c
  have hfR (q : Square) (v : E) (hv : v ∈ ball 0 rad) : i (tube (q, v)) = F (feature q, v) :=
    (hρr (hrc q v hv)).symm
  refine ⟨{
    radius := rad
    radius_pos := hrad
    tube := tube
    smoothReadout := F
    readout_smooth := hF
    tube_continuous := hr.continuousOn.comp hc.continuousOn (fun p hp ↦ hrc p.1 p.2 hp.2)
    fiber_smooth := ?_
    physical_smooth := ?_
    center_eq := fun q ↦ by change r (c (q, 0)) = _; rw [hzero]; exact hir _
    exact_readout := hfR
    center_deriv := hD
    fiber_injective := ?_
    readout_deriv_injective := ?_
    lower_exact := ?_
    upper_exact := ?_
  }⟩
  · intro q
    have hqc : ContDiff ℝ ∞ (fun v : E ↦ c (q, v)) := by
      change ContDiff ℝ ∞ (C ∘ fun v : E ↦ (feature q, v))
      exact hC.comp ((contDiff_const (c := feature q)).prodMk contDiff_id)
    exact hr.comp hqc.contDiffOn.contMDiffOn (fun v hv ↦ hrc q v hv)
  · intro hAs hu
    have ht : ContDiffOn ℝ ∞ (fun w : Point ↦ (chordParameter w.2).val) closedStrip := by
      refine contDiff_snd.contDiffOn.congr fun w hw ↦ ?_
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one hw)
    have hx : ContDiffOn ℝ ∞ (i ∘ stripMap center) closedStrip :=
      (i.contMDiff.comp_contMDiffOn hu).contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun w : Point ↦ feature (stripParameter w.1, chordParameter w.2))
        closedStrip := ht.prodMk (hx.prodMk hAs)
    have hm : MapsTo (Prod.fst : Point × E → Point) (closedStrip ×ˢ ball 0 rad) closedStrip :=
      fun _ hw ↦ hw.1
    have hq : ContDiffOn ℝ ∞
        (fun p : Point × E ↦ (feature (stripParameter p.1.1, chordParameter p.1.2), p.2))
        (closedStrip ×ˢ ball 0 rad) :=
      (hg.comp contDiff_fst.contDiffOn hm).prodMk contDiff_snd.contDiffOn
    exact hr.comp (hC.comp_contDiffOn hq).contMDiffOn
      (fun p hp ↦ hrc (stripParameter p.1.1, chordParameter p.1.2) p.2 hp.2)
  · intro q v hv w hw heq
    exact (hquant (feature q) (mem_range_self q)).1 (ball_subset_ball hbd hv)
      (ball_subset_ball hbd hw) ((hfR q v hv).symm.trans ((congrArg i heq).trans (hfR q w hw)))
  · intro q v hv
    let L := fiberDerivative F (feature q, v)
    intro w w' heq
    have hn := ((hquant (feature q) (mem_range_self q)).2 v (ball_subset_ball hbd hv) (w - w')).2
    have hz : L (w - w') = 0 := by rw [map_sub, heq, sub_self]
    change ‖w - w'‖ ≤ C₀ * ‖L (w - w')‖ at hn
    rw [hz, norm_zero, mul_zero] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  · rintro q v hv x hx ⟨w, hw⟩
    have hxc : X₀ q = e₀ x := ((congrFun he₀ x).trans (congrArg i hx)).symm
    rw [← he₀] at hw
    have hfix : ρ₀ (X₀ q) = X₀ q := by
      rw [hxc, hρr₀ (hxc ▸ hx₀' q)]
      change e₀ (r₀ (e₀ x)) = e₀ x
      rw [hir₀]
    have hTan : fderiv ℝ ρ₀ (X₀ q) (A (q, chordStart) v) = A (q, chordStart) v := by
      rw [hxc, hw]
      exact cobordismFixedBoundary_ambientRetraction_tangent e₀ hU₀ r₀ hir₀ ρ₀ hρ₀ hρr₀
        (hxc ▸ hx₀' q) w
    have hC₀eq : c ((q, chordStart), v) = ρ₀ (aff₀ (q, v)) :=
      cobordismFixedBoundaryAmbientTube_lower _ _ _ _ _ hfix hTan
    refine ⟨r₀ (aff₀ (q, v)), ?_⟩
    change _ = r (c ((q, chordStart), v))
    rw [hC₀eq, hρr₀ (ha₀U q v (ball_subset_ball hdd₀ hv))]
    change _ = r (e₀ (r₀ (aff₀ (q, v))))
    rw [he₀]
    exact (hir _).symm
  · rintro q v hv x hx ⟨w, hw⟩
    have hxc : X₁ q = e₁ x := ((congrFun he₁ x).trans (congrArg i hx)).symm
    rw [← he₁] at hw
    have hfix : ρ₁ (X₁ q) = X₁ q := by
      rw [hxc, hρr₁ (hxc ▸ hx₁' q)]
      change e₁ (r₁ (e₁ x)) = e₁ x
      rw [hir₁]
    have hTan : fderiv ℝ ρ₁ (X₁ q) (A (q, chordFinish) v) = A (q, chordFinish) v := by
      rw [hxc, hw]
      exact cobordismFixedBoundary_ambientRetraction_tangent e₁ hU₁ r₁ hir₁ ρ₁ hρ₁ hρr₁
        (hxc ▸ hx₁' q) w
    have hC₁eq : c ((q, chordFinish), v) = ρ₁ (aff₁ (q, v)) :=
      cobordismFixedBoundaryAmbientTube_upper _ _ _ _ _ hfix hTan
    refine ⟨r₁ (aff₁ (q, v)), ?_⟩
    change _ = r (c ((q, chordFinish), v))
    rw [hC₁eq, hρr₁ (ha₁U q v (ball_subset_ball hdd₁ hv))]
    change _ = r (e₁ (r₁ (aff₁ (q, v))))
    rw [he₁]
    exact (hir _).symm

end Geometry

end JainFirst.Pairwise
