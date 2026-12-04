module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeProjection

/-! Stable compression of actual embedded side points when the original
projector has a larger codomain than the native side. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {B D W H N : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A fixed continuous compression at one centre proves injectivity for the
unchanged projected ambient embedding throughout a product neighborhood.
In particular its codomain may be the full strip fibre while its domain is
only the brane. -/
theorem exists_cobordismFixedBoundary_nativeCompression_injective
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ N W) (x : N) (P : W →L[ℝ] D)
    (hP : Injective (P.comp (mfderiv I 𝓘(ℝ, W) i x))) :
    ∃ (U : Set (W →L[ℝ] D)) (V : Set N), IsOpen U ∧ IsOpen V ∧ P ∈ U ∧ x ∈ V ∧
      ∀ p ∈ U, InjOn (fun y ↦ p (i y)) V := by
  let L : B →L[ℝ] D := P.comp (mfderiv I 𝓘(ℝ, W) i x)
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (show Injective L from hP)
  have hRP : Injective ((R.comp P).comp (mfderiv I 𝓘(ℝ, W) i x)) := by
    intro a b h
    change R (L a) = R (L b) at h
    exact (hR a).symm.trans (h.trans (hR b))
  obtain ⟨U, V, hU, hV, hU₀, hxV, hUV⟩ :=
    exists_cobordismFixedBoundary_nativeProjection_injective i x (R.comp P) hRP
  have hc : Continuous (fun p : W →L[ℝ] D ↦ R.comp p) := continuous_const.clm_comp continuous_id
  refine ⟨(fun p : W →L[ℝ] D ↦ R.comp p) ⁻¹' U, V, hU.preimage hc, hV, hU₀, hxV, ?_⟩
  intro p hp a ha b hb he
  exact hUV (R.comp p) hp ha hb (congrArg R he)

/-- Uniform injectivity for two native points close to any point of a compact
track. Distances are measured in the unchanged ambient embedding. -/
theorem exists_cobordismFixedBoundary_uniformNativeCompression
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ N W) (x : C(X, N)) (P : C(X, W →L[ℝ] D))
    (hP : ∀ q, Injective ((P q).comp (mfderiv I 𝓘(ℝ, W) i (x q)))) :
    ∃ ε > (0 : ℝ), ∀ (q : X) (y z : N),
      i y - i (x q) ∈ ball (0 : W) ε →
      i z - i (x q) ∈ ball (0 : W) ε →
      P q (i y) = P q (i z) → y = z := by
  choose U V hU hV hPU hxV hInj using fun q ↦
    exists_cobordismFixedBoundary_nativeCompression_injective i (x q) (P q) (hP q)
  choose O hO hOV using fun q ↦ i.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 (hV q)
  let L : X × (W × W) → W := fun b ↦ i (x b.1) + b.2.1
  let R : X × (W × W) → W := fun b ↦ i (x b.1) + b.2.2
  have hc : Continuous (fun q ↦ i (x q)) := i.contMDiff.continuous.comp x.continuous
  have hL : Continuous L := (hc.comp continuous_fst).add continuous_snd.fst
  have hR : Continuous R := (hc.comp continuous_fst).add continuous_snd.snd
  let N (q : X) : Set (X × (W × W)) :=
    (fun b ↦ P b.1) ⁻¹' U q ∩ (L ⁻¹' O q ∩ R ⁻¹' O q)
  let S := ⋃ q, N q
  have hS : IsOpen S := isOpen_iUnion fun q ↦
    ((hU q).preimage (P.continuous.comp continuous_fst)).inter
      (((hO q).preimage hL).inter ((hO q).preimage hR))
  have hSZ : (univ : Set X) ×ˢ ({0} : Set (W × W)) ⊆ S := by
    rintro ⟨q, b⟩ ⟨_, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hx : i (x q) ∈ O q := by
      change x q ∈ i ⁻¹' O q
      rw [hOV q]
      exact hxV q
    exact mem_iUnion.2 ⟨q, hPU q, by simpa [L] using hx, by simpa [R] using hx⟩
  obtain ⟨U', B, _, hB, hU', h0B, hUB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hS hSZ
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (h0B rfl))
  refine ⟨ε, hε, ?_⟩
  intro q y z hy hz hEq
  let b := (i y - i (x q), i z - i (x q))
  have hb : b ∈ ball (0 : W × W) ε := by
    rw [show (0 : W × W) = ((0 : W), (0 : W)) from rfl, ← ball_prod_same]
    exact ⟨hy, hz⟩
  have hqb : (q, b) ∈ S := hUB ⟨hU' (mem_univ q), hεB hb⟩
  obtain ⟨q', hq', hY, hZ⟩ := mem_iUnion.1 hqb
  have hyO : i y ∈ O q' := by
    change i (x q) + (i y - i (x q)) ∈ O q' at hY
    simpa [add_comm (i (x q))] using hY
  have hzO : i z ∈ O q' := by
    change i (x q) + (i z - i (x q)) ∈ O q' at hZ
    simpa [add_comm (i (x q))] using hZ
  exact hInj q' (P q) hq' ((hOV q') ▸ hyO) ((hOV q') ▸ hzO) hEq


end JainFirst.Pairwise
