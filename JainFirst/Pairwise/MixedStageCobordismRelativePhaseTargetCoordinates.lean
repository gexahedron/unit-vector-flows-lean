module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseEmbeddedReadback

/-! Compact uniform finite-coordinate recovery on the true target of the
unchanged original cylindrical tube. This is not a weighted state lift. -/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 190000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix)

local notation "Features" => (CobordismFixedBoundaryFeatures E W)

local notation "feature" => (cobordismFixedBoundaryFeature i u F.matrix)
local notation "centre" => (fun q : Square ↦ i (u q))

/-- Uniform two-sided inverse on nearby genuine manifold values.
The recovered state here is a point in a finite-dimensional fibre,
not an assertion that the reconstructed field has finite Sobolev norm. -/
theorem exists_mixedStageCobordismRelativePhaseTargetCoordinates :
    ∃ (ρ σ : ℝ) (U : Set Features) (Q : Features × W → E),
      0 < ρ ∧ 0 < σ ∧ σ ≤ T.radius ∧ IsOpen U ∧ range feature ⊆ U ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ q : Square, Q (feature q,0) = 0) ∧
      ∀ (q : Square) (y : M), ‖i y - centre q‖ < ρ →
        let v := Q (feature q,i y - centre q)
        v ∈ ball (0 : E) σ ∧ T.tube (q,v) = y ∧
        ∀ w ∈ ball (0 : E) T.radius, T.tube (q,w) = y → w = v := by
  obtain ⟨ρ₀,σ₀,U,Q,hρ₀,hσ₀,hσrad,hU,hFeat,hQ,hQ₀,hRead,hD⟩ :=
    exists_mixedStageCobordismRelativePhaseCoordinates F T
  obtain ⟨ε,hε,hInj⟩ := exists_mixedStageCobordismRelativePhaseCoordinates_injOnTarget F hU hFeat hρ₀ Q hQ hD
  let K := range feature
  have hK : IsCompact K := isCompact_range (cobordismFixedBoundaryFeature i u F.matrix).continuous
  let Δ (p : Features × E) := T.smoothReadout p - T.smoothReadout (p.1,0)
  have hΔ : Continuous Δ :=
    T.readout_smooth.continuous.sub (T.readout_smooth.continuous.comp (continuous_fst.prodMk continuous_const))
  have hΔ₀ (a : Features) : Δ (a,0) = 0 := sub_self _
  have hΔK : K ×ˢ ({0} : Set E) ⊆ Δ ⁻¹' ball (0 : W) ε := by
    rintro ⟨a,v⟩ ⟨_,hv⟩
    change v = (0 : E) at hv
    subst v
    change Δ (a,0) ∈ ball (0 : W) ε
    rw [hΔ₀]
    exact mem_ball_self hε
  obtain ⟨U₁,V₁,_,hV₁,hKU₁,hzero₁,hInto₁⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_ball.preimage hΔ) hΔK
  obtain ⟨s,hs,hsV₁⟩ := Metric.mem_nhds_iff.mp (hV₁.mem_nhds (hzero₁ rfl))
  let σ := min s σ₀
  have hσ : 0 < σ := lt_min hs hσ₀
  have hσrad' : σ ≤ T.radius := (min_le_right _ _).trans hσrad
  have hNear (q : Square) (v : E) (hv : v ∈ ball (0 : E) σ) :
      ‖i (T.tube (q,v)) - centre q‖ < ε := by
    have hm := mem_ball_zero_iff.mp (hInto₁
      (show (feature q,v) ∈ U₁ ×ˢ V₁ from
        ⟨hKU₁ (mem_range_self q),hsV₁ (ball_subset_ball (min_le_left _ _) hv)⟩))
    change ‖T.smoothReadout (feature q,v) - T.smoothReadout (feature q,0)‖ < ε at hm
    rw [← T.exact_readout q v (ball_subset_ball hσrad' hv),
      ← T.exact_readout q 0 (mem_ball_self T.radius_pos),T.center_eq] at hm
    exact hm
  let O := (U ×ˢ ball (0 : W) ρ₀) ∩ Q ⁻¹' ball (0 : E) σ
  have hO : IsOpen O := hQ.continuousOn.isOpen_inter_preimage (hU.prod isOpen_ball) isOpen_ball
  have hKO : K ×ˢ ({0} : Set W) ⊆ O := by
    rintro ⟨a,v⟩ ⟨⟨q,rfl⟩,hv⟩
    change v = (0 : W) at hv
    subst v
    refine ⟨⟨hFeat (mem_range_self q),mem_ball_self hρ₀⟩,?_⟩
    change Q (feature q,0) ∈ ball (0 : E) σ
    rw [hQ₀]
    exact mem_ball_self hσ
  obtain ⟨U₂,V₂,_,hV₂,hKU₂,hzero₂,hInto₂⟩ := generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨r,hr,hrV₂⟩ := Metric.mem_nhds_iff.mp (hV₂.mem_nhds (hzero₂ rfl))
  let ρ := min ρ₀ (min r ε)
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hr hε)
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,σ,U,Q,hρ,hσ,hσrad',hU,hFeat, hQ.mono (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))),hQ₀,?_⟩
  intro q y hy
  let v := Q (feature q,i y - centre q)
  have hv : v ∈ ball (0 : E) σ := (hInto₂
    (show (feature q,i y - centre q) ∈ U₂ ×ˢ V₂ from
      ⟨hKU₂ (mem_range_self q),hrV₂ (mem_ball_zero_iff.mpr (hy.trans_le hρr))⟩)).2
  have heq : T.tube (q,v) = y := by
    apply hInj q (hNear q v hv) (hy.trans_le hρε)
    exact (hRead q v (ball_subset_ball (min_le_right _ _) hv)).2
  exact ⟨hv,heq,fun w hw he ↦ T.fiber_injective q hw (ball_subset_ball hσrad' hv) (he.trans heq.symm)⟩

end JainFirst.Pairwise
