module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseTargetCoordinates
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import Mathlib.Topology.ContinuousMap.Compact

/-! Compact-open nearby true maps have unique continuous displacement
fields in the same actual tube. Finite smoothness and the genuine fixed
ends are retained. The completed weighted-state lift is separate. -/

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

local notation "Maps" => C(Square, M)
local notation "Fields" => C(Square, E)
local notation "Point" => (ℝ × ℝ)

/-- The true compact-open map neighbourhood, the continuous recovered
fields and the exact fixed-end and finite-strip smoothness statements. -/
theorem exists_mixedStageCobordismRelativePhaseCompactMapReadback
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) :
    ∃ (V : Set Maps) (read : Maps → Fields),
      IsOpen V ∧ u ∈ V ∧ ContinuousOn read V ∧ read u = 0 ∧
      ∀ m ∈ V,
        (∀ q : Square, read m q ∈ ball (0 : E) T.radius ∧ T.tube (q,read m q) = m q) ∧
        (∀ q : Square, m q = u q → read m q = 0) ∧
        (ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap m) closedStrip →
          ContDiffOn ℝ ∞ (stripMap (read m)) closedStrip) := by
  obtain ⟨ρ,σ,U,Q,hρ,_,hσT,hU,hFeat,hQ,hQ₀,hTube⟩ :=
    exists_mixedStageCobordismRelativePhaseTargetCoordinates F T
  let c : C(M,W) := ⟨i,i.contMDiff.continuous⟩
  let V : Set Maps := c.comp ⁻¹' ball (c.comp u) ρ
  have hV : IsOpen V := isOpen_ball.preimage (ContinuousMap.continuous_postcomp c)
  have huV : u ∈ V := mem_ball_self hρ
  let D (p : Maps × Square) : Features × W := (feature p.2,i (p.1 p.2) - centre p.2)
  have hD : Continuous D := ((cobordismFixedBoundaryFeature i u F.matrix).continuous.comp continuous_snd).prodMk
    ((i.contMDiff.continuous.comp continuous_eval).sub ((i.contMDiff.continuous.comp u.continuous).comp continuous_snd))
  have hNear (m : Maps) (hm : m ∈ V) (q : Square) : ‖i (m q) - centre q‖ < ρ := by
    have hball : c.comp m ∈ ball (c.comp u) ρ := hm
    have hh := (ContinuousMap.dist_apply_le_dist (f := c.comp m) (g := c.comp u) q).trans_lt (mem_ball.mp hball)
    change dist (i (m q)) (i (u q)) < ρ at hh
    rw [dist_eq_norm] at hh
    exact hh
  have hMaps : MapsTo D (V ×ˢ (univ : Set Square)) (U ×ˢ ball (0 : W) ρ) :=
    fun p hp ↦ ⟨hFeat (mem_range_self p.2),mem_ball_zero_iff.mpr (hNear p.1 hp.1 p.2)⟩
  classical
  let read (m : Maps) : Fields :=
    if hm : m ∈ V then ⟨fun q ↦ Q (D (m,q)), hQ.continuousOn.comp_continuous
      (hD.comp (continuous_const.prodMk continuous_id)) (fun q ↦ hMaps ⟨hm,mem_univ q⟩)⟩ else 0
  have hRead (m : Maps) (hm : m ∈ V) (q : Square) :
      read m q = Q (feature q,i (m q) - centre q) := by
    simp only [read,dite_eq_left hm,D]
    rfl
  have hReadCont : ContinuousOn read V := ContinuousMap.continuousOn_of_continuousOn_uncurry read
    ((hQ.continuousOn.comp hD.continuousOn hMaps).congr (fun p hp ↦ hRead p.1 hp.1 p.2))
  have hZero (m : Maps) (hm : m ∈ V) (q : Square) (he : m q = u q) : read m q = 0 := by
    rw [hRead m hm q,he,sub_self,hQ₀]
  refine ⟨V,read,hV,huV,hReadCont,ContinuousMap.ext (fun q ↦ hZero u huV q rfl),?_⟩
  intro m hm
  refine ⟨?_,hZero m hm,?_⟩
  · intro q
    have h := hTube q (m q) (hNear m hm q)
    rw [hRead m hm q]
    exact ⟨ball_subset_ball hσT h.1,h.2.1⟩
  · intro hSmooth
    let ψ (z : Point) := (stripParameter z.1,chordParameter z.2)
    let G (z : Point) : Features × W := (feature (ψ z),i (stripMap m z) - i (stripMap u z))
    have hg₁ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u F hu
    have hm' : ContDiffOn ℝ ∞ (i ∘ stripMap m) closedStrip := (i.contMDiff.comp_contMDiffOn hSmooth).contDiffOn
    have hu' : ContDiffOn ℝ ∞ (i ∘ stripMap u) closedStrip := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
    have hG : ContDiffOn ℝ ∞ G closedStrip := hg₁.prodMk (hm'.sub hu')
    have hGQ : MapsTo G closedStrip (U ×ˢ ball (0 : W) ρ) := fun z _ ↦
      hMaps (show (m,ψ z) ∈ V ×ˢ (univ : Set Square) from ⟨hm,mem_univ _⟩)
    exact (hQ.comp hG hGQ).congr (fun z _ ↦ hRead m hm (ψ z))

end JainFirst.Pairwise
