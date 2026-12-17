module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseTargetCoordinates
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseConnectedTrace
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryRecovery
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-! The exact full fibre inverse reads true nearby points of both actual
fixed branes in their native linear trace planes. The branes themselves
need not be globally compact. -/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology JainFirst.NativeInterface.V2
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 190000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix)

local notation "Features" => (CobordismFixedBoundaryFeatures E W)

local notation "feature" => (cobordismFixedBoundaryFeature i u F.matrix)
local notation "centre" => (fun q : Square ↦ i (u q))

section OneSide

variable {B HJ N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace HJ] {J : ModelWithCorners ℝ B HJ} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HJ N] [IsManifold J ∞ N]

private def phaseTraceBrane (j : SmoothEmbedding J I ∞ N M) : BraneData I M where
  modelSpace := B
  chartSpace := HJ
  model := J
  carrier := N
  embedding := j

omit [IsManifold I ∞ M] [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
private theorem mixedStageCobordismRelativePhase_readActualSide
    (j : SmoothEmbedding J I ∞ N M) (t : ChordInterval)
    (ht : ∀ s : ChordInterval, u (s,t) ∈ range j)
    (P : ChordInterval → Submodule ℝ E)
    (hDim : ∀ s, finrank ℝ (P s) = finrank ℝ B)
    (hSide : ∀ (s : ChordInterval) (v : E), v ∈ ball (0 : E) T.radius →
      v ∈ P s → T.tube ((s,t),v) ∈ range j)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Set Features} (Q : Features × W → E)
    (hFeat : range feature ⊆ U) (hQ : ContinuousOn Q (U ×ˢ ball (0 : W) ρ))
    (hQ₀ : ∀ q : Square, Q (feature q,0) = 0)
    (hRead : ∀ (q : Square) (y : M), ‖i y - centre q‖ < ρ →
      let v := Q (feature q,i y - centre q)
      v ∈ ball (0 : E) T.radius ∧ T.tube (q,v) = y) :
    ∃ ε > (0 : ℝ), ∀ (s : ChordInterval) (y : M), y ∈ range j →
      ‖i y - centre (s,t)‖ < ε → Q (feature (s,t),i y - centre (s,t)) ∈ P s := by
  let e := cobordismFixedBoundary_compAmbientEmbedding i j
  let : Nonempty N := ⟨(ht chordStart).choose⟩
  let p : C(ChordInterval,M) := ⟨fun s ↦ u (s,t),u.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he' : (e : N → W) = i ∘ j := by simp [e,cobordismFixedBoundary_compAmbientEmbedding]
  have he (x : N) : e x = i (j x) := congrFun he' x
  obtain ⟨ε,hε,hJoin⟩ := exists_mixedStageCobordismRelativePhase_connectedTraceNeighborhood e
    i.contMDiff.continuous j.contMDiff.continuous he p ht hρ
  refine ⟨ε,hε,?_⟩
  intro s y hy hyNear
  obtain ⟨C,hConn,hC,hs,hyC,hNeigh⟩ := hJoin s y hy hyNear
  let read (x : M) := Q (feature (s,t),i x - centre (s,t))
  let f (v : E) := T.tube ((s,t),v)
  let Br := phaseTraceBrane j
  let : Br.model.Boundaryless := inferInstanceAs J.Boundaryless
  let : IsManifold Br.model ∞ Br.carrier := inferInstanceAs (IsManifold J ∞ N)
  have hReadC : ContinuousOn read C := hQ.comp
    (continuous_const.prodMk (i.contMDiff.continuous.sub continuous_const)).continuousOn
    (fun z hz ↦ ⟨hFeat (mem_range_self (s,t)),mem_ball_zero_iff.mpr (hNeigh z hz)⟩)
  have hRec (x : M) (hx : x ∈ C) : read x ∈ ball (0 : E) T.radius ∧ f (read x) = x :=
    hRead (s,t) x (hNeigh x hx)
  have hInit : read (p s) ∈ P s := by
    change Q (feature (s,t),centre (s,t) - centre (s,t)) ∈ P s
    rw [sub_self,hQ₀]
    exact Submodule.zero_mem _
  have hLocal (v : E) (hv : v ∈ (P s : Set E) ∩ ball 0 T.radius) :
      f '' ((P s : Set E) ∩ ball 0 T.radius) ∈ 𝓝[range j] (f v) := by
    change f '' ((P s : Set E) ∩ ball 0 T.radius) ∈ 𝓝[Br.support] (f v)
    exact spatialFiberBoundary_image_mem_nhdsWithin Br j.isSmoothEmbedding f (P s) T.radius
      (T.fiber_smooth (s,t)) (fun v hv ↦ hSide s v hv.2 hv.1) (hDim s)
      hv.1 hv.2 (T.vertical_mfderiv_injective (s,t) v hv.2)
  exact spatialFiberBoundary_recovery_mem_of_isConnected (P s) T.radius f read hConn hC hs hyC
    hReadC (fun x hx ↦ (hRec x hx).1) (fun x hx ↦ (hRec x hx).2) hInit
    (T.fiber_injective (s,t)) hLocal

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ B] [J.Boundaryless] [IsManifold J ∞ N] in
private theorem mixedStageCobordismRelativePhase_exactSideDimension
    (j : SmoothEmbedding J I ∞ N M) (q : Square) (x : N) :
    finrank ℝ ((mfderiv J I j x).range.comap
      (F.frame q).toContinuousLinearMap.toLinearMap) = finrank ℝ B := by
  rw [show (F.frame q).toContinuousLinearMap.toLinearMap = (F.frame q).toLinearEquiv.toLinearMap from rfl,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  exact LinearMap.finrank_range_of_inj (j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ B] [J.Boundaryless] [IsManifold J ∞ N] in
private theorem mixedStageCobordismRelativePhase_exactSideTangent
    (j : SmoothEmbedding J I ∞ N M) (q : Square) (x : N) (hx : j x = u q) (v : E)
    (hv : v ∈ (mfderiv J I j x).range.comap (F.frame q).toContinuousLinearMap.toLinearMap) :
    ∃ w : TangentSpace J x, F.matrix q v = mfderiv J 𝓘(ℝ, W) (i ∘ j) x w := by
  obtain ⟨w,hw⟩ := hv
  refine ⟨w,?_⟩
  let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
  let a : E := F.frame q v
  have ha : (mfderiv J I j x w : E) = a := hw
  calc
    _ = D (u q) a := F.matrix_eq q v
    _ = D (j x) a := congrArg (fun y : M ↦ D y a) hx.symm
    _ = D (j x) (mfderiv J I j x w) := congrArg (D (j x)) ha.symm
    _ = _ := (mfderiv_comp_apply x (i.contMDiff.mdifferentiableAt (by simp))
      (j.contMDiff.mdifferentiableAt (by simp)) w).symm

end OneSide

/-- Beyond finite recovery, the same coordinate formula reads every
nearby genuinely fixed-boundary point in its literal native trace
plane. The lower and upper radii are chosen simultaneously. -/
theorem exists_mixedStageCobordismRelativePhaseTargetCoordinates_readTrace
    (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁) :
    ∃ (ρ σ : ℝ) (U : Set Features) (Q : Features × W → E),
      0 < ρ ∧ 0 < σ ∧ σ ≤ T.radius ∧ IsOpen U ∧ range feature ⊆ U ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ q : Square, Q (feature q,0) = 0) ∧
      (∀ (q : Square) (y : M), ‖i y - centre q‖ < ρ →
        let v := Q (feature q,i y - centre q)
        v ∈ ball (0 : E) σ ∧ T.tube (q,v) = y) ∧
      ∀ (side : Bool) (s : ℝ) (y : M),
        y ∈ (if side then range j₁ else range j₀) →
        let q : Square := (stripParameter s,if side then chordFinish else chordStart)
        ‖i y - centre q‖ < ρ →
          Q (feature q,i y - centre q) ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁ side s := by
  obtain ⟨ρ,σ,U,Q,hρ,hσ,hσT,hU,hFeat,hQ,hQ₀,hRead⟩ :=
    exists_mixedStageCobordismRelativePhaseTargetCoordinates F T
  have hRead' (q : Square) (y : M) (hy : ‖i y - centre q‖ < ρ) :
      let v := Q (feature q,i y - centre q)
      v ∈ ball (0 : E) T.radius ∧ T.tube (q,v) = y :=
    ⟨ball_subset_ball hσT (hRead q y hy).1,(hRead q y hy).2.1⟩
  let P₀ (s : ChordInterval) := (mfderiv I₀ I j₀ (h₀ s).choose).range.comap
      (F.frame (s,chordStart)).toContinuousLinearMap.toLinearMap
  let P₁ (s : ChordInterval) := (mfderiv I₁ I j₁ (h₁ s).choose).range.comap
      (F.frame (s,chordFinish)).toContinuousLinearMap.toLinearMap
  obtain ⟨ε₀,hε₀,hTrace₀⟩ := mixedStageCobordismRelativePhase_readActualSide F T j₀ chordStart h₀ P₀
    (fun s ↦ mixedStageCobordismRelativePhase_exactSideDimension F j₀ (s,chordStart) (h₀ s).choose)
    (fun s v hv hp ↦ T.lower_exact s v hv (h₀ s).choose (h₀ s).choose_spec
      (mixedStageCobordismRelativePhase_exactSideTangent F j₀ (s,chordStart) (h₀ s).choose (h₀ s).choose_spec v hp))
    hρ Q hFeat hQ.continuousOn hQ₀ hRead'
  obtain ⟨ε₁,hε₁,hTrace₁⟩ := mixedStageCobordismRelativePhase_readActualSide F T j₁ chordFinish h₁ P₁
    (fun s ↦ mixedStageCobordismRelativePhase_exactSideDimension F j₁ (s,chordFinish) (h₁ s).choose)
    (fun s v hv hp ↦ T.upper_exact s v hv (h₁ s).choose (h₁ s).choose_spec
      (mixedStageCobordismRelativePhase_exactSideTangent F j₁ (s,chordFinish) (h₁ s).choose (h₁ s).choose_spec v hp))
    hρ Q hFeat hQ.continuousOn hQ₀ hRead'
  let ε := min ρ (min ε₀ ε₁)
  have hε : 0 < ε := lt_min hρ (lt_min hε₀ hε₁)
  refine ⟨ε,σ,U,Q,hε,hσ,hσT,hU,hFeat,
    hQ.mono (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))),hQ₀,?_,?_⟩
  · intro q y hy
    have hh := hRead q y (hy.trans_le (min_le_left _ _))
    exact ⟨hh.1,hh.2.1⟩
  · intro side s y hy
    cases side
    · simp only [Bool.false_eq_true, ite_false] at hy ⊢
      intro hnear
      have hh := hTrace₀ (stripParameter s) y hy
        (hnear.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      exact hh
    · simp only [ite_true] at hy ⊢
      intro hnear
      have hh := hTrace₁ (stripParameter s) y hy
        (hnear.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      exact hh

end JainFirst.Pairwise
