module

public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjection
public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotentDecay
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd

/-!
# The actual measured orthogonal projectors on the fixed zero-H trace

The fixed embedding, original centre frame, and true longitudinal jet
profile produce the entire C¹ tail estimate in the chosen Hilbert
measurement. The limiting measured range uses the actual common chord
midpoint and the same original boundary tangent, as in the relative
integer theorem.
-/

public noncomputable section

open Bundle Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 175000

local notation "Square" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

variable {E W B K K' M N Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace K] {I : ModelWithCorners ℝ E K}
  [TopologicalSpace K'] {J : ModelWithCorners ℝ B K'} [J.Boundaryless]
  [MetricSpace M] [ChartedSpace K M]
  [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J ∞ N]

/-- The measured orthogonal projector of the true curved trace is smooth and
has its exact chord-plane limit and derivative estimate. This conclusion is
valid for any fixed measuring equivalence of the original real fibre into
a finite-dimensional Hilbert fibre, with no isometry hypothesis. -/
theorem exists_mixedStageCobordismRelativeActualMeasuredProjectionTail
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u) (t : ChordInterval)
    (hTrace : ∀ s, u (s, t) ∈ range j)
    (hu : ContMDiffOn 𝓘(ℝ, Pt) I ∞ (stripMap u) closedStrip)
    {r : ℝ} (hr : 0 < r)
    (huEnd : ∀ positive τ, u (side positive, τ) = u (side positive, mid))
    (hRead : ∀ positive, CobordismFixedBoundaryEndReadoutJets I (stripMap u)
      (u (side positive, mid)) (!positive) r)
    (hMatrix : ∀ positive, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)))
    (e : E ≃L[ℝ] Y) (p : Bool → N) (hp : ∀ d : Bool, j (p d) = u (side d, mid)) :
    let P := fun s ↦ ((mfderiv J I j (hTrace (stripParameter s)).choose).range.comap
      (F.frame (stripParameter s,t)).toContinuousLinearMap.toLinearMap).map e.toLinearMap
    let Q := fun d : Bool ↦ (mfderiv J I j (p d)).range.map ((F.frame (side d,mid)).symm.trans e).toLinearMap
    ContDiff ℝ ∞ (fun s ↦ (P s).starProjection) ∧
      ∀ d, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖(P s).starProjection - (Q d).starProjection‖ +
          ‖deriv (fun z ↦ (P z).starProjection) s‖ ≤ C * Real.exp (-r * |s|) := by
  intro P Q
  obtain ⟨A,A₀,hA,hField,hEnd,hProfile⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j u F t hTrace hu hr huEnd hRead hMatrix
  have hRankAux (q : Square) (x : N) (B' : E →L[ℝ] E)
      (hR : B'.range = (mfderiv J I j x).range.comap (F.frame q).toLinearEquiv.toLinearMap) :
      finrank ℝ B'.range = finrank ℝ B := by
    let Z := (mfderiv J I j x).range
    let e' := (F.frame q).symm.toLinearEquiv
    have hi : Injective (mfderiv J I j x).toLinearMap :=
      j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x
    rw [hR, Submodule.comap_equiv_eq_map_symm (F.frame q).toLinearEquiv]
    exact (Submodule.equivMapOfInjective e'.toLinearMap e'.injective Z).finrank_eq.symm.trans
      (LinearMap.finrank_range_of_inj hi)
  have hAt (s : ℝ) := hField s (hTrace (stripParameter s)).choose (hTrace (stripParameter s)).choose_spec
  have hdAt (d : Bool) : j (p d) = u (side d,t) := (hp d).trans (huEnd d t).symm
  have hAtEnd (d : Bool) := hEnd d (p d) (hdAt d)
  have hP (s : ℝ) : (A s).range.map e.toLinearMap = P s :=
    congrArg (fun Z : Submodule ℝ E ↦ Z.map e.toLinearMap) (hAt s).1
  have hQ (d : Bool) : (A₀ d).range.map e.toLinearMap = Q d := by
    rw [(hAtEnd d).1]
    change ((mfderiv J I j (p d)).range.comap
      (F.frame (side d,t)).toLinearEquiv.toLinearMap).map e.toLinearMap = _
    rw [cobordismFixedBoundary_endFrame_eq (F := F) d (huEnd d) (hMatrix d).1 t,
      Submodule.comap_equiv_eq_map_symm (F.frame (side d,mid)).toLinearEquiv, ← Submodule.map_comp]
    rfl
  have hRank (s : ℝ) (d : Bool) : finrank ℝ (A s).range = finrank ℝ (A₀ d).range :=
    (hRankAux _ _ _ (hAt s).1).trans (hRankAux _ _ _ (hAtEnd d).1).symm
  have hMeasured (d : Bool) :
      ContDiff ℝ ∞ (fun s ↦ ((A s).range.map e.toLinearMap).starProjection) ∧
      ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖((A s).range.map e.toLinearMap).starProjection - ((A₀ d).range.map e.toLinearMap).starProjection‖ +
          ‖deriv (fun z ↦ ((A z).range.map e.toLinearMap).starProjection) s‖ ≤ C * Real.exp (-r * |s|) := by
    obtain ⟨C,hC,h⟩ := hProfile d
    have hIdentity (x : E) (hx : x ∈ (A₀ d).range) : A₀ d x = x :=
      (hAtEnd d).2 x ((hAtEnd d).1 ▸ hx)
    exact exists_mixedStageCobordismRelativeMeasuredProjectionTail e A (A₀ d) hA hIdentity
      (fun s ↦ hRank s d) d (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d) hC h
  have hPEq := funext hP
  refine ⟨?_, fun d ↦ ?_⟩
  · have hs := (hMeasured false).1
    exact Eq.mp (congrArg (fun X : ℝ → Submodule ℝ Y ↦ ContDiff ℝ ∞ (fun s ↦ (X s).starProjection)) hPEq) hs
  · obtain ⟨C,hC,h⟩ := (hMeasured d).2
    refine ⟨C,hC,?_⟩
    have h' : (fun s ↦ ((A s).range.map e.toLinearMap).starProjection) = (fun s ↦ (P s).starProjection) :=
      congrArg (fun X : ℝ → Submodule ℝ Y ↦ fun s ↦ (X s).starProjection) hPEq
    have hQ' := congrArg (fun X : Submodule ℝ Y ↦ X.starProjection) (hQ d)
    filter_upwards [h] with s hs
    simpa only [congrFun h' s, h', hQ'] using hs

end JainFirst.Pairwise
