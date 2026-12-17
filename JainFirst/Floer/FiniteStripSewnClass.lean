module

public import JainFirst.Floer.FiniteStripPathSewing
public import JainFirst.Floer.FiniteStripPieceClock
import all JainFirst.Floer.SignedSquareSubdivision
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripCore

/-!
# Uniform comparison with finitely many actual sewn strips

The length clock is sewn along the same finite chain as the target maps.
An original strip whose mutually matching clock pieces stay uniformly
close to the actual profile squares has their exact integral class sum.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "CI" => ChordInterval

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The uniform class-conservation tolerance is independent of the number
of pieces. Both exterior chord paths are fixed in the close-map homotopy. -/
theorem Strip.exists_pos_polygonClass_eq_sum_of_close_sewn_clocks
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁) (hC₀ : IsCompact L₀) (hC₁ : IsCompact L₁) :
    ∃ ε > (0 : ℝ), ∀ (w : Strip P input output) {N : ℕ}
      (chords : Fin (N + 2) → HamiltonianChord P L₀ L₁)
      (_hOut : chords 0 = output) (_hIn : chords (Fin.last (N + 1)) = input)
      (u : ∀ i : Fin (N + 1), Strip P (chords i.succ) (chords i.castSucc))
      (seam : Fin (N + 2) → CI) (_h₀ : seam 0 = 0) (_h₁ : seam (Fin.last (N + 1)) = 1)
      (q : ∀ i : Fin (N + 1), Path (seam i.castSucc) (seam i.succ)),
      (∀ i s t, dist (w.map (q i s, t)) ((u i).map (s, t)) < ε) →
        w.polygonClass = ∑ i, (u i).polygonClass := by
  obtain ⟨ε, hε, hclose⟩ := retracts.exists_pos_fixed_end_homotopy hC₀ hC₁
  refine ⟨ε, hε, ?_⟩
  intro w N chords hOut hIn u seam h₀ h₁ q hPieces
  let r : C(CI, CI) := (sewFinitePaths N seam q).toContinuousMap
  let c (i : Fin (N + 2)) := (chords i).val
  let p (i : Fin (N + 1)) : Path (c i.castSucc) (c i.succ) := (u i).compactifiedPath
  let F := (sewFinitePaths N c p).toContinuousMap.uncurry
  let W := w.map.comp (squareLengthReparam r)
  have hr₀ : r 0 = 0 := (sewFinitePaths N seam q).source.trans h₀
  have hr₁ : r 1 = 1 := (sewFinitePaths N seam q).target.trans h₁
  have hW₀ (s : CI) : W (s, 0) ∈ L₀ := w.atLower (r s)
  have hW₁ (s : CI) : W (s, 1) ∈ L₁ := w.atUpper (r s)
  have hL (i : Fin (N + 1)) (s : CI) : p i s 0 ∈ L₀ := (u i).atLower s
  have hR (i : Fin (N + 1)) (s : CI) : p i s 1 ∈ L₁ := (u i).atUpper s
  have hF₀ (s : CI) : F (s, 0) ∈ L₀ := sewFinitePaths_side c p 0 hL s
  have hF₁ (s : CI) : F (s, 1) ∈ L₁ := sewFinitePaths_side c p 1 hR s
  have hD (z : CI × CI) : dist (W z) (F z) < ε := by
    obtain ⟨i, s, hq, hp⟩ := sewFinitePaths_point_pair seam c q p z.1
    change dist (w.map (sewFinitePaths N seam q z.1, z.2)) (sewFinitePaths N c p z.1 z.2) < ε
    rw [hq, hp]
    exact hPieces i s z.2
  obtain ⟨H, hLower, hUpper, hFixed⟩ := hclose W F hW₀ hW₁ hF₀ hF₁ hD
  have hWout (t : CI) : W (0, t) = output.val t := by
    change w.map (r 0, t) = _
    rw [hr₀]
    exact w.atOutput t
  have hWin (t : CI) : W (1, t) = input.val t := by
    change w.map (r 1, t) = _
    rw [hr₁]
    exact w.atInput t
  have hFout (t : CI) : F (0, t) = output.val t := by
    change (sewFinitePaths N c p) 0 t = _
    rw [Path.source]
    change (chords 0).val t = _
    rw [hOut]
  have hFin (t : CI) : F (1, t) = input.val t := by
    change (sewFinitePaths N c p) 1 t = _
    rw [Path.target]
    change (chords (Fin.last (N + 1))).val t = _
    rw [hIn]
  have hHom := signedSquareClass_eq_of_fixed_end_homotopy (stripLabels L₀ L₁) false true
    W F hW₀ hW₁ hF₀ hF₁ H output.val input.val hLower hUpper
    (fun τ t ↦ (hFixed 0 (fun t ↦ (hWout t).trans (hFout t).symm) τ t).trans (hWout t))
    (fun τ t ↦ (hFixed 1 (fun t ↦ (hWin t).trans (hFin t).symm) τ t).trans (hWin t))
  have hReparam := signedSquareClass_length_reparam (stripLabels L₀ L₁) false true w.map
    w.atLower w.atUpper r hr₀ hr₁
  have hSum := signedSquareClass_sewFinitePaths (stripLabels L₀ L₁) false true c p hL hR
  rw [w.polygonClass_eq_signedSquareClass]
  refine hReparam.symm.trans (hHom.trans (hSum.trans ?_))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(u i).polygonClass_eq_signedSquareClass]
  have hm : (p i).toContinuousMap.uncurry = (u i).map := ContinuousMap.ext fun _ ↦ rfl
  exact signedSquareClass_congr (stripLabels L₀ L₁) false true hm (hL i) (hR i) (u i).atLower (u i).atUpper

end JainFirst.Floer
