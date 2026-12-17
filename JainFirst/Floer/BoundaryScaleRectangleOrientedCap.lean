module

public import JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
public import JainFirst.Floer.BoundaryScaleRectangleDiscRead
import all JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
import all JainFirst.Floer.PolygonClassOrientation
import all JainFirst.DiscAreaClassSource
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareHomotopy

/-!
# The explicit finite normalized rectangle carries the analytic disc class

This is the actual compact Cayley cap with a protected radial core. Its
relative class is read from the true forward real edge, without assuming
a cap class or identifying it only after passing to real area.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

open DiscAreaComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "CI" => ChordInterval
local notation "SQ" => CI × CI

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]

/-- Pull the native disc back through the continuous finite physical cap. -/
@[expose] def Disc.boundaryRectangleCap {L : Set M} (d : Disc IM L)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) : C(SQ,M) :=
  d.closedMap.comp (boundaryRectangleTerminal hr hrR)

omit [IsManifold IM ∞ M] in
/-- The three artificial traces of the actual finite cap are the original
disc's marked value, and the physical trace uses the actual brane. -/
theorem Disc.boundaryRectangleCap_traces {L : Set M} (d : Disc IM L)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (∀ s, d.boundaryRectangleCap hr hrR (s,0) ∈ L) ∧
    (∀ s, d.boundaryRectangleCap hr hrR (s,1) = d 1) ∧
    (∀ t, d.boundaryRectangleCap hr hrR (0,t) = d 1 ∧ d.boundaryRectangleCap hr hrR (1,t) = d 1) := by
  obtain ⟨hl,hr',ht⟩ := boundaryRectangleTerminal_artificial_sides hr hrR
  obtain ⟨B,hB,_,_⟩ := boundaryRectangleTerminal_bottom_homotopy hr hrR
  refine ⟨fun s ↦ d.boundary ?_, fun s ↦ congrArg d (ht s),
    fun t ↦ ⟨congrArg d (hl t), congrArg d (hr' t)⟩⟩
  rw [← hB s]
  exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)

omit [IsManifold IM ∞ M] in
/-- The normalized terminal rectangle represents exactly the original
positively oriented actual disc in the full signed integral group. -/
theorem Disc.boundaryRectangleCap_signedClass (L : O → Set M) (a : O) (d : Disc IM (L a))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (h₀ : ∀ s, d.boundaryRectangleCap hr hrR (s,0) ∈ L a)
    (h₁ : ∀ s, d.boundaryRectangleCap hr hrR (s,1) ∈ L a) :
    signedSquareClass L a a (d.boundaryRectangleCap hr hrR) h₀ h₁ =
      PolygonClass.disc (X := TopCat.of M) L a d.relClass := by
  obtain ⟨C,hC₀,hC₁,hCend⟩ := boundaryRectangleTerminal_bottom_homotopy hr hrR
  obtain ⟨hleft,hright,htop⟩ := boundaryRectangleTerminal_artificial_sides hr hrR
  let A : C(SQ,TopCat.disk.{0} 2) := complexToStandardDisc.comp (boundaryRectangleTerminal hr hrR)
  let B : C(SQ,TopCat.diskBoundary.{0} 2) := sphereOneIsoCircleUnlifted.inv.hom.comp C
  let p : TopCat.diskBoundary.{0} 2 := sphereOneIsoCircleUnlifted.inv (1 : Circle)
  have hBot (s : CI) : A (s,0) = TopCat.diskBoundaryInclusion 2 (B (s,0)) := by
    have H := congrArg (fun f : C(discBoundary,TopCat.disk 2) ↦ f (C (s,0)))
      complexToStandardBoundary_inclusion
    change TopCat.diskBoundaryInclusion 2 (B (s,0)) =
      complexToStandardDisc (boundaryInclusion (C (s,0))) at H
    rw [H]
    exact congrArg complexToStandardDisc (Subtype.ext (hC₀ s).symm)
  have hTop (s : CI) : A (s,1) = TopCat.diskBoundaryInclusion 2 p := by
    have H := congrArg (fun f : C(discBoundary,TopCat.disk 2) ↦ f 1)
      complexToStandardBoundary_inclusion
    change TopCat.diskBoundaryInclusion 2 p = complexToStandardDisc (boundaryInclusion 1) at H
    rw [H]
    exact congrArg complexToStandardDisc (Subtype.ext (htop s))
  have hAends (t : CI) : A (0,t) = A (1,t) :=
    congrArg complexToStandardDisc (Subtype.ext ((hleft t).trans (hright t).symm))
  have hBends (t : CI) : B (0,t) = B (1,t) :=
    congrArg (fun w : Circle ↦ sphereOneIsoCircleUnlifted.inv w)
      ((hCend t).1.trans (hCend t).2.symm)
  have hBtop (s : CI) : B (s,1) = sourceBoundaryLoop s :=
    congrArg (fun w : Circle ↦ sphereOneIsoCircleUnlifted.inv w) (hC₁ s)
  have hRead : (TopPair.Hom.fst d.pairMap).hom.comp A = d.boundaryRectangleCap hr hrR := by
    ext z
    change d (diskComplexParameter (diskPoint (boundaryRectangleTerminal hr hrR z).val
      (boundaryRectangleTerminal hr hrR z).property)) = d (boundaryRectangleTerminal hr hrR z).val
    rw [diskComplexParameter_diskPoint]
  have hLift₀ (s : CI) : (TopPair.Hom.fst d.pairMap) (A (s,0)) ∈ L a := by
    change ((TopPair.Hom.fst d.pairMap).hom.comp A) (s,0) ∈ L a
    rw [hRead]
    exact h₀ s
  have hLift₁ (s : CI) : (TopPair.Hom.fst d.pairMap) (A (s,1)) ∈ L a := by
    change ((TopPair.Hom.fst d.pairMap).hom.comp A) (s,1) ∈ L a
    rw [hRead]
    exact h₁ s
  have h := signedSquareClass_of_oriented_disc_rectangle L a d.pairMap A B p
    hBot hTop hAends hBends hBtop hLift₀ hLift₁
  exact (signedSquareClass_congr L a a hRead hLift₀ hLift₁ h₀ h₁).symm.trans h

end JainFirst.Floer
