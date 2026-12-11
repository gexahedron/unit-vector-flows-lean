module

public import JainFirst.Floer.BoundaryScaleRectangleDiscRead
public import JainFirst.Native.NativeDiscFacePreglueCutoffOrientation
import all JainFirst.Floer.PolygonClassOrientation
import all JainFirst.DiscAreaClassSource
import all JainFirst.Floer.Disc
import Mathlib.Tactic

/-! Integral class of the actual finite-cutoff lower rectangle after
the original Hamiltonian clock is flattened there. The cap keeps the
literal disc coordinate, not the normalized comparison cutoff. -/

@[expose] public noncomputable section

open CategoryTheory Complex Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeDiscFacePreglue

open Floer DiscAreaComparison

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The actual lower physical patch with half-width and height one half.
This is a fixed rectangle; the insertion scale enters its cap separately. -/
def lowerDiscCutoffRectanglePoint (node : ℝ) (q : ChordInterval × ChordInterval) :
    ℝ × ℝ :=
  (node + (1 / 2 : ℝ) * (2 * (q.1 : ℝ) - 1), (1 / 2 : ℝ) * (q.2 : ℝ))

/-- The actual closed finite rectangle lies in the original closed strip
and in the exact half-width/height box used by the shared clock. -/
theorem lowerDiscCutoffRectanglePoint_geometry (node : ℝ) (q : ChordInterval × ChordInterval) :
    let p := lowerDiscCutoffRectanglePoint node q
    p ∈ Floer.closedStrip ∧ (node - 1 / 2 ≤ p.1 ∧ p.1 ≤ node + 1 / 2) ∧ p.2 ≤ 1 / 2 := by
  change (0 ≤ (1 / 2 : ℝ) * (q.2 : ℝ) ∧ (1 / 2 : ℝ) * (q.2 : ℝ) ≤ 1) ∧
    (node - 1 / 2 ≤ node + (1 / 2 : ℝ) * (2 * (q.1 : ℝ) - 1) ∧
      node + (1 / 2 : ℝ) * (2 * (q.1 : ℝ) - 1) ≤ node + 1 / 2) ∧
    (1 / 2 : ℝ) * (q.2 : ℝ) ≤ 1 / 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [q.2.property.1]
  · linarith [q.2.property.2]
  · linarith [q.1.property.1]
  · linarith [q.1.property.2]
  · linarith [q.2.property.2]

/-- The exact cutoff coordinate of the original finite lower rectangle,
as a continuous map into the closed disc. -/
def lowerDiscCutoffRectangleCoordinate (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, closedDisc) := by
  let z := lowerDiscCutoffRectanglePoint node
  have hz : Continuous z := by unfold z lowerDiscCutoffRectanglePoint; fun_prop
  have hStrip (q : ChordInterval × ChordInterval) : z q ∈ Floer.closedStrip :=
    (lowerDiscCutoffRectanglePoint_geometry node q).1
  let f := discCoordinate false node ε
  have hfc : Continuous (f ∘ z) := continuousOn_univ.1
    ((discCoordinate_contDiffOn false node hε).continuousOn.comp hz.continuousOn
      (fun q _ ↦ hStrip q))
  have hMem (q : ChordInterval × ChordInterval) : (f ∘ z) q ∈ closedDisc :=
    mem_closedBall_zero_iff.mpr (discCoordinate_norm_le_one false node hε (hStrip q))
  exact ⟨fun q ↦ ⟨f (z q), hMem q⟩, hfc.subtype_mk hMem⟩

private theorem lowerDiscCutoffRectangleCoordinate_outer (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ t, (lowerDiscCutoffRectangleCoordinate node hε (0,t)).val = 1) ∧
    (∀ t, (lowerDiscCutoffRectangleCoordinate node hε (1,t)).val = 1) ∧
    ∀ s, (lowerDiscCutoffRectangleCoordinate node hε (s,1)).val = 1 := by
  have hLong (q : ChordInterval × ChordInterval)
      (hq : (1 : ℝ) / 4 ≤ |(lowerDiscCutoffRectanglePoint node q).1 - node|) :
      (lowerDiscCutoffRectangleCoordinate node hε q).val = 1 := by
    change discCoordinate false node ε (lowerDiscCutoffRectanglePoint node q) = 1
    exact discCoordinate_eq_one_of_far false node ε hq
  have hFar (q : ChordInterval × ChordInterval)
      (hq : (1 : ℝ) / 4 ≤ ‖sideCoordinate false node (lowerDiscCutoffRectanglePoint node q)‖) :
      (lowerDiscCutoffRectangleCoordinate node hε q).val = 1 := by
    change cutoffCayley insertionCutoff ε
      (sideCoordinate false node (lowerDiscCutoffRectanglePoint node q)) = 1
    exact cutoffCayley_eq_one_of_cutoff_eq_zero insertionCutoff insertionCutoff_pos_zero ε
      (insertionCutoff_eq_zero hq)
  refine ⟨fun t ↦ hLong (0,t) ?_, fun t ↦ hLong (1,t) ?_, fun s ↦ hFar (s,1) ?_⟩
  · have he : (lowerDiscCutoffRectanglePoint node (0,t)).1 - node = -(1 / 2 : ℝ) := by
      change node + (1 / 2 : ℝ) * (2 * 0 - 1) - node = -(1 / 2 : ℝ)
      ring
    rw [he]
    norm_num
  · have he : (lowerDiscCutoffRectanglePoint node (1,t)).1 - node = (1 / 2 : ℝ) := by
      change node + (1 / 2 : ℝ) * (2 * 1 - 1) - node = (1 / 2 : ℝ)
      ring
    rw [he]
    norm_num
  · have he :
        (sideCoordinate false node (lowerDiscCutoffRectanglePoint node (s,1))).im = (1 / 2 : ℝ) := by
      norm_num [lowerDiscCutoffRectanglePoint, sideCoordinate_im]
    have hn := Complex.abs_im_le_norm (sideCoordinate false node (lowerDiscCutoffRectanglePoint node (s,1)))
    rw [he, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hn
    exact (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2).trans hn

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Pulling a disc back through this very cutoff on the finite lower
physical rectangle preserves its positive integral class. For the
ordinary preglue the disc is its original marked representative,
read in the already fixed mark-one rotation. -/
theorem lowerDiscCutoffRectangle_signedClass
    (L : O → Set M) (a : O) (d : Disc IM (L a)) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let F := d.closedMap.comp (lowerDiscCutoffRectangleCoordinate node hε)
    ∃ (h₀ : ∀ s, F (s,0) ∈ L a) (h₁ : ∀ s, F (s,1) ∈ L a),
      signedSquareClass L a a F h₀ h₁ =
        PolygonClass.disc (X := TopCat.of M) L a d.relClass := by
  let A := lowerDiscCutoffRectangleCoordinate node hε
  obtain ⟨B,hBottom,hLoop,hSides⟩ := discCoordinate_lower_bottom_homotopy node
    (R := (1 : ℝ) / 2) hε (by norm_num)
  have hB (s : ChordInterval) : (B (s,0) : ℂ) = (A (s,0)).val := by
    change (B (s,0) : ℂ) = discCoordinate false node ε (lowerDiscCutoffRectanglePoint node (s,0))
    simpa [lowerDiscCutoffRectanglePoint] using hBottom s
  obtain ⟨hLeft,hRight,hTop⟩ := lowerDiscCutoffRectangleCoordinate_outer node hε
  have h₀ (s : ChordInterval) : (d.closedMap.comp A) (s,0) ∈ L a := by
    let p := lowerDiscCutoffRectanglePoint node (s,0)
    have ht : p.2 = 0 := by norm_num [p, lowerDiscCutoffRectanglePoint]
    have hp : p = (p.1, 0) := Prod.ext rfl ht
    change d (discCoordinate false node ε p) ∈ L a
    apply d.boundary
    apply mem_sphere_zero_iff_norm.mpr
    rw [hp]
    exact discCoordinate_attach_norm false node _ hε
  have h₁ (s : ChordInterval) : (d.closedMap.comp A) (s,1) ∈ L a := by
    change d (A (s,1)).val ∈ L a
    rw [hTop s]
    exact d.boundary (by simp)
  let A₂ : C(ChordInterval × ChordInterval, TopCat.disk.{0} 2) :=
    complexToStandardDisc.comp A
  let B₁ : C(ChordInterval × ChordInterval, TopCat.diskBoundary.{0} 2) :=
    sphereOneIsoCircleUnlifted.inv.hom.comp B
  let p : TopCat.diskBoundary.{0} 2 := sphereOneIsoCircleUnlifted.inv (1 : Circle)
  have hBot (s : ChordInterval) : A₂ (s,0) = TopCat.diskBoundaryInclusion 2 (B₁ (s,0)) := by
    have H := congrArg (fun f : C(discBoundary, TopCat.disk 2) ↦ f (B (s,0)))
      complexToStandardBoundary_inclusion
    change TopCat.diskBoundaryInclusion 2 (B₁ (s,0)) =
      complexToStandardDisc (boundaryInclusion (B (s,0))) at H
    rw [H]
    exact congrArg complexToStandardDisc (Subtype.ext (hB s).symm)
  have hTop' (s : ChordInterval) : A₂ (s,1) = TopCat.diskBoundaryInclusion 2 p := by
    have H := congrArg (fun f : C(discBoundary, TopCat.disk 2) ↦ f 1)
      complexToStandardBoundary_inclusion
    change TopCat.diskBoundaryInclusion 2 p = complexToStandardDisc (boundaryInclusion 1) at H
    rw [H]
    exact congrArg complexToStandardDisc (Subtype.ext (hTop s))
  have hAEnds (t : ChordInterval) : A₂ (0,t) = A₂ (1,t) :=
    congrArg complexToStandardDisc (Subtype.ext ((hLeft t).trans (hRight t).symm))
  have hBEnds (t : ChordInterval) : B₁ (0,t) = B₁ (1,t) :=
    congrArg (fun w : Circle ↦ sphereOneIsoCircleUnlifted.inv w)
      ((hSides t).1.trans (hSides t).2.symm)
  have hBTop (s : ChordInterval) : B₁ (s,1) = sourceBoundaryLoop s :=
    congrArg (fun w : Circle ↦ sphereOneIsoCircleUnlifted.inv w) (hLoop s)
  have hRead : (TopPair.Hom.fst d.pairMap).hom.comp A₂ = d.closedMap.comp A := by
    ext z
    change d (diskComplexParameter (diskPoint (A z).val (A z).property)) = d (A z).val
    rw [diskComplexParameter_diskPoint]
  have hLift₀ (s : ChordInterval) : (TopPair.Hom.fst d.pairMap) (A₂ (s,0)) ∈ L a := by
    change ((TopPair.Hom.fst d.pairMap).hom.comp A₂) (s,0) ∈ L a
    rw [hRead]
    exact h₀ s
  have hLift₁ (s : ChordInterval) : (TopPair.Hom.fst d.pairMap) (A₂ (s,1)) ∈ L a := by
    change ((TopPair.Hom.fst d.pairMap).hom.comp A₂) (s,1) ∈ L a
    rw [hRead]
    exact h₁ s
  have hClass : signedSquareClass L a a ((TopPair.Hom.fst d.pairMap).hom.comp A₂) hLift₀ hLift₁ =
      PolygonClass.disc (X := TopCat.of M) L a d.relClass :=
    signedSquareClass_of_oriented_disc_rectangle L a d.pairMap A₂ B₁ p
      hBot hTop' hAEnds hBEnds hBTop hLift₀ hLift₁
  have hCongr (f g : C(ChordInterval × ChordInterval, M)) (e : f = g)
      (hf₀ : ∀ s, f (s,0) ∈ L a) (hf₁ : ∀ s, f (s,1) ∈ L a)
      (hg₀ : ∀ s, g (s,0) ∈ L a) (hg₁ : ∀ s, g (s,1) ∈ L a) :
      signedSquareClass L a a f hf₀ hf₁ = signedSquareClass L a a g hg₀ hg₁ := by
    subst g
    rfl
  exact ⟨h₀,h₁,(hCongr _ _ hRead hLift₀ hLift₁ h₀ h₁).symm.trans hClass⟩

end JainFirst.NativeDiscFacePreglue

/-- info: 'JainFirst.NativeDiscFacePreglue.lowerDiscCutoffRectanglePoint_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeDiscFacePreglue.lowerDiscCutoffRectanglePoint_geometry

/-- info: 'JainFirst.NativeDiscFacePreglue.lowerDiscCutoffRectangle_signedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeDiscFacePreglue.lowerDiscCutoffRectangle_signedClass
