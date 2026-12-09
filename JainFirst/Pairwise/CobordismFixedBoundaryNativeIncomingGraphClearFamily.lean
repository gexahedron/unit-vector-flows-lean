module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingHilbertFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryUpperGraphClearWindow

/-! One compatible family in the native graph-clear window. Its boundary
values are exact, and the complete lower graph and chords have open frozen
neighborhoods. Its support is allowed to accumulate at upper time. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift
open JainFirst.Native.Slice.Block.F3
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [CompactSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "Time" => ℝ × M
local notation "Λ" => HilbertParameters
local notation "EM" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × E)
local notation "EMOp" => (EM →L[ℝ] EM)
local notation "EndAt" x:max => TangentSpace IM x →L[ℝ] TangentSpace IM x

/-- A single actual compatible perturbation family works in a fixed spatial
rectangle with an open neighborhood around the entire lower graph excluded.
The values at times zero and one are unchanged when (0 ≤ a); the topological
support is not asserted to stay away from upper time. -/
theorem exists_cobordismFixedBoundary_nativeIncoming_graphClearFamily
    {R : ℝ} (hR : 0 < R) (window : NativeCylindricalTestWindow hR)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < 1) (P' : Set (Pair × N)) (rest : Set N)
    (form : SmoothTwoForm IM M) (hform : form.IsNondegenerate)
    (i : M → W) (normalize : W → M)
    {U : Set W} (hU : IsOpen U) (hi : ContMDiff IM 𝓘(ℝ, W) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, W) IM ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData form) (hZero : ∀ t y, base.hamiltonian (t,y) = 0) :
    let O := cobordismFixedBoundary_upperGraphClearWindow N window.C window.B window.H a
    let J := base.complexStructure.freezeSmooth 0
    ∃ (r : ℝ) (C₀ : ∀ q : Time, EndAt q.2)
      (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (family : Λ → StripData form),
      IsCompact (closure O) ∧ 0 < r ∧
      (∀ q : Time, (C₀ q).toLinearMap ∈
        (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
      (∀ q : Time, base.complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show EMOp from J.toEndomorphism q.2) (C₀ q)) ∧
      (∀ q : Time, χ (q.1,i q.2) ≠ 0 ↔
        q ∈ O) ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ interior (D : Set (ℝ × W)) ∧
      (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a (q : Time),
        (fun Z : EndAt q.2 ↦
          Z.toLinearMap ∈ (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
          (show EMOp from (family a).complexStructure.tangentEndomorphism q) =
            compatibleCayleyFormula (V := EM) (show EMOp from J.toEndomorphism q.2)
              (show EMOp from Z))
          (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)) ∧
      (∀ a q, (a = 0 ∨ q ∉ O) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      (∀ k x, (family k).complexStructure.tangentEndomorphism (0,x) =
        base.complexStructure.tangentEndomorphism (0,x) ∧
        (family k).complexStructure.tangentEndomorphism (1,x) =
          base.complexStructure.tangentEndomorphism (1,x)) ∧
      (∀ q : Time, q.2.1.1.im = window.incomingProfile q.2.1.1.re → q ∉ closure O) ∧
      (∀ k (g : HamiltonianChord (family k) (cobordismFixedBoundaryLower window.incomingProfile P')
        (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval), ((t : ℝ),g.val t) ∉ closure O) ∧
      ∀ a
        {input output : HamiltonianChord (family a) (cobordismFixedBoundaryLower window.incomingProfile P')
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family a) input output),
        ((input.val chordStart).1.1.im = 0 ∧
           (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
         (output.val chordStart).1.1.im = 0 ∧
           (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
        (∀ (out : Bool) (t : ChordInterval), ((t : ℝ), (if out then output else input).val t) ∉
          closure (O)) ∧
        ∃ z ∈ openStrip, (z.2,stripMap u.map z) ∈
          O := by
  let O := cobordismFixedBoundary_upperGraphClearWindow N window.C window.B window.H a
  have hO : IsOpen O := isOpen_cobordismFixedBoundary_upperGraphClearWindow _ _ _ _
  have hOC : IsCompact (closure O) := isCompact_closure_cobordismFixedBoundary_upperGraphClearWindow _ _ _ _
  obtain ⟨C₀,D,χ,_,r,family,hC₀,hBase,hχ,_,hActive,hD,_,hr,hHam,hSmooth,hEq,hF⟩ :=
    exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion form hform i normalize
      hU hi hiClosed hN hdom hleft base hO hOC
  have hZero' (k : Λ) (t : ℝ) (y : M) : (family k).hamiltonian (t,y) = 0 := by
    rw [hHam k]
    exact hZero t y
  have hProtect (k : Λ) (g : HamiltonianChord (family k)
      (cobordismFixedBoundaryLower window.incomingProfile P') (cobordismFixedBoundaryUpper hR rest))
      (t : ChordInterval) : ((t : ℝ),g.val t) ∉ closure O :=
    cobordismFixedBoundary_nativeIncoming_clearWindow_protects_chord hR window P' rest
      (family k) (hZero' k) g a t
  refine ⟨r,C₀,D,χ,family,hOC,hr,hC₀,hBase,hActive,hχ,hD,hHam,hSmooth,hEq,hF,?_,?_,hProtect,?_⟩
  · intro k x
    have hz₀ : (0,x) ∉ O := by
      intro hx
      exact (not_lt_of_ge ha₀) (time_mem_of_mem_cobordismFixedBoundary_upperGraphClearWindow hx).1
    have hz₁ : (1,x) ∉ O := by
      intro hx
      exact (lt_irrefl _) (time_mem_of_mem_cobordismFixedBoundary_upperGraphClearWindow hx).2
    exact ⟨hF k (0,x) (Or.inr hz₀),hF k (1,x) (Or.inr hz₁)⟩
  · intro q hq
    apply cobordismFixedBoundary_upperGraphClearWindow_avoids_lower window.band_lt_H
      (σ := window.incomingProfile) _ hq
    intro x hx
    exact cylindricalTestProfile_right window.H (-window.C-2) (by linarith)
  · intro k input output u hEnds
    refine ⟨fun d t ↦ hProtect k (if d then output else input) t,?_⟩
    exact cobordismFixedBoundary_nativeIncoming_clearWindow_visits hR window P' rest
      (family k) u (hZero' k) hEnds ha

end JainFirst.Pairwise
