module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingHilbertFamily

/-! The same cross-incoming construction retains the full support and
Cayley base certificates needed by the universal derivative. -/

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

/-- Cross-incoming strips of all indices meet the active cutoff of one
actual family, provided the base splits on the lower graph and the
nonplanar target is compact. Complete original input/output graphs have
an open freezing neighborhood, and both time-boundary values and the
whole lower graph are exactly fixed. No conclusion for the same-incoming
sector is asserted. -/
theorem exists_cobordismFixedBoundary_crossIncoming_certifiedHilbertFamily
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (P' : Set (Pair × N)) (rest : Set N)
    (form : SmoothTwoForm IM M) (hform : form.IsNondegenerate)
    (i : M → W) (normalize : W → M)
    {U : Set W} (hU : IsOpen U) (hi : ContMDiff IM 𝓘(ℝ, W) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, W) IM ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData form) (hZero : ∀ t y, base.hamiltonian (t,y) = 0)
    (hSplit : let proj := cobordismFixedBoundary_planarProjection (N := N) (I := I)
      ∀ (t : ℝ) (y : M), (proj y).im = τ (proj y).re → ∀ v : TangentSpace IM y,
        mvfderiv IM proj y (base.complexStructure.tangentEndomorphism (t,y) v) =
          Complex.I * mvfderiv IM proj y v) :
    let J := base.complexStructure.freezeSmooth 0
    ∃ (C r : ℝ) (C₀ : ∀ q : Time, EndAt q.2)
      (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (family : Λ → StripData form),
      0 < C ∧ 0 < r ∧
      (∀ q : Time, (C₀ q).toLinearMap ∈
        (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
      (∀ q : Time, base.complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show EMOp from J.toEndomorphism q.2) (C₀ q)) ∧
      (∀ q : Time, χ (q.1,i q.2) ≠ 0 ↔
        q ∈ cobordismFixedBoundary_innerFreeWindow C R τ) ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ interior (D : Set (ℝ × W)) ∧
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
      (∀ a q, (a = 0 ∨ q ∉ cobordismFixedBoundary_innerFreeWindow C R τ) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      ∀ a
        {input output : HamiltonianChord (family a) (cobordismFixedBoundaryLower τ P')
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family a) input output),
        ((input.val chordStart).1.1.im = 0 ∧
           (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
         (output.val chordStart).1.1.im = 0 ∧
           (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
        (∀ (out : Bool) (t : ChordInterval), ((t : ℝ), (if out then output else input).val t) ∉
          closure (cobordismFixedBoundary_innerFreeWindow C R τ)) ∧
        ∃ z ∈ openStrip, (z.2,stripMap u.map z) ∈
          cobordismFixedBoundary_innerFreeWindow C R τ := by
  obtain ⟨C,hC,hVisit⟩ := exists_cobordismFixedBoundary_crossIncoming_innerFreeWindow
    (N := N) (I := I) hR hsmall
  let O := cobordismFixedBoundary_innerFreeWindow (N := N) C R τ
  have hO : IsOpen O := isOpen_cobordismFixedBoundary_innerFreeWindow C R hτ
  have hOC : IsCompact (closure O) := isCompact_closure_cobordismFixedBoundary_innerFreeWindow τ
  obtain ⟨C₀,D,χ,_,r,family,hC₀,hBase,hχ,_,hActive,hD,_,hr,hHam,hSmooth,hEq,hF⟩ :=
    exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion form hform i normalize
      hU hi hiClosed hN hdom hleft base hO hOC
  refine ⟨C,r,C₀,D,χ,family,hC,hr,hC₀,hBase,hActive,hχ,hD,hHam,hSmooth,hEq,hF,?_⟩
  intro a input output u hEnds
  have hZero' : ∀ t y, (family a).hamiltonian (t,y) = 0 := by
    intro t y
    rw [hHam a]
    exact hZero t y
  let proj := cobordismFixedBoundary_planarProjection (N := N) (I := I)
  have hSplit' (t : ℝ) (y : M) (hy : (proj y).im = τ (proj y).re)
      (v : TangentSpace IM y) :
      mvfderiv IM proj y ((family a).complexStructure.tangentEndomorphism (t,y) v) =
        Complex.I * mvfderiv IM proj y v := by
    have hn : (t,y) ∉ O := fun h ↦ h.2.2 hy
    rw [hF a (t,y) (Or.inr hn)]
    exact hSplit t y hy v
  obtain ⟨hEnd, z, hz, hzO⟩ := hVisit τ P' rest (family a) u hZero' hSplit' hEnds
  exact ⟨hEnd, z, hz, hzO⟩

end JainFirst.Pairwise
