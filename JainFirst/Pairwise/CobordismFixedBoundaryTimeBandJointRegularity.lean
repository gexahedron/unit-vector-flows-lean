module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeBandHilbertFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointFromRegion

/-! The time-collar family supplies actual smooth joint sections
in the originally weighted Fredholm charts. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift
open JainFirst.Native.Slice.Block.F3
open JainFirst.Analysis
open NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.UREG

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


local notation "ν" => (volume.restrict openStrip : Measure (ℝ × ℝ))
local instance crossIncomingTimeBandFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Each reference strip in an original Fredholm chart has its actual
joint weighted section for one common time-band family. -/
theorem exists_cobordismFixedBoundary_crossIncoming_oneTimeBandJointFamily
    {R C B a b : ℝ} (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hB : 3*(8 * R * horizontalTraceRotation.im)/4 ≤ B)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (P' : Set (Pair × N)) (rest : Set N)
    (form : SmoothTwoForm IM M) (hform : form.IsNondegenerate)
    (i : SmoothEmbedding IM 𝓘(ℝ, W) ∞ M W) (normalize : W → M)
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ M) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ M)
    {U : Set W} (hU : IsOpen U)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, W) IM ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData form) (hZero : ∀ t y, base.hamiltonian (t,y) = 0)
    (F : Finset ℝ)
    (hL₀ : ∀ x ∈ cobordismFixedBoundaryLower τ P', |x.1.1.im| ≤ B ∧
      (C < |x.1.1.re| → x.1.1.im ∈ F))
    (hL₁ : ∀ x ∈ cobordismFixedBoundaryUpper hR rest, |x.1.1.im| ≤ B ∧
      (C < |x.1.1.re| → x.1.1.im ∈ F))
    (hChord : ∀ x ∈ cobordismFixedBoundaryLower τ P' ∩ cobordismFixedBoundaryUpper hR rest,
      x.1.1 ∈ NativeFloerConfinement.window C B)
    (hSplit : let proj := cobordismFixedBoundary_planarProjection (N := N) (I := I)
      ∀ (t : ℝ) (x : M), (proj x).im = τ (proj x).re ∨ C ≤ |(proj x).re| ∨ B < |(proj x).im| →
        ∀ v : TangentSpace IM x,
          mvfderiv IM proj x (base.complexStructure.tangentEndomorphism (t,x) v) =
            Complex.I * mvfderiv IM proj x v) :
    let O := cobordismFixedBoundary_timeBandWindow (N := N) C R a b τ
    ∃ (family : Λ → StripData form),
      (∀ f, (family f).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun f ↦ (family f).complexStructure) ∧
      (∀ f q, (f = 0 ∨ q ∉ O) →
        (family f).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      (∀ f q, q.1 ∉ Icc a b →
        (family f).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      ∀ f {input output : HamiltonianChord (family f) (cobordismFixedBoundaryLower τ P')
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family f) input output),
        ((input.val chordStart).1.1.im = 0 ∧
           (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
         (output.val chordStart).1.1.im = 0 ∧
           (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
        ∀ {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ EM}
          {F : CobordismFixedBoundaryAmbientFrame i u.map}
          {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
          (chart : CobordismFixedBoundarySpatialSectionData (family f) T δ planes),
          chart.linearization.IsFredholm →
          ∀ {margin : ℝ}, 0 < margin →
          ∃ (P₀ : Λ → StripLp (E := EM) 4) (L : Λ →L[ℝ] StripLp (E := EM) 4),
            P₀ f = chart.sectionMap 0 ∧
            Nonempty (CobordismFixedBoundaryNormedJointSection u chart family f P₀ L (closure O) margin) ∧
            Surjective (chart.linearization.coprod L) := by
  obtain ⟨C₀,D,χ,r,family,hr,hχ,hD,hOC,hTime,hActive,hC₀,hBase,hHam,hSmooth,hEq,hFrozen,hVisit⟩ :=
    exists_cobordismFixedBoundary_crossIncoming_oneTimeBandFamily hR hC ha hab hb hB τ hτ P' rest
      form hform i normalize hU i.contMDiff hiClosed hN hdom hleft base hZero F hL₀ hL₁ hChord hSplit
  refine ⟨family,hHam,hSmooth,hFrozen,?_,?_⟩
  · intro f q hq
    exact hFrozen f q (Or.inr (fun h ↦ hq (hTime (subset_closure h))))
  intro f input output u hEnds δ planes frame T chart hFred margin hMargin
  obtain ⟨hEnd,hHit⟩ := hVisit f u hEnds
  have hZero' (t : ℝ) (y : M) : (family f).hamiltonian (t,y) = 0 := by
    rw [hHam f]
    exact hZero t y
  have hUnequal : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1 := by
    intro he
    have hh := congrArg Complex.im he
    change (input.val chordStart).1.1.im = (output.val chordStart).1.1.im at hh
    have hZ : 0 < 8 * R * horizontalTraceRotation.im :=
      mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
    rcases hEnds with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> rw [h₀,h₁] at hh <;> linarith
  have hu := cobordismFixedBoundary_crossFibre_nonstationary hR τ P' rest (family f) hZero' u hUnequal
  exact exists_cobordismFixedBoundary_hilbertJointSection_of_activeRegion u chart
    hform hZero' base normalize hU hN hdom hleft C₀ hC₀ hBase D χ hχ hr family f
    (fun g ↦ (hHam g).trans (hHam f).symm) hSmooth hEq rfl hOC hActive hD
    (fun g q hq ↦ hFrozen g q (Or.inr hq)) hEnd hFred hu hHit hMargin

end JainFirst.Pairwise
