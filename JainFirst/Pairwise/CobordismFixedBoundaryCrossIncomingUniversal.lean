module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingCertifiedFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalFromRegion

/-! One cross-incoming family supplies the actual universal derivative at
each of its reference strips in an original Fredholm chart. -/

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
local instance crossIncomingFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Every cross-incoming strip in one family with an original Fredholm
chart has an onto combined state and parameter derivative there. The
conclusion does not assert surjectivity of the state derivative alone. -/
theorem exists_cobordismFixedBoundary_crossIncoming_oneUniversalFamily
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (P' : Set (Pair × N)) (rest : Set N)
    (form : SmoothTwoForm IM M) (hform : form.IsNondegenerate)
    (i : SmoothEmbedding IM 𝓘(ℝ, W) ∞ M W) (normalize : W → M)
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ M) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ M)
    {U : Set W} (hU : IsOpen U)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, W) IM ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData form) (hZero : ∀ t y, base.hamiltonian (t,y) = 0)
    (hSplit : let proj := cobordismFixedBoundary_planarProjection (N := N) (I := I)
      ∀ (t : ℝ) (y : M), (proj y).im = τ (proj y).re → ∀ v : TangentSpace IM y,
        mvfderiv IM proj y (base.complexStructure.tangentEndomorphism (t,y) v) =
          Complex.I * mvfderiv IM proj y v) :

    ∃ (C : ℝ) (family : Λ → StripData form),
      0 < C ∧ (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ cobordismFixedBoundary_innerFreeWindow C R τ) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      ∀ a
        {input output : HamiltonianChord (family a) (cobordismFixedBoundaryLower τ P')
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family a) input output),
        ((input.val chordStart).1.1.im = 0 ∧
           (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
         (output.val chordStart).1.1.im = 0 ∧
           (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
        ∀ {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ EM}
          {F : CobordismFixedBoundaryAmbientFrame i u.map}
          {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
          (chart : CobordismFixedBoundarySpatialSectionData (family a) T δ planes),
          chart.linearization.IsFredholm → u.Nonstationary →
          ∃ (P₀ : Λ → StripLp (E := EM) 4) (L : Λ →L[ℝ] StripLp (E := EM) 4),
            P₀ a = chart.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a ∧
            (∀ b, P₀ b =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
              (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (family b) u.map z)) ∧
            Surjective (chart.linearization.coprod L) := by
  obtain ⟨C,r,C₀,D,χ,family,hC,hr,hC₀,hBase,hActive,hχ,hD,hHam,hSmooth,hEq,hFrozen,hVisit⟩ :=
    exists_cobordismFixedBoundary_crossIncoming_certifiedHilbertFamily hR hsmall τ hτ P' rest
      form hform i normalize hU i.contMDiff hiClosed hN hdom hleft base hZero hSplit
  refine ⟨C,family,hC,hHam,hSmooth,hFrozen,?_⟩
  intro a input output u hEnds δ planes F T chart hFred hu
  obtain ⟨hEnd,hHit⟩ := hVisit a u hEnds
  have hZero' (t : ℝ) (y : M) : (family a).hamiltonian (t,y) = 0 := by
    rw [hHam a]
    exact hZero t y
  exact exists_cobordismFixedBoundary_hilbertUniversalSurjective_of_activeRegion u chart
    hform hZero' base normalize hU hN hdom hleft C₀ hC₀ hBase D χ hχ hr family a
    (fun b ↦ (hHam b).trans (hHam a).symm) hSmooth hEq rfl
    (isCompact_closure_cobordismFixedBoundary_innerFreeWindow τ) hActive hD
    (fun b q hq ↦ hFrozen b q (Or.inr hq)) hEnd hFred hu hHit

end JainFirst.Pairwise
