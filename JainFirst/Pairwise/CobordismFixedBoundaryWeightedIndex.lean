module

public import JainFirst.Pairwise.CobordismFixedBoundaryWeightedKernel
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Consequence for the cross-block strip exclusion

Once the actual completed derivative is regular and Fredholm, its
nonzero physical translation direction makes Fredholm index zero
impossible. The maintained nonlinear section and its genuine computed
derivative are used throughout; regularity is not assumed to be proved
by the geometric chart construction.
-/

@[expose] public noncomputable section

open Function Manifold Metric Module Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- Actual index positivity from the physical translation, with only the
true tail estimate and the surjectivity/Fredholm properties of the computed
native derivative as extra hypotheses. -/
theorem cobordismFixedBoundary_actualWeightedIndex_pos
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hn : u.Nonstationary)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁))
    {rate R B : ℝ} (hRate : δ < rate)
    (hDec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z dt)‖ ≤
        B * Real.exp (-(rate * |z.1|)))
    (hFred : C.linearization.IsFredholm) (hOnto : Surjective C.linearization) :
    0 < (fderiv ℝ C.sectionMap 0).index := by
  obtain ⟨orbit, _, _, hNonzero, _, hKer⟩ := exists_cobordismFixedBoundary_actualWeightedTranslationKernel
    u hZero hn F h₀ h₁ C hRate hDec
  let v : C.linearization.ker := ⟨orbit, hKer⟩
  have hv : v ≠ 0 := fun h ↦ hNonzero (congrArg Subtype.val h)
  let _ : FiniteDimensional ℝ C.linearization.ker := hFred.finite_ker
  have hk : 0 < finrank ℝ C.linearization.ker :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := C.linearization.ker)).2 ⟨v, hv⟩
  rw [C.section_hasFDerivAt_zero.fderiv, ContinuousLinearMap.index_of_surjective _ hOnto]
  exact_mod_cast hk

end JainFirst.Pairwise
