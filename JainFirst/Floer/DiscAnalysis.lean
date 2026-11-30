module

public import JainFirst.Floer.Disc
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Analytic statements for minimal discs

Smooth convergence of almost complex structures is tested on compact subsets
of the extended tangent charts. At the first positive area the compactness
statement can use a single disc as the limit, since the energy bounds exclude
all other nonconstant components.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Convergence of the target structures in all chart derivatives on compact subsets. -/
def StructuresConverge (J : ℕ → SmoothAlmostComplexStructure I M)
    (J₀ : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ (x : M) (s : Set E), IsCompact s → s ⊆ (extChartAt I x).target →
    ∀ k : ℕ, TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k ((J m).inChart x) (extChartAt I x).target)
      (iteratedFDerivWithin ℝ k (J₀.inChart x) (extChartAt I x).target) atTop s

/-- Convergence of a sequence of discs to an unbubbled disc. It includes convergence up
to the boundary after holomorphic source reparametrization. -/
def DiscConvergesWithoutBubbles {L : Set M} (u : ℕ → Disc I L) (v : Disc I L) : Prop :=
  ∃ f : ℕ → DiscAutomorphism,
    TendstoUniformlyOn (fun m ↦ u m ∘ (f m).toFun) v atTop closedDisc ∧
    ∀ (x : M) (s : Set ℂ), IsCompact s → s ⊆ closedDisc ∩ v ⁻¹' (extChartAt I x).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ u m ∘ (f m).toFun) closedDisc)
        (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v) closedDisc) atTop s

/-- A holomorphic sphere in the affine Riemann-sphere coordinate, smooth at infinity. -/
def HolomorphicSphere (J : SmoothAlmostComplexStructure I M) :=
  {u : OnePoint ℂ → M // ContMDiff 𝓘(ℝ, ℂ) I ∞ u ∧
    ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ u (w : OnePoint ℂ)) z Complex.I =
      J (u (z : OnePoint ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ u (w : OnePoint ℂ)) z (1 : ℂ))}

/-- The area of a sphere is the integral over its affine coordinate. -/
def HolomorphicSphere.area {J : SmoothAlmostComplexStructure I M}
    (form : SmoothTwoForm I M) (u : HolomorphicSphere J) : ℝ :=
  ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) univ z

variable [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- The uniform energy gap used in §4.1, for compatible structures in a converging sequence.
This is the boundary version of the energy quantization in McDuff–Salamon, §4.3,
using the Lagrangian boundary estimates of §4.1 and the first-exit argument. -/
def UniformDiscEnergyGap (_hL : hform.IsLagrangianEmbedding I' j) : Prop :=
  ∀ (J : ℕ → SmoothAlmostComplexStructure I M) (J₀ : SmoothAlmostComplexStructure I M),
    (∀ m, form.Compatible (J m)) → form.Compatible J₀ → StructuresConverge J J₀ →
      ∃ ε > 0, ∀ m (u : HolomorphicDisc I (range j) (J m)),
        u.val.Nonconstant → ε ≤ u.val.area form

/-- The minimal-area simplicity implication used in §4.1. Lazzarini, *Relative frames on
J-holomorphic curves*, Theorem A, decomposes a disc into simple components. The strict
sphere bound excludes a sphere component and minimality forces a single disc of multiplicity one. -/
def MinimalDiscSimplicity (_hL : hform.IsLagrangianEmbedding I' j) : Prop :=
  ∀ (J : SmoothAlmostComplexStructure I M) (A : ℝ), form.Compatible J → 0 < A →
    (∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → A ≤ u.val.area form) →
    (∀ u : HolomorphicSphere J, (∃ x y, u.val x ≠ u.val y) → A < u.area form) →
    ∀ u : HolomorphicDisc I (range j) J, u.val.area form = A → u.val.Simple

/-- The single-component Gromov compactness input in §4.1, the area-threshold case of
Lagrangian Gromov compactness in Biran–Cornea, *Quantum structures for Lagrangian
submanifolds*, §3.3. The class is preserved on the extracted subsequence. -/
def MinimalDiscCompactness (_hL : hform.IsLagrangianEmbedding I' j) : Prop :=
  ∀ (J : ℕ → SmoothAlmostComplexStructure I M) (J₀ : SmoothAlmostComplexStructure I M) (A : ℝ),
    (∀ m, form.Compatible (J m)) → form.Compatible J₀ → StructuresConverge J J₀ → 0 < A →
    (∀ v : HolomorphicDisc I (range j) J₀, v.val.Nonconstant → A ≤ v.val.area form) →
    (∀ v : HolomorphicSphere J₀, (∃ x y, v.val x ≠ v.val y) → A < v.area form) →
    ∀ u : (m : ℕ) → HolomorphicDisc I (range j) (J m),
      (∀ m, (u m).val.area form = A) →
      ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc I (range j) J₀), StrictMono σ ∧
        v.val.area form = A ∧ DiscConvergesWithoutBubbles (fun m ↦ (u (σ m)).val) v.val ∧
        (∀ᶠ m in atTop, (u (σ m)).val.relClass = v.val.relClass)

end JainFirst.Floer
