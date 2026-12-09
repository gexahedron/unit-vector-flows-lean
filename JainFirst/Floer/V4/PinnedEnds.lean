module

public import JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Strip
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Chordwise Sobolev weights

The weight and its gap bound are chosen once per actual chord, before choosing any polygon
or configuration. A gap is a quantitative estimate for the first variation of the actual
Hamiltonian chord equation, read in a fixed tangent trivialization. It is not a free
number called a spectral gap. Existence of these estimates remains an explicit analytic
obligation. The norm comparisons in `PinnedRegularity` use these same trivializations.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- Numerical and chart choices only. All gap and weight claims are separate predicates. -/
structure EndWeightData where
  /-- A fixed tangent chart covering each chord and its sufficiently long polygon ends. -/
  center : ∀ X Y, D.Generators X Y → M
  /-- The positive exponential growth rate in the Sobolev norm. -/
  weight : ∀ X Y, D.Generators X Y → ℝ
  /-- A certified lower bound for the absolute asymptotic operator, not its optimal value. -/
  gap : ∀ X Y, D.Generators X Y → ℝ

/-- Read a tangent vector in the fixed chord chart. -/
def endTangentRead (c : M) (x : M) (v : TangentSpace I x) : E :=
  ((trivializationAt E (TangentSpace I) c) (Bundle.TotalSpace.mk' E x v)).2

/-- The velocity of an actual variation of a chord, in its fixed tangent chart. -/
def chordVariation (c : M) (f : ℝ → ℝ → M) (t : ℝ) : E :=
  endTangentRead (I := I) c (f 0 t) (mfderiv 𝓘(ℝ) I (fun r ↦ f r t) 0 1)

/-- First variation of the stationary strip equation in the fixed chord chart.
Reading the tangent vector precedes differentiation, so moving fibres are not identified
by their underlying Lean type. -/
def chordAsymptoticVariation {X Y : O} (c : M) (f : ℝ → ℝ → M) (t : ℝ) : E :=
  deriv (fun r ↦ endTangentRead (I := I) c (f r t)
    ((D.pairData X Y).complexStructure.tangentEndomorphism (t, f r t)
      (mfderiv 𝓘(ℝ) I (f r) t 1 -
        form.hamiltonianVectorField (fun y ↦ (D.pairData X Y).hamiltonian (t, y))
          (f r t)))) 0

/-- A gap bound for the actual chord operator, tested on every smooth admissible variation.
This lower bound rules out all asymptotic eigenvalues of absolute value below `γ`.
The boundary conditions are imposed on the actual Lagrangians, not free endpoint planes. -/
def ChordSpectralGap {X Y : O} (g : D.Generators X Y) (c : M) (γ : ℝ) : Prop :=
  0 < γ ∧
  (∀ t : ChordInterval,
    g.val t ∈ (trivializationAt E (TangentSpace I) c).baseSet) ∧
  ∀ f : ℝ → ℝ → M,
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (Ioo (-1) 1 ×ˢ Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, f 0 t = g.val (chordParameter t)) →
    (∀ r ∈ Ioo (-1 : ℝ) 1, f r 0 ∈ L X ∧ f r 1 ∈ L Y) →
    (∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      f r t ∈ (trivializationAt E (TangentSpace I) c).baseSet) →
    MemLp (chordVariation (I := I) c f) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    MemLp (chordAsymptoticVariation D (X := X) (Y := Y) c f) 2
      (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ENNReal.ofReal γ * eLpNorm (chordVariation (I := I) c f) 2
      (volume.restrict (Icc (0 : ℝ) 1)) ≤
      eLpNorm (chordAsymptoticVariation D (X := X) (Y := Y) c f) 2
        (volume.restrict (Icc (0 : ℝ) 1))

/-- One positive weight strictly below a proved gap bound at every actual chord. -/
def AdmissibleEndWeights (P : EndWeightData D) : Prop :=
  ∀ X Y (g : D.Generators X Y),
    0 < P.weight X Y g ∧ P.weight X Y g < P.gap X Y g ∧
      ChordSpectralGap D g (P.center X Y g) (P.gap X Y g)

/-- The norm grows at both ends: `exp (δ |s|)`, with no per-configuration sign choice. -/
def sobolevEndMultiplier (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (δ * |p.1|)

/-- The norm multiplier is strictly positive at both the input and output ends. -/
theorem sobolevEndMultiplier_pos (δ : ℝ) (p : ℝ × ℝ) :
    0 < sobolevEndMultiplier δ p := Real.exp_pos _

/-- The output end and the input ends use their actual chordwise choices. -/
def endChoice {n : ℕ} {X : Fin (n + 1) → O}
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    {α : Sort*} (a : ∀ X Y, D.Generators X Y → α) : Fin (n + 1) → α :=
  Fin.cases (a _ _ z) (fun i ↦ a _ _ (x i))

end JainFirst.Floer.V4
