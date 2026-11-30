module

public import JainFirst.NativeInterface.V2.FamilyAnalysis
public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Floer.GraphWeights

/-!
# Actual decorated counts

The count carrier is the index-zero part of the *entire* native parameter/map quotient.
The index function is accepted only when `FamilyAnalyticAcceptance` identifies it with
the actual completed derivative. Finite counts retain the full integral class and use
one common brane evaluation. Operator realization is equality of every matrix element
with those actual counts, including the operators used in the generation diagram.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

/-- The actual modulus and ordered additional outer punctures of the annular slice. -/
abbrev AnnulusParameters (n : ℕ) :=
  {p : ℝ × (Fin n → ℝ) // 1 < p.1 ∧ StrictMono p.2 ∧
    ∀ i, 0 < p.2 i ∧ p.2 i < 2 * Real.pi}

/-- The stabilized unit has no residual domain parameter after normalization. -/
abbrev UnitParameters := Unit

/-- The two unit homotopies have one genuine degeneration parameter. -/
abbrev UnitHomotopyParameters := ↥(Ioo (0 : ℝ) 1)

variable {E H M O A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} [TopologicalSpace A]

/-- Data of one class-refined native count problem; no analytic assertion is a field. -/
structure CountProblem where
  /-- Actual domain-dependent equations. -/
  problem : A → SurfaceProblem (I := I) (M := M) (O := O)
  /-- Class map, required below to come from actual expanded fundamental chains. -/
  classOf : ∀ a, SurfaceModuli (form := form) (L := L) (problem a) → RelativeClass L
  /-- Actual family topology, pinned below to full geometric convergence. -/
  topology : TopologicalSpace (FamilyPoint (form := form) (L := L) problem)
  /-- Integer index, pinned below to the actual family derivative. -/
  index : FamilyPoint (form := form) (L := L) problem → ℤ

attribute [instance] CountProblem.topology

/-- The whole actual rigid count carrier. -/
abbrev CountProblem.Rigid (C : CountProblem (form := form) (L := L) (A := A)) :=
  {u : FamilyPoint C.problem // C.index u = 0}

/-- The whole actual one-dimensional carrier. -/
abbrev CountProblem.OneDimensional (C : CountProblem (form := form) (L := L) (A := A)) :=
  {u : FamilyPoint C.problem // C.index u = 1}

/-- End-gap realization uses the actual native chords and the previously fixed pair gaps. -/
def CountProblem.EndGaps
    (C : CountProblem (form := form) (L := L) (A := A))
    (D : Geometry (form := form) L) (gap : ∀ a b, D.Generators a b → ℝ)
    (δ : ℝ) : Prop :=
  ∀ a, ∃ g : Fin (C.problem a).endCount → ℝ,
    (∀ i, ∃ chord : D.Generators ((C.problem a).lowerLabel i)
      ((C.problem a).upperLabel i), chord.val = (C.problem a).ends i ∧
        g i = gap _ _ chord) ∧ SurfaceDecayAcceptance (form := form) (L := L) (C.problem a) δ g

/-- All realization, finite-count, Sobolev, trace, derivative and topology requirements.
The source parameter dimension is the actual dimension of the marked/annular domain. -/
def CountProblem.Accepted
    (C : CountProblem (form := form) (L := L) (A := A))
    (D : Geometry (form := form) L) (branes : O → BraneData I M)
    (gap : ∀ a b, D.Generators a b → ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (parameters : ℕ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧
  FamilyAnalyticAcceptance C.problem C.classOf branes p δ parameters C.index ∧
    (∀ a, SurfaceClassRealization (form := form) (L := L) (C.problem a) (C.classOf a) ∧
      SurfaceEndRealization D (C.problem a)) ∧ C.EndGaps D gap δ ∧ Finite C.Rigid

variable {k : Type} [Field k] [CharP k 2]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  (β : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L a))
    (ModuleCat.of ℤ (Additive kˣ)) χ)

/-- Actual weighted count; no support class is discarded before coefficient evaluation. -/
def CountProblem.count (C : CountProblem (form := form) (L := L) (A := A)) [Finite C.Rigid] :
    k :=
  letI := Fintype.ofFinite C.Rigid
  ∑ u : C.Rigid, (twistedWeight L β (C.classOf u.val.1 u.val.2) : k)

/-- A claimed geometric operator must have the actual count at every matrix element.
The bases and maps are the very same objects later used in the comparison diagram. -/
def OperatorCountRealization {S T B₀ B₁ : Type}
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    (sourceBasis : Module.Basis B₀ k S) (targetBasis : Module.Basis B₁ k T)
    (f : S →ₗ[k] T) (C : B₀ → B₁ → CountProblem (form := form) (L := L) (A := A))
    (finiteCounts : ∀ i j, Finite (C i j).Rigid) : Prop :=
  letI := finiteCounts
  ∀ i j, (targetBasis.repr (f (sourceBasis i))) j = (C i j).count β

end JainFirst.NativeInterface.V2
