module

public import JainFirst.NativeInterface.Data

/-!
# Consistency across plumbing charts

The older component-limit condition is retained. Seidel (9i) additionally requires exact
agreement on thin regions and smooth extension over zero gluing parameters. `SewingPatch`
contains coordinate data only. The chosen collection must be realized by the actual
stable-disc plumbing atlas; its construction and coverage are separate open obligations.
Taking an empty collection does not discharge that obligation.

Equality on the entire glued surface is deliberately absent: see Seidel Remark 9.6.
Free boundary nodes use the native forgotten-node data, without adding chord punctures.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface

/-- Local coordinates consist of nonnegative gluing parameters and component parameters. -/
abbrev SewingParameters (q b : ℕ) := (Fin q → ℝ) × (Fin b → ℝ)

/-- Plumbing coordinate data for one component patch in an arbitrary finite tree. -/
structure SewingPatch (O : Type) (q b n m : ℕ) where
  /-- Labels on the smoothed parent. -/
  parentLabels : Fin (n + 1) → O
  /-- Labels on the component at the nodal stratum. -/
  componentLabels : Fin (m + 1) → O
  /-- Parent conformal domain for positive gluing parameters. -/
  parentDomain : SewingParameters q b → Domain n
  /-- Component conformal domain, including its variation along the stratum. -/
  componentDomain : SewingParameters q b → Domain m
  /-- The local total-space coordinate region, including zero gluing parameters. -/
  region : Set (SewingParameters q b × ℂ)
  /-- The actual finite and infinite thin strips in these coordinates. -/
  thin : Set (SewingParameters q b × ℂ)
  /-- Component-chart inclusion in the smoothed surface, defined off the nodal stratum. -/
  embed : SewingParameters q b → ℂ → ℂ

/-- Positive gluing parameters describe smooth fibres. -/
def SewingPositive {q b : ℕ} (p : SewingParameters q b) : Prop := ∀ e, 0 < p.1 e

/-- The deepest stratum in a plumbing chart has all its gluing parameters zero. -/
def SewingNodal {q b : ℕ} (p : SewingParameters q b) : Prop := ∀ e, p.1 e = 0

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Pullback of the parent's Hamiltonian form to a component plumbing chart. -/
def sewingPullback (D : Geometry (form := form) L) {q b n m : ℕ}
    (C : SewingPatch O q b n m) (p : SewingParameters q b) (z v : ℂ) (x : M) : ℝ :=
  oneForm (D.polygonData n C.parentLabels (C.parentDomain p)) (C.embed p z)
    (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z v) x

/-- Exact thin agreement and smooth nodal extension, expressed in actual local charts.
Both coefficients and the tangent-bundle-valued structure must extend. -/
def SewingCompatible (D : Geometry (form := form) L) {q b n m : ℕ}
    (C : SewingPatch O q b n m) : Prop :=
  ∃ (A B : (SewingParameters q b × ℂ) → M → ℝ)
    (J : (SewingParameters q b × ℂ) → SmoothAlmostComplexStructure I M),
    ContMDiffOn ((𝓘(ℝ, SewingParameters q b × ℂ)).prod I) 𝓘(ℝ) ∞
      (fun p ↦ A p.1 p.2) (C.region ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, SewingParameters q b × ℂ)).prod I) 𝓘(ℝ) ∞
      (fun p ↦ B p.1 p.2) (C.region ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, SewingParameters q b × ℂ)).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((J p.1).toEndomorphism p.2)) (C.region ×ˢ univ) ∧
    (∀ p z, (p, z) ∈ C.region → SewingPositive p →
      (∀ x, A (p, z) x = sewingPullback D C p z 1 x ∧
        B (p, z) x = sewingPullback D C p z Complex.I x) ∧
      J (p, z) = (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure
        (C.embed p z)) ∧
    (∀ p z, (p, z) ∈ C.region → SewingNodal p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ x, A (p, z) x = Q.hamiltonianReal z x ∧
        B (p, z) x = Q.hamiltonianImag z x) ∧ J (p, z) = Q.complexStructure z) ∧
    ∀ p z, (p, z) ∈ C.thin → SewingPositive p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ v x, sewingPullback D C p z v x = oneForm Q z v x) ∧
      (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure
        (C.embed p z) = Q.complexStructure z

/-- Coherence for one fixed plumbing atlas, together with the established component
and forgotten-node conditions. Atlas realization and coverage must also be discharged. -/
def Coherent (D : Geometry (form := form) L)
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (J : O → SmoothAlmostComplexStructure I M) : Prop :=
  MatchesEnds D ∧ ZeroBoundaryForm D ∧ BoundaryStructures D J ∧
    Floer.V2.PositiveAutEquivariance D ∧
    SmoothDomainDependence D ∧ Floer.V4.SeidelConsistency D ∧
    Floer.V3.BoundaryNodeConsistency D (Floer.V4.boundaryNodeData D) ∧
    ∀ q b n m C, C ∈ atlas q b n m → SewingCompatible D C

/-- Existence target for the coherent-data card, relative to the declared actual atlas.
This is a proposition to prove, not a theorem or a field in a theory package. -/
def CoherentDataAcceptance (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (J : O → SmoothAlmostComplexStructure I M)
    (pair : O → O → PairData (form := form)) : Prop :=
  ∃ D : Geometry (form := form) L, D.pairData = pair ∧ Coherent D atlas J

/-- End conditions are an explicit conjunct of every frozen coherent system. -/
theorem Coherent.matchesEnds {D : Geometry (form := form) L}
    {atlas : ∀ q b n m, Set (SewingPatch O q b n m)}
    {J : O → SmoothAlmostComplexStructure I M} (h : Coherent D atlas J) : MatchesEnds D :=
  h.1

end JainFirst.NativeInterface
