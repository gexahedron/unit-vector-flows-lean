module

public import JainFirst.Floer.PerturbationConditions
public import JainFirst.Floer.StripClass
public import JainFirst.Floer.V4.Coherence
public import JainFirst.Native.RegularityGhosts

/-!
# Frozen chord interface: geometric data and equation

This namespace uses the existing geometric carriers, without changing their equations,
end orientation or relative classes. Output ends are negative and input ends positive.
Pair data are `(H_t, J_t)`; polygon data are `(K, J)`. End compatibility is equality of
one-forms, not equality of their coefficients before pullback. In particular, general
chord data do not satisfy the old compact-interior-support condition on the whole `K`.

All analytic acceptance statements are propositions in subsequent modules. No analytic
existence or regularity assertion is stored in a data structure.
-/

@[expose] public noncomputable section

open CategoryTheory Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Smooth compatible Floer data for an ordered Lagrangian pair. -/
abbrev PairData := Floer.StripData (I := I) form

/-- Native chord carrier, including the Hamiltonian equation and both boundary values. -/
abbrev Chord (D : PairData (form := form)) (L₀ L₁ : Set M) :=
  Floer.HamiltonianChord D L₀ L₁

/-- The native marked disc with one output and `n` inputs. -/
abbrev Domain (n : ℕ) := Floer.PolygonDomain n

/-- Native smooth domain-dependent Hamiltonian one-form and compatible structure. -/
abbrev Perturbation {n : ℕ} (d : Domain n) := Floer.PolygonData d form

/-- One system of pair and polygon data, expansions and parity assignments. -/
abbrev Geometry (L : O → Set M) := Floer.FloerGeometry (form := form) L

/-- Evaluation of the actual Hamiltonian-valued one-form on a source tangent. -/
def oneForm {n : ℕ} {d : Domain n} (D : Perturbation (form := form) d)
    (z v : ℂ) (x : M) : ℝ :=
  v.re * D.hamiltonianReal z x + v.im * D.hamiltonianImag z x

/-- The perturbed derivative `du - X_K`, in the native Hamiltonian sign convention. -/
abbrev perturbedDerivative {n : ℕ} {d : Domain n}
    (D : Perturbation (form := form) d) := D.derivative

/-- The equation `(du - X_K)^(0,1) = 0`, including its literal coordinate sign. -/
def PerturbedCR {n : ℕ} {d : Domain n} (D : Perturbation (form := form) d)
    (u : ℂ → M) : Prop :=
  ∀ z ∈ Floer.openDisc,
    D.derivative u z Complex.I = D.complexStructure z (u z) (D.derivative u z 1)

/-- Exact end condition (8.7): pullback `K = H_t dt` and `J = J_t`. -/
abbrev MatchesEnds (D : Geometry (form := form) L) : Prop := D.MatchesEnds

/-- The existing global-zero tangential boundary condition on `K`. This is a permitted
choice satisfying Seidel (8.6), which only requires zero after restriction to the label. -/
abbrev ZeroBoundaryForm (D : Geometry (form := form) L) : Prop :=
  D.ZeroBoundaryPerturbation

/-- Sheridan's brane structure is fixed on the boundary, with no collar restriction. -/
def BoundaryStructures (D : Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) : Prop :=
  (∀ a b x, (D.pairData a b).complexStructure.tangentEndomorphism (0, x) =
    (J a).toEndomorphism x) ∧
  (∀ a b x, (D.pairData a b).complexStructure.tangentEndomorphism (1, x) =
    (J b).toEndomorphism x) ∧
  ∀ n (X : Fin (n + 1) → O) d i z, z ∈ d.side i →
    (D.polygonData n X d).complexStructure z = J (Floer.FloerGeometry.sideLabels X i)

/-- Smoothness in domain coordinates, using the existing tests on every finite family. -/
abbrev SmoothDomainDependence (D : Geometry (form := form) L) : Prop :=
  Floer.V3.SmoothDomainDependence D

/-- The native parametrized solution type. Smoothness, boundary values, finite energy
and uniform convergence to the specified chords are part of this carrier. -/
abbrev Polygon {n : ℕ} {d : Domain n} (D : Perturbation (form := form) d)
    (labels : Fin (n + 1) → Set M)
    (ends : Fin (n + 1) → C(Floer.ChordInterval, M)) := Floer.Polygon D labels ends

/-- Energy uses the native density `ω(du-X_K)(∂x),(du-X_K)(∂y)`. -/
abbrev polygonEnergy {n : ℕ} {d : Domain n} {D : Perturbation (form := form) d}
    {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(Floer.ChordInterval, M)}
    (u : Polygon D labels ends) := u.energy

/-- Polygons modulo conformal reparametrization, on the native carrier. -/
abbrev PolygonModuli {n : ℕ} (D : ∀ d : Domain n, Perturbation (form := form) d)
    (labels : Fin (n + 1) → Set M)
    (ends : Fin (n + 1) → C(Floer.ChordInterval, M)) := Floer.PolygonModuli D labels ends

/-- Native finite-energy strips. Stationary strips remain available for bubble strata. -/
abbrev Strip {D : PairData (form := form)} {L₀ L₁ : Set M}
    (input output : Chord D L₀ L₁) := Floer.Strip D input output

/-- Native quotient of nonstationary strips by longitudinal translation. -/
abbrev StripModuli {D : PairData (form := form)} {L₀ L₁ : Set M}
    (input output : Chord D L₀ L₁) := Floer.StripModuli input output

/-- Every native polygon solves exactly the frozen equation. -/
theorem polygon_solves {n : ℕ} {d : Domain n} {D : Perturbation (form := form) d}
    {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(Floer.ChordInterval, M)}
    (u : Polygon D labels ends) : PerturbedCR D u.toFun := u.equation

/-- End matching in the frozen notation is exactly the established native predicate. -/
theorem matchesEnds_iff (D : Geometry (form := form) L) :
    MatchesEnds D ↔ D.MatchesEnds := Iff.rfl

end JainFirst.NativeInterface
