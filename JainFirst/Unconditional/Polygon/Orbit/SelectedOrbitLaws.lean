module

public import JainFirst.Unconditional.Polygon.Orbit.SelectedUnaryLaw
public import JainFirst.Unconditional.Polygon.Orbit.SelectedNormalize
public import JainFirst.Unconditional.Polygon.Orbit.ExpansionCompare
public import JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.Unconditional.Final.DirectAnalytic

/-!
# Assembly of the two orbit laws of the selected geometry and endpoint row M2

* `selected_orbitLaws hT hE hC`: ONE seed parameter `a⋆` (the one of the zero-regularity input
  `hC`) at which BOTH the unary orbit law (any parameter, from the torus input) and the stable orbit
  law (`stableOrbitLaw_selected`) hold.
* `selected_directCountPremises hT hE hC`: for that `a⋆`, endpoint row M2,
  `DirectCountPremises G (selectedGeometry G φ a⋆) fR fS fT`, for ALL three finiteness witnesses
  (`S` = pullback along `some`, `T` = pullback along `fun _ : Unit ↦ none`), through
  `Chart.directCountParities_of_orbitLaws`.

Quantifier order: `∃ a⋆, ∀ fR fS fT, …`; inside the laws every arity, profile and orbit is
quantified after `a⋆`. The unary law holds for every parameter (`unaryOrbitLaw_selected`), so it
does not constrain the choice of `a⋆`.

INTERMEDIATE. Remaining hypotheses, verbatim:
* `hT : TorusStripRegularity G φ` (Gate 7, the admissible leftover);
* `hE : ∀ n (hn : 2 ≤ n) (d₀ : NormalizedDomain n) p₀, p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters →
    ExpansionTransportCloseAt hn d₀ p₀` (package 2 of gate2-unary, OPEN);
* `hC : ∃ a⋆, SelectedZeroRegular G φ a⋆` (gate2-centre).
-/

public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.Floer.V3 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Both orbit laws at one seed parameter.** INTERMEDIATE (hypotheses `hT`, `hE`, `hC`). -/
theorem selected_orbitLaws (hT : TorusStripRegularity G φ)
    (hE : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters →
        ExpansionTransportCloseAt hn d₀ p₀)
    (hC : ∃ aStar, SelectedZeroRegular G φ aStar) :
    ∃ aStar, Chart.UnaryOrbitLaw (selectedGeometry G φ aStar) ∧
      Chart.StableOrbitLaw (selectedGeometry G φ aStar) := by
  obtain ⟨a, ha⟩ := hC
  exact ⟨a, unaryOrbitLaw_selected G φ hT a, stableOrbitLaw_selected G φ a ha hE⟩

/-- **Endpoint row M2 for the selected geometry**: the three count parities of
`selectedGeometry G φ aStar`, its source pullback and its torus pullback, for every finiteness
witness. INTERMEDIATE (hypotheses `hT`, `hE`, `hC`). -/
theorem selected_directCountPremises (hT : TorusStripRegularity G φ)
    (hE : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters →
        ExpansionTransportCloseAt hn d₀ p₀)
    (hC : ∃ aStar, SelectedZeroRegular G φ aStar) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT := by
  obtain ⟨a, hU, hS⟩ := selected_orbitLaws G φ hT hE hC
  exact ⟨a, fun fR fS fT ↦ Chart.directCountParities_of_orbitLaws _ hU hS
    (some : V2.Label → Option V2.Label) (fun _ : Unit ↦ (none : Option V2.Label)) fR fS fT⟩

/-- **Endpoint row M2 with package 2 reduced to its two analytic statements**
(`TransportUniformAt`, `TransportArgUniformAt`, `Orbit/ExpansionCompare.lean`). INTERMEDIATE. -/
theorem selected_directCountPremises_of_components (hT : TorusStripRegularity G φ)
    (hΦ : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters → TransportUniformAt hn d₀ p₀)
    (hArg : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters → TransportArgUniformAt hn d₀ p₀)
    (hC : ∃ aStar, SelectedZeroRegular G φ aStar) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  selected_directCountPremises G φ hT
    (fun n hn d₀ p₀ hp ↦ expansionTransportCloseAt_of_components hn d₀ p₀
      (hΦ n hn d₀ p₀ hp) (hArg n hn d₀ p₀ hp)) hC

end JainFirst.Unconditional.Polygon.Orbit
