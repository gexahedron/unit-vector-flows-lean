module

public import JainFirst.Unconditional.Extraction.SequentialCompactness
public import JainFirst.Native.CompactnessEnergy
public import JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Unconditional.Extraction.SequentialCompactness

/-!
# The fixed-arity energy bound from the energy identity and a uniform curvature bound

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g, (8.12): for a solution `u` of the
inhomogeneous equation with perturbation one-form `K`,
`E(u) = Σ_ξ ± A_H(y_ξ) − ∫_S R(z, u(z))`, where `R` is the curvature of `K`, and "the integral is
bounded independently of the map `u`". In the monotone setting the action terms are the
symplectic area of the relative class plus Hamiltonian terms of the chords (McDuff–Salamon,
*J-holomorphic Curves and Symplectic Topology*, §8.1, Lemma 8.1.6 and Remark 8.1.7). The bound
is uniform over the domains of a fixed arity because the curvature integral is (Seidel §9i,
Lemma 9.5: on thin parts the data are strip data, of zero curvature).

This file states the two inputs on an arbitrary geometry and proves the assembly:

* `UniformCurvatureCost D`: at each positive arity and labels, one bound `C` on the curvature
  cost `∫ sup_p |R_d(z, p)|` for **every** marked domain `d` of that arity;
* `ClassEnergyIdentity D area`: (8.12) on every configuration, with the chord term depending only
  on the arity, the labels and the chords;
* `energyAreaBound_of_identity`: together they give `Extraction.EnergyAreaBound D area`;
* `energyAreaBound_pullback`: the bound passes to the literal relabelled geometry
  `V2.pullbackGeometry D j` with the pushed-forward area.

The two inputs are hypotheses here: `energyAreaBound_of_identity` is an intermediate result.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L)

/-- **Uniform curvature cost at fixed arity** (Seidel §8g after (8.12), uniformity by §9i,
Lemma 9.5). For each positive arity and labels there is one constant bounding, for every marked
domain `d` of that arity (degenerate ones included), the integral of an integrable majorant of
the curvature `NativeCompactness.curvature` of the actual perturbation datum, uniformly in the
target point. -/
@[expose] def UniformCurvatureCost : Prop :=
  ∀ n, 0 < n → ∀ X : Fin (n + 1) → O, ∃ C : ℝ, ∀ d : PolygonDomain n,
    ∃ g : ℂ → ℝ, IntegrableOn g openDisc ∧ (∫ z in openDisc, g z) ≤ C ∧
      ∀ z ∈ openDisc, ∀ p : M, |NativeCompactness.curvature (D.polygonData n X d) z p| ≤ g z

/-- **The class energy identity** (Seidel (8.12), monotone form): on every configuration of fixed
arity, labels and chords, the curvature along the map is integrable and the energy is the area of
the normalized class plus a chord term depending only on the arity, labels and chords, minus the
curvature integral. (The chord term is `Σ_i ∫₀¹ H(t, x_i(t)) dt − ∫₀¹ H(t, z(t)) dt` up to the sign
conventions of the ends; only its independence of the configuration is used.) -/
@[expose] def ClassEnergyIdentity (area : NativeInterface.RelativeClass L →+ ℝ) : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    ∃ c : ℝ, ∀ u : D.Configurations X x z,
      IntegrableOn (fun w ↦ NativeCompactness.curvature (D.polygonData n X u.val.1) w
        (u.val.2.solution.toFun w)) openDisc ∧
      u.val.2.solution.energy = area (D.configurationClass X x z u) + c -
        ∫ w in openDisc, NativeCompactness.curvature (D.polygonData n X u.val.1) w
          (u.val.2.solution.toFun w)

/-- **Assembly.** The class energy identity and a uniform curvature cost give the fixed-arity
energy bound `Extraction.EnergyAreaBound`, with constant `c + C` (chord term plus curvature
cost). Intermediate result: both inputs are hypotheses. -/
theorem energyAreaBound_of_identity {area : NativeInterface.RelativeClass L →+ ℝ}
    (hR : UniformCurvatureCost D) (hE : ClassEnergyIdentity D area) :
    EnergyAreaBound D area := by
  unfold EnergyAreaBound
  intro n hn X x z
  obtain ⟨C, hC⟩ := hR n hn X
  obtain ⟨c, hc⟩ := hE n hn X x z
  refine ⟨c + C, fun u ↦ ?_⟩
  obtain ⟨hint, heq⟩ := hc u
  obtain ⟨g, hg, hgC, hgR⟩ := hC u.val.1
  have hneg : -(∫ w in openDisc, NativeCompactness.curvature (D.polygonData n X u.val.1) w
      (u.val.2.solution.toFun w)) ≤ ∫ w in openDisc, g w := by
    rw [← integral_neg]
    refine setIntegral_mono_on hint.neg hg Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
    exact (neg_le_abs _).trans (hgR w hw _)
  rw [heq]
  linarith

/-- **Relabelling.** The fixed-arity energy bound passes to the literal relabelled geometry
`V2.pullbackGeometry D j` (same marked domains, maps and energies), with the area pushed along
the class inclusion `V3.pullbackClassMap j`. -/
theorem energyAreaBound_pullback {P : Type} (j : P → O)
    {area : NativeInterface.RelativeClass L →+ ℝ} (h : EnergyAreaBound D area) :
    EnergyAreaBound (V2.pullbackGeometry D j) (area.comp (V3.pullbackClassMap j)) := by
  unfold EnergyAreaBound at h ⊢
  intro n hn X x z
  obtain ⟨C, hC⟩ := h n hn (j ∘ X) x z
  refine ⟨C, fun u ↦ ?_⟩
  have hE : u.val.2.solution.energy =
      (V4.AlgebraFunctor.pullbackConfigurationsHomeomorph D j X x z u).val.2.solution.energy :=
    rfl
  rw [hE, AddMonoidHom.comp_apply, V4.AlgebraFunctor.pullback_configurationClass]
  exact hC _

end JainFirst.Unconditional.Extraction.EnergyArea
