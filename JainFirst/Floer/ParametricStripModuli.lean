module

public import JainFirst.Floer.StripOrbitEnergy
public import JainFirst.Floer.StripTopologyCore
public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.StripTopologyCore

/-!
# Ordinary strips with an external parameter

Each member solves an ordinary, translation-invariant strip equation. The
parameter is part of the solution space and is unchanged by translation.
The topology is induced by the parameter and the actual compactified map.
In particular, it is not the disjoint-union topology of a dependent sum.
-/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {P E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  (D : P → StripData form) {L₀ L₁ : Set M}
  (input output : ∀ p, HamiltonianChord (D p) L₀ L₁)

/-- A nonstationary native strip together with its external parameter. -/
structure ParametricStrip where
  parameter : P
  strip : Strip (D parameter) (input parameter) (output parameter)
  nonstationary : strip.Nonstationary

namespace ParametricStrip

/-- The parameter and compactified map determine the topology. -/
instance [TopologicalSpace P] : TopologicalSpace (ParametricStrip D input output) :=
  .induced (fun u ↦ (u.parameter, u.strip.map)) inferInstance

variable {D input output}

theorem continuous_parameter [TopologicalSpace P] :
    Continuous (fun u : ParametricStrip D input output ↦ u.parameter) := by
  exact continuous_fst.comp (continuous_induced_dom (f := fun u : ParametricStrip D input output ↦ (u.parameter, u.strip.map)))

theorem continuous_map [TopologicalSpace P] :
    Continuous (fun u : ParametricStrip D input output ↦ u.strip.map) := by
  exact continuous_snd.comp (continuous_induced_dom (f := fun u : ParametricStrip D input output ↦ (u.parameter, u.strip.map)))

/-- The literal inclusion of an ordinary native strip at one parameter. -/
def ofFiber (p : P)
    (u : {u : Strip (D p) (input p) (output p) // u.Nonstationary}) :
    ParametricStrip D input output := ⟨p, u.val, u.property⟩

theorem continuous_ofFiber [TopologicalSpace P] (p : P) : Continuous (ofFiber (D := D)
    (input := input) (output := output) p) := by
  apply continuous_induced_rng.mpr
  exact continuous_const.prodMk ((continuous_induced_dom
    (f := fun u : Strip (D p) (input p) (output p) ↦ u.map)).comp continuous_subtype_val)

end ParametricStrip

/-- Translation preserves the parameter as well as both asymptotic chords. -/
def parametricStripTranslation : Setoid (ParametricStrip D input output) where
  r u v := u.parameter = v.parameter ∧ ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
    u.strip.map (stripParameter s, t) = v.strip.map (stripParameter (s + a), t)
  iseqv := by
    refine ⟨fun u ↦ ⟨rfl, 0, fun s t ↦ by rw [add_zero]⟩, ?_, ?_⟩
    · rintro u v ⟨hp, a, ha⟩
      refine ⟨hp.symm, -a, fun s t ↦ ?_⟩
      simpa only [neg_add_cancel_right] using (ha (s + -a) t).symm
    · rintro u v w ⟨hp, a, ha⟩ ⟨hq, b, hb⟩
      refine ⟨hp.trans hq, a + b, fun s t ↦ ?_⟩
      exact (ha s t).trans (by rw [← add_assoc]; exact hb (s + a) t)

/-- The translation quotient of the actual parameter-dependent solutions. -/
def ParametricStripModuli := Quotient (parametricStripTranslation D input output)

namespace ParametricStripModuli

/-- The quotient topology comes from parameters and compactified maps together. -/
instance [TopologicalSpace P] : TopologicalSpace (ParametricStripModuli D input output) :=
  inferInstanceAs (TopologicalSpace (Quotient (parametricStripTranslation D input output)))

variable {D input output}

/-- The parameter descends to the native translation quotient. -/
def parameter (q : ParametricStripModuli D input output) : P :=
  Quotient.lift (s := parametricStripTranslation D input output)
    (fun u ↦ u.parameter) (fun _ _ h ↦ h.1) q

@[simp] theorem parameter_mk (u : ParametricStrip D input output) :
    parameter (Quotient.mk (parametricStripTranslation D input output) u) = u.parameter := rfl

theorem continuous_parameter [TopologicalSpace P] :
    Continuous (parameter (D := D) (input := input) (output := output)) := by
  exact ParametricStrip.continuous_parameter.quotient_lift _

/-- Inclusion of the ordinary native quotient at a prescribed parameter. -/
def ofFiber (p : P) (q : StripModuli (input p) (output p)) :
    ParametricStripModuli D input output :=
  Quotient.lift
    (fun u ↦ Quotient.mk (parametricStripTranslation D input output)
      (ParametricStrip.ofFiber p u))
    (fun _ _ h ↦ Quotient.sound ⟨rfl, h⟩) q

@[simp] theorem parameter_ofFiber (p : P) (q : StripModuli (input p) (output p)) :
    parameter (ofFiber p q) = p := by
  induction q using Quotient.inductionOn
  rfl

theorem continuous_ofFiber [TopologicalSpace P] (p : P) :
    Continuous (ofFiber (D := D) (input := input) (output := output) p) := by
  exact (continuous_quot_mk.comp (ParametricStrip.continuous_ofFiber p)).quotient_lift _

theorem ofFiber_injective (p : P) :
    Injective (ofFiber (D := D) (input := input) (output := output) p) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | h u =>
    induction q' using Quotient.inductionOn with
    | h v =>
      intro h
      exact Quotient.sound (Quotient.exact h).2

theorem exists_ofFiber (q : ParametricStripModuli D input output) :
    ∃ (p : P) (v : StripModuli (input p) (output p)), ofFiber p v = q := by
  induction q using Quotient.inductionOn with
  | h u =>
    exact ⟨u.parameter, Quotient.mk _ ⟨u.strip, u.nonstationary⟩, rfl⟩

/-- A fibre is exactly the ordinary translation quotient, without any
surjectivity or identification hypothesis about a proposed moduli model. -/
def fiberEquiv (p : P) : StripModuli (input p) (output p) ≃
    {q : ParametricStripModuli D input output // parameter q = p} :=
  Equiv.ofBijective (fun q ↦ ⟨ofFiber p q, parameter_ofFiber p q⟩) (by
    constructor
    · intro q q' h
      exact ofFiber_injective p (congrArg Subtype.val h)
    · rintro ⟨q, hq⟩
      obtain ⟨p', v, hv⟩ := exists_ofFiber q
      have hp : p' = p := by simpa only [← hv, parameter_ofFiber] using hq
      subst p'
      exact ⟨v, Subtype.ext hv⟩)

/-- The genuine geometric energy descends along parameter-preserving translation. -/
def energy (q : ParametricStripModuli D input output) : ℝ :=
  Quotient.lift (fun u ↦ u.strip.energy) (by
    rintro ⟨p, u, hu⟩ ⟨p', v, hv⟩ ⟨hp, a, ha⟩
    cases hp
    exact u.energy_eq_of_translation v a ha) q

@[simp] theorem energy_mk (u : ParametricStrip D input output) :
    energy (Quotient.mk (parametricStripTranslation D input output) u) = u.strip.energy := rfl

@[simp] theorem energy_ofFiber (p : P) (q : StripModuli (input p) (output p)) :
    energy (ofFiber p q) = q.energy := by
  induction q using Quotient.inductionOn
  rfl

/-- Nonstationary ordinary solutions have positive energy, also in the family quotient. -/
theorem energy_pos (q : ParametricStripModuli D input output) : 0 < energy q := by
  induction q using Quotient.inductionOn with
  | h u => exact u.strip.energy_pos_of_nonstationary_hamiltonian u.nonstationary

end ParametricStripModuli
end JainFirst.Floer
