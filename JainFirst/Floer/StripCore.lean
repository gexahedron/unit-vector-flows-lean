module

public import JainFirst.Floer.StripDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import Mathlib.Topology.Order.ProjIcc

/-!
# Hamiltonian chords and Floer strips

The map on the closed square includes both asymptotic chord maps as edge values.
The equation and finite energy are imposed on the corresponding infinite strip.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth Hamiltonian and a smooth compatible structure, both depending on strip time. -/
structure StripData (form : SmoothTwoForm I M) where
  /-- The Hamiltonian for the perturbation `H(t) dt`. -/
  hamiltonian : C^∞⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯
  /-- The jointly smooth time-dependent target structure. -/
  complexStructure : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤
  /-- Positivity of the metric induced by the structure and form. -/
  tame : ∀ (t : ℝ) (x : M) (v : TangentSpace I x), v ≠ 0 →
    0 < form.eval₂ x v (complexStructure.tangentEndomorphism (t, x) v)
  /-- Symplectic invariance of the structure. -/
  invariant : ∀ (t : ℝ) (x : M) (v w : TangentSpace I x),
    form.eval₂ x (complexStructure.tangentEndomorphism (t, x) v)
      (complexStructure.tangentEndomorphism (t, x) w) = form.eval₂ x v w

variable {form : SmoothTwoForm I M} (D : StripData form) {L₀ L₁ : Set M}

/-- The Hamiltonian chords from the lower to the upper boundary condition. -/
abbrev HamiltonianChord (L₀ L₁ : Set M) :=
  {x : C(ChordInterval, M) //
    x chordStart ∈ L₀ ∧ x chordFinish ∈ L₁ ∧
    ContMDiffOn 𝓘(ℝ) I ∞ (x ∘ chordParameter) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) I (x ∘ chordParameter) t (1 : ℝ) =
      form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) (x (chordParameter t))}

/-- The time derivative after subtracting the Hamiltonian vector field. -/
def stripTimeDerivative (u : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) :
    TangentSpace I (stripMap u z) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (0, 1) -
    form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u z)

/-- The area density of the two perturbed strip derivatives. -/
def stripDensity (u : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) : ℝ :=
  form.eval₂ (stripMap u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))
    (stripTimeDerivative D u z)

/-- A finite-energy strip with the input at positive infinity and output at negative
infinity. The two chord identities give the continuous extension at both ends. -/
structure Strip (input output : HamiltonianChord D L₀ L₁) where
  /-- The compactified map on the square, with the horizontal direction coming from `s`. -/
  map : C(ChordInterval × ChordInterval, M)
  /-- The limit at the negative end. -/
  atOutput : ∀ t, map (chordStart, t) = output.val t
  /-- The limit at the positive end. -/
  atInput : ∀ t, map (chordFinish, t) = input.val t
  /-- Bottom edge on the first Lagrangian. -/
  atLower : ∀ s, map (s, chordStart) ∈ L₀
  /-- Top edge on the second Lagrangian. -/
  atUpper : ∀ s, map (s, chordFinish) ∈ L₁
  /-- Smoothness including the Lagrangian sides away from the ends. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap map) closedStrip
  /-- The Hamiltonian-perturbed Cauchy–Riemann equation. -/
  equation : ∀ z ∈ openStrip,
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap map) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z.2, stripMap map z)
        (stripTimeDerivative D map z) = 0
  /-- Finite geometric energy. -/
  finiteEnergy : IntegrableOn (stripDensity D map) openStrip

variable {D} {input output : HamiltonianChord D L₀ L₁}

/-- The energy of the strip, using the perturbed derivative. -/
def Strip.energy (u : Strip D input output) : ℝ :=
  ∫ z in openStrip, stripDensity D u.map z

/-- A strip that is not stationary in the translation coordinate. -/
def Strip.Nonstationary (u : Strip D input output) : Prop :=
  ∃ (s s' : ℝ) (t : ChordInterval),
    u.map (stripParameter s, t) ≠ u.map (stripParameter s', t)

/-- Translation equivalence of nonstationary strips. -/
def stripTranslation (input output : HamiltonianChord D L₀ L₁) :
    Setoid {u : Strip D input output // u.Nonstationary} where
  r u v := ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
    u.val.map (stripParameter s, t) = v.val.map (stripParameter (s + a), t)
  iseqv := by
    refine ⟨fun u ↦ ⟨0, fun s t ↦ by rw [add_zero]⟩, ?_, ?_⟩
    · rintro u v ⟨a, ha⟩
      refine ⟨-a, fun s t ↦ ?_⟩
      simpa only [neg_add_cancel_right] using (ha (s + -a) t).symm
    · rintro u v w ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, fun s t ↦ (ha s t).trans (by rw [← add_assoc]; exact hb (s + a) t)⟩

/-- Unparametrized nonstationary Floer strips with their specified chords. -/
def StripModuli (input output : HamiltonianChord D L₀ L₁) :=
  Quotient (stripTranslation input output)

end JainFirst.Floer
