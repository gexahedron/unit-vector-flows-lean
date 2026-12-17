module

public import JainFirst.Pairwise.TrineAntiInvariantData
public import JainFirst.Native.StripReversalFreeness

/-!
# Freeness of antipodal trine reversal

The actual antipodal map on the product of three unit spheres has no fixed
point. Hence its action on native chords is free, and its reversal of a native
strip is never a longitudinal translate of that strip. The same construction
applies to any anti-invariant datum with the fixed balanced Hamiltonian. These
are geometric assertions and do not assert equivariant transversality.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Simultaneous antipodal action has no fixed point on the actual ambient manifold. -/
theorem ambientAntipode_ne_self (p : TrineProduct) : ambientAntipode p ≠ p := by
  intro h
  have hn : -(p.1 : Vec3) = (p.1 : Vec3) :=
    congrArg (fun q : TrineProduct ↦ (q.1 : Vec3)) h
  have hz : (p.1 : Vec3) = 0 := by
    ext i
    have hi := congrArg (fun v : Vec3 ↦ v i) hn
    change -(p.1 : Vec3) i = (p.1 : Vec3) i at hi
    change (p.1 : Vec3) i = 0
    linarith
  have hp := mem_sphere_zero_iff_norm.mp p.1.property
  rw [hz, norm_zero] at hp
  exact zero_ne_one hp

/-- The native antipodal datum has no fixed Hamiltonian chord. -/
theorem antipodalData_chord_ne_self (ε : ℝ)
    (x : HamiltonianChord (antipodalData ε) globalTrine globalEquators) :
    (antipodalData_reversal ε).chord x ≠ x :=
  (antipodalData_reversal ε).chord_ne_self ambientAntipode_ne_self x

/-- Literal antipodal reversal has no fixed translation orbit of native strips. -/
theorem antipodalData_strip_not_translation (ε : ℝ)
    {input output : HamiltonianChord (antipodalData ε) globalTrine globalEquators}
    (u : Strip (antipodalData ε) input output) :
    ¬ ∃ a : ℝ, ∀ s t, ((antipodalData_reversal ε).strip u).map
      (stripParameter s, t) = u.map (stripParameter (s + a), t) :=
  (antipodalData_reversal ε).strip_not_translation ambientAntipode_ne_self u

/-- Construct actual reversal for an arbitrary anti-invariant datum with the
balanced Hamiltonian. No fixed choice of almost-complex structure is required. -/
def prescribedTrineReversal (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
    (hJ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p
            (D.complexStructure.tangentEndomorphism (t, p) v)) :
    StripAntiSymmetry D globalTrine globalEquators :=
  StripAntiSymmetry.ofOddHamiltonian D globalTrine globalEquators
    ⟨ambientAntipode, contMDiff_ambientAntipode⟩ ambientAntipode_twice
    ambientAntipode_globalTrine ambientAntipode_globalEquators ambientAntipode_antiForm
    hJ (by intro t p; rw [hH, hH]; exact globalHamiltonian_antipodal ε p)

variable {ε : ℝ} {D : StripData trineProductForm}
    (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
    (hJ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p
            (D.complexStructure.tangentEndomorphism (t, p) v))

/-- Freeness persists for every actual anti-invariant prescribed datum. -/
theorem prescribedTrineReversal_chord_ne_self
    (x : HamiltonianChord D globalTrine globalEquators) :
    (prescribedTrineReversal ε D hH hJ).chord x ≠ x :=
  (prescribedTrineReversal ε D hH hJ).chord_ne_self ambientAntipode_ne_self x

/-- The nontranslation statement needed by the two-solution separation argument
holds for all native strips at any such anti-invariant datum. -/
theorem prescribedTrineReversal_strip_not_translation
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) :
    ¬ ∃ a : ℝ, ∀ s t, ((prescribedTrineReversal ε D hH hJ).strip u).map
      (stripParameter s, t) = u.map (stripParameter (s + a), t) :=
  (prescribedTrineReversal ε D hH hJ).strip_not_translation ambientAntipode_ne_self u

end JainFirst.Pairwise.TrineAmbient
