module

public import JainFirst.Pairwise.TrineHeightSubdiscCompactness
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Pairwise.NativeLabelEquiv

/-!
# Finite two-level quotient configurations below the disc threshold

The carrier consists of an actual intermediate Hamiltonian chord and two
original isolated translation classes. Its energy is the sum of their
original energies. Actual subdisc finiteness makes every total-energy
sublevel finite, for either original label convention. No gluing chart or
identification with a manifold boundary is claimed.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- Two original isolated strip orbits with their actual common chord.
The first component is adjacent to the output, in the order used by the
original native profile extraction. -/
abbrev TrineBrokenIsolatedPair {D : StripData trineProductForm}
    {L₀ L₁ : Set TrineProduct} (input output : HamiltonianChord D L₀ L₁) :=
  Σ middle : HamiltonianChord D L₀ L₁,
    IsolatedStrip middle output × IsolatedStrip input middle

/-- The sum of the unchanged original quotient energies. -/
def TrineBrokenIsolatedPair.energy {D : StripData trineProductForm}
    {L₀ L₁ : Set TrineProduct} {input output : HamiltonianChord D L₀ L₁}
    (b : TrineBrokenIsolatedPair input output) : ℝ :=
  b.2.1.val.energy + b.2.2.val.energy

/-- Nonnegativity descends from the actual representative's geometric energy. -/
theorem trineOriginalStripModuli_energy_nonneg {D : StripData trineProductForm}
    {L₀ L₁ : Set TrineProduct} {input output : HamiltonianChord D L₀ L₁}
    (q : Floer.StripModuli input output) : 0 ≤ q.energy := by
  refine Quotient.inductionOn q ?_
  intro u
  exact u.val.energy_nonneg

/-- Finite original isolated sublevels and a finite actual chord carrier
give a finite total-energy sublevel of the two-level quotient carrier. -/
theorem trineBrokenIsolatedPair_sublevel_finite_of_isolated_sublevels
    {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
    [Finite (HamiltonianChord D L₀ L₁)] {A : ℝ}
    (hFinite : ∀ (input output : HamiltonianChord D L₀ L₁),
      {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite)
    (input output : HamiltonianChord D L₀ L₁) :
    {b : TrineBrokenIsolatedPair input output | b.energy ≤ A}.Finite := by
  classical
  let C := Σ middle : HamiltonianChord D L₀ L₁,
    {q : IsolatedStrip middle output // q.val.energy ≤ A} ×
    {q : IsolatedStrip input middle // q.val.energy ≤ A}
  let (x y : HamiltonianChord D L₀ L₁) :
      Fintype {q : IsolatedStrip x y // q.val.energy ≤ A} := (hFinite x y).fintype
  let forget (q : C) : TrineBrokenIsolatedPair input output :=
    ⟨q.1, q.2.1.val, q.2.2.val⟩
  let embedEnergy (b : {b : TrineBrokenIsolatedPair input output // b.energy ≤ A}) : C :=
    ⟨b.val.1,
      ⟨b.val.2.1, (le_add_of_nonneg_right
        (trineOriginalStripModuli_energy_nonneg b.val.2.2.val)).trans b.property⟩,
      ⟨b.val.2.2, (le_add_of_nonneg_left
        (trineOriginalStripModuli_energy_nonneg b.val.2.1.val)).trans b.property⟩⟩
  have hInjective : Injective embedEnergy := by
    intro b c h
    apply Subtype.ext
    exact congrArg forget h
  let : Finite {b : TrineBrokenIsolatedPair input output // b.energy ≤ A} :=
    Finite.of_injective embedEnergy hInjective
  exact Set.toFinite _

/-- One interval before the datum gives finite two-level configurations
at every total energy bound below `2π`, on both original quotient carriers.
The intermediate chords and all component energies are the actual ones. -/
theorem exists_trineHeight_family_uniform_subdisc_brokenPairs_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (v : Strip D input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators) (A : ℝ),
        A < 2 * Real.pi →
          {b : TrineBrokenIsolatedPair input output | b.energy ≤ A}.Finite) ∧
      (∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (A : ℝ),
        A < 2 * Real.pi →
          {b : TrineBrokenIsolatedPair input output | b.energy ≤ A}.Finite) := by
  obtain ⟨κ, hκ, hCompact⟩ :=
    exists_trineHeight_family_uniform_subdisc_compactness ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hSelected ↦ ?_⟩
  have hFinite := (hCompact D hH hRound δ hδ hδκ hSelected).2
  let : Finite (HamiltonianChord D globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv D ε hH hε hπ)
  let : Finite (HamiltonianChord D (nativeLabels false) (nativeLabels true)) :=
    Finite.of_equiv (Bool × Bool)
      ((prescribedHeightChordEquiv D ε hH hε hπ).trans nativeLabelChordEquiv)
  exact ⟨fun input output A hDisc ↦
    trineBrokenIsolatedPair_sublevel_finite_of_isolated_sublevels
      (fun x y ↦ hFinite.1 x y A hDisc) input output,
    fun input output A hDisc ↦
    trineBrokenIsolatedPair_sublevel_finite_of_isolated_sublevels
      (fun x y ↦ hFinite.2 x y A hDisc) input output⟩

end JainFirst.Pairwise.TrineAmbient
