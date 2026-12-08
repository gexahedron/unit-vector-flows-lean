module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.RigidFibre
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedChargedEndpointData

/-! Compactifications of the two literal rigid ends of an actual continuation,
with complete chords and same-clock convergent native representatives. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}


/-- All the (possibly empty) rigid fibres inside the actual two native end
quotients. No central continuation level is included in this assertion. -/
structure SignedRigidEndCompactification
    (D : ContinuationData form) (lo hi : ChordInterval → Set M)
    (P : Bool → StripData form) (L₀ L₁ : Bool → Set M) : Prop where
  collar : ∀ positive : Bool,
    (if positive then Ici (selectedContinuationEndpointCut positive)
      else Iic (selectedContinuationEndpointCut positive)) ⊆
      exactEndpointLocus D (P positive) lo hi (L₀ positive) (L₁ positive)
  chord_finite : ∀ positive : Bool, Finite (HamiltonianChord (P positive) (L₀ positive) (L₁ positive))
  rigid_finite : ∀ (positive : Bool) (x y : HamiltonianChord (P positive) (L₀ positive) (L₁ positive)),
    Finite (IsolatedStrip x y)

variable {D : ContinuationData form} {lo hi : ChordInterval → Set M}
  {P : Bool → StripData form} {L₀ L₁ : Bool → Set M}

/-- Each compactification lives inside the original quotient topology. -/
theorem SignedRigidEndCompactification.isCompact_fibre
    (h : SignedRigidEndCompactification D lo hi P L₀ L₁) (positive : Bool)
    (x y : HamiltonianChord (P positive) (L₀ positive) (L₁ positive)) :
    IsCompact {q : StripModuli x y | IsOpen ({q} : Set (StripModuli x y))} :=
  isCompact_actualRigidFibre (h.rigid_finite positive x y)

/-- The actual union, with sign and both complete chords recorded,
has finitely many original rigid orbits. -/
theorem SignedRigidEndCompactification.finite_total
    (h : SignedRigidEndCompactification D lo hi P L₀ L₁) :
    Finite (Σ (positive : Bool) (x y : HamiltonianChord (P positive) (L₀ positive) (L₁ positive)),
      IsolatedStrip x y) := by
  let _ : ∀ positive, Finite (HamiltonianChord (P positive) (L₀ positive) (L₁ positive)) := h.chord_finite
  let _ : ∀ positive (x y : HamiltonianChord (P positive) (L₀ positive) (L₁ positive)),
      Finite (IsolatedStrip x y) := h.rigid_finite
  infer_instance

/-- From both actual end fibres simultaneously, pick original smooth strip
representatives on one strictly increasing subsequence, aligned by physical
translations. In particular neither sign, chord pair nor strip datum changes
when the other end's representative is aligned. -/
theorem SignedRigidEndCompactification.shared_representatives
    (h : SignedRigidEndCompactification D lo hi P L₀ L₁)
    (i o : ∀ positive : Bool, HamiltonianChord (P positive) (L₀ positive) (L₁ positive))
    (u : ∀ j, ℕ → {w : Strip (P j) (i j) (o j) // w.Nonstationary})
    (hRigid : ∀ j n, IsOpen ({stripPoint (P j) (i j) (o j) (u j n)} :
      Set (StripModuli (i j) (o j)))) :
    ∃ (σ : ℕ → ℕ)
      (w : ∀ j, {w : Strip (P j) (i j) (o j) // w.Nonstationary})
      (shift : Bool → ℕ → ℝ),
      StrictMono σ ∧
      (∀ j, IsOpen ({stripPoint (P j) (i j) (o j) (w j)} :
        Set (StripModuli (i j) (o j)))) ∧
      ∀ j n (s : ℝ) (t : ChordInterval),
        (u j (σ n)).val.map (stripParameter (s + shift j n), t) =
          (w j).val.map (stripParameter s, t) :=
  actualRigidFibre_shared_translated_representatives P i o
    (fun j ↦ h.rigid_finite j (i j) (o j)) u hRigid

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.SignedRigidEndCompactification.isCompact_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.SignedRigidEndCompactification.isCompact_fibre

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.SignedRigidEndCompactification.finite_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.SignedRigidEndCompactification.finite_total

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.SignedRigidEndCompactification.shared_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.SignedRigidEndCompactification.shared_representatives
