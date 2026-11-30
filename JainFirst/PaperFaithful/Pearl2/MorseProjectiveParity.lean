/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The fixed-locus argument is adapted from the private theorem
reflection_ne_of_mem_morseTrajectorySlice in TauCeti commit
0be4294580a29a23dc04f8d6dc5c80ba83a11ea5,
Geometry/Manifold/Morse/Boundary/RealProjectivePlane.lean.
Here it is generalized to every real projective dimension and used modulo two.
-/
module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveSigns
public import JainFirst.Floer.V5.Cards.Morse3Transport
public import TauCeti.Geometry.Manifold.Morse.Boundary.Basic
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveSigns
import all JainFirst.Floer.V5.Cards.Morse3Transport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pairing actual finite projective Morse trajectory slices

An actual field equivariant under reflection in its target coordinate has no
reflection-fixed nonconstant trajectory into that coordinate point. Reflection
therefore gives a fixed-point-free involution of the actual middle-level slice.
Every count below has an explicit finiteness hypothesis. The construction does
not use the zero value assigned by `Nat.card` to an infinite type.

The field's adaptedness and concrete reflection equivariance remain inputs;
Morse--Smale transversality is one possible way to prove the separate finiteness
input. Native empty-disc fibres must still be identified with these actual flow
slices by an exhaustive equivalence.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped BigOperators ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {w : Fin (n + 1) → ℝ}
  {X : (x : ℙ ℝ (Fin (n + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin n → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (b : Fin (n + 1))
  (he : ∀ x, mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
    (projectiveReflection b) x (X x) = X (projectiveReflection b x))

include he in
/-- CE03/LI02, adaptation. The reflection has no fixed point on any actual
nonconstant trajectory slice ending at its reflected coordinate point. -/
theorem projectiveReflection_ne_on_slice {p : ℙ ℝ (Fin (n + 1) → ℝ)}
    (hpb : p ≠ Floer.V5.Morse3.coordinateLine b)
    {y : ℙ ℝ (Fin (n + 1) → ℝ)}
    (hy : y ∈ hX.morseTrajectorySlice p (Floer.V5.Morse3.coordinateLine b)) :
    projectiveReflection b y ≠ y := by
  intro hfix
  obtain ⟨_, hys, hyv⟩ := hX.mem_morseTrajectorySlice.1 hy
  have hlt := hX.value_lt_of_mem_morseTrajectorySlice hpb hy
  have hq0 : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w)
      (Floer.V5.Morse3.coordinateLine b) = 0 := by
    simpa only [Floer.V5.Morse3.coordinateLine] using
      mem_criticalPoints_iff_mfderiv_eq_zero.1
        (mk_single_mem_criticalPoints_projectiveMomentFunction (𝕜 := ℝ) w b)
  have hout (t : ℝ) : hX.flow t y ∈ (Projectivization.affineOpen b)ᶜ := fun hmem ↦ by
    have hσt : projectiveReflection b (hX.flow t y) = hX.flow t y := by
      rw [← Floer.V5.Morse3.flow_apply hX hX (projectiveReflection b) he, hfix]
    have hq := projectiveReflection_fixed_in_affineOpen
      (by simpa only [projectiveReflection_apply] using hσt) hmem
    have hyq : y = Floer.V5.Morse3.coordinateLine b := by
      rw [← hX.flow_apply_of_mfderiv_eq_zero hq0 (-t), ← hq, ← Flow.map_add,
        neg_add_cancel, Flow.map_zero_apply]
    rw [hyq] at hyv
    linarith
  exact (Projectivization.isOpen_affineOpen b).isClosed_compl.mem_of_tendsto
    (Flow.mem_stableSet.1 hys) (Filter.Eventually.of_forall hout) (by simp
      [Floer.V5.Morse3.coordinateLine])

include he in
/-- CE03/LI02, adaptation. An equivariant actual flow preserves the target slice
under reflection, whenever its source is fixed by that reflection. -/
theorem projectiveReflection_mem_slice {p : ℙ ℝ (Fin (n + 1) → ℝ)}
    (hp : projectiveReflection b p = p) {y : ℙ ℝ (Fin (n + 1) → ℝ)}
    (hy : y ∈ hX.morseTrajectorySlice p (Floer.V5.Morse3.coordinateLine b)) :
    projectiveReflection b y ∈
      hX.morseTrajectorySlice p (Floer.V5.Morse3.coordinateLine b) := by
  obtain ⟨hyu, hys, hyv⟩ := hX.mem_morseTrajectorySlice.1 hy
  apply hX.mem_morseTrajectorySlice.2
  refine ⟨?_, ?_, ?_⟩
  · have hu : y ∈ (projectiveReflection b) ⁻¹'
        hX.flow.unstableSet (projectiveReflection b p) := by
      rw [Floer.V5.Morse3.preimage_unstable hX hX (projectiveReflection b) he]
      exact hyu
    simpa only [Set.mem_preimage, hp] using hu
  · have hs : y ∈ (projectiveReflection b) ⁻¹'
        hX.flow.stableSet (projectiveReflection b (Floer.V5.Morse3.coordinateLine b)) := by
      rw [Floer.V5.Morse3.preimage_stable hX hX (projectiveReflection b) he]
      exact hys
    simpa only [Set.mem_preimage, projectiveReflection_coordinateLine] using hs
  · rwa [projectiveMomentFunction_reflection]

include he in
/-- CE03/LI02, adaptation. Reflection induces a genuine fixed-point-free
involution on the actual trajectory slice. No cardinality is assumed here. -/
theorem projectiveTrajectorySlice_pairing (a : Fin (n + 1))
    (hab : Floer.V5.Morse3.coordinateLine a ≠ Floer.V5.Morse3.coordinateLine b) :
    ∃ σ : hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine a)
        (Floer.V5.Morse3.coordinateLine b) →
      hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine a)
        (Floer.V5.Morse3.coordinateLine b),
      Involutive σ ∧ ∀ u, σ u ≠ u := by
  let σ : hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine a)
        (Floer.V5.Morse3.coordinateLine b) →
      hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine a)
        (Floer.V5.Morse3.coordinateLine b) := fun u ↦
    ⟨projectiveReflection b u.val,
      projectiveReflection_mem_slice hX b he (projectiveReflection_coordinateLine a b) u.property⟩
  refine ⟨σ, fun u ↦ Subtype.ext (projectiveReflection_involutive b u.val), ?_⟩
  intro u hu
  exact projectiveReflection_ne_on_slice hX b he hab u.property (congrArg Subtype.val hu)

/-- LI02, adaptation. A finite set with a fixed-point-free involution has count
zero modulo two. Finiteness is explicit, so this is an actual finite count. -/
theorem finite_count_zero_of_involutive {A : Type*} [Finite A] (σ : A → A)
    (hσ : Involutive σ) (hne : ∀ u, σ u ≠ u) : (Nat.card A : ZMod 2) = 0 := by
  classical
  let := Fintype.ofFinite A
  have hs : (∑ _u : A, (1 : ZMod 2)) = 0 := by
    exact Finset.sum_involution (s := Finset.univ) (f := fun _ : A ↦ (1 : ZMod 2))
      (fun u _ ↦ σ u) (fun _ _ ↦ CharTwo.add_self_eq_zero _)
      (fun u _ _ ↦ hne u) (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ hσ u)
  simpa [Nat.card_eq_fintype_card] using hs

include he in
/-- LI02/AD04, adaptation. Every finite actual projective Morse slice into a
coordinate point has even parity for a field equivariant under that reflection.
No Morse--Smale, Morse-homology, or singular-homology comparison is used. -/
theorem projectiveTrajectorySlice_count_zero (a : Fin (n + 1))
    (hab : Floer.V5.Morse3.coordinateLine a ≠ Floer.V5.Morse3.coordinateLine b)
    [Finite (hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine a)
      (Floer.V5.Morse3.coordinateLine b))] :
    (Nat.card (hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine a)
      (Floer.V5.Morse3.coordinateLine b)) : ZMod 2) = 0 := by
  obtain ⟨σ, hσ, hne⟩ := projectiveTrajectorySlice_pairing hX b he a hab
  exact finite_count_zero_of_involutive σ hσ hne

end JainFirst.PaperFaithful.Pearl2
