module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates
public import JainFirst.Native.GluingConstantStrip

/-!
# Chord-flow coordinates from published nondegeneracy

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

The splice needs, at the matched chord, ONE chart flattening the lower boundary set and the upper
boundary set moved back by the time-one flow. Such a chart exists exactly at a transverse
(nondegenerate) chord corner; it is produced here from the published certificates:

* compact targets, actual chord flow: `chordFlowCoordinatesOfChart` (any chart of the required
  shape) and `nonempty_chordFlowCoordinates_of_nondegeneratePair`, from a
  `NativeInterface.V2.NondegeneratePair … (chordFlow P 0)` through the published simultaneous
  Darboux chart `exists_chordFlow_endDarbouxChart`;
* zero-Hamiltonian data on any (compact or noncompact) target, identity flow:
  `zeroHCoordinatesOfChart` and `nonempty_zeroHCoordinates`, from transversality of two Lagrangian
  embeddings through the published chart `exists_zeroHEndRateWitness`;
  `transverse_of_nondegeneratePair_zero` reads that transversality off a zero-Hamiltonian
  `NondegeneratePair` with the identity flow.

All coordinates are chosen from the endpoint datum and the chord only.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Compact

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Chord-flow coordinates on a compact target: the actual chord flow `chordFlow P 0` of `P`, its
inverse family `chordFlow P t 0`, and a chart at the chord start flattening `L₀` and
`chordFlow P 0 1 ⁻¹' L₁`. -/
def chordFlowCoordinatesOfChart (P : StripData form) (hform : form.IsNondegenerate)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : g.val chordStart ∈ ψ.source)
    (hzero : ψ (g.val chordStart) = 0) (Q₀ Q₁ : Submodule ℝ V)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁) :
    ChordFlowCoordinates P L₀ L₁ g.val V where
  flow := chordFlow P 0
  back t := chordFlow P t 0
  hamiltonian_flow := hamiltonianFlow_chordFlow P hform
  back_smooth := (chordFlow_contMDiff P hform).comp
    ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  flow_back t x := by
    show chordFlow P 0 t (chordFlow P t 0 x) = x
    rw [chordFlow_trans P hform, chordFlow_self]
  back_flow t x := by
    show chordFlow P t 0 (chordFlow P 0 t x) = x
    rw [chordFlow_trans P hform, chordFlow_self]
  chord_eq t := (chord_eq_flow P hform g t).symm
  chart := ψ
  center_mem := hx
  center_zero := hzero
  lowerPlane := Q₀
  upperPlane := Q₁
  lower_image := h₀
  upper_image := h₁

@[simp] theorem chordFlowCoordinatesOfChart_flow (P : StripData form)
    (hform : form.IsNondegenerate) {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : g.val chordStart ∈ ψ.source)
    (hzero : ψ (g.val chordStart) = 0) (Q₀ Q₁ : Submodule ℝ V)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁) :
    (chordFlowCoordinatesOfChart P hform g ψ hx hzero Q₀ Q₁ h₀ h₁).flow = chordFlow P 0 := rfl

variable [I.Boundaryless]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- A nondegenerate pair of Lagrangian embeddings for the actual chord flow gives chord-flow
coordinates at every chord between their supports. -/
theorem nonempty_chordFlowCoordinates_of_nondegeneratePair (P : StripData form)
    (hform : form.IsSymplectic) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) P hform.isNondegenerate
      i₀ i₁ (chordFlow P 0))
    {L₀ L₁ : Set M} (h₀ : range i₀ = L₀) (h₁ : range i₁ = L₁) (g : HamiltonianChord P L₀ L₁) :
    Nonempty (ChordFlowCoordinates P L₀ L₁ g.val
      (BoundaryCoordinates (Module.finrank ℝ F₀))) := by
  subst h₀ h₁
  obtain ⟨ψ, Q, hx, hzero, -, -, -, hside₀, hside₁, -⟩ :=
    exists_chordFlow_endDarbouxChart P hform hnd g
  exact ⟨chordFlowCoordinatesOfChart P hform.isNondegenerate g ψ hx hzero _ Q hside₀ hside₁⟩

end Compact

section ZeroH

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Chord-flow coordinates of a zero-Hamiltonian datum on any target: the identity flow and a
chart at the (constant) chord flattening `L₀` and `L₁`. -/
def zeroHCoordinatesOfChart (P : StripData form) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : g.val chordStart ∈ ψ.source)
    (hzero : ψ (g.val chordStart) = 0) (Q₀ Q₁ : Submodule ℝ V)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁) :
    ChordFlowCoordinates P L₀ L₁ g.val V where
  flow _ x := x
  back _ x := x
  hamiltonian_flow := NativeInterface.V2.hamiltonianFlow_zero P hH
  back_smooth := contMDiff_snd
  flow_back _ _ := rfl
  back_flow _ _ := rfl
  chord_eq t := Native.Gluing.chord_constant_of_zeroHamiltonian P hH g t
  chart := ψ
  center_mem := hx
  center_zero := hzero
  lowerPlane := Q₀
  upperPlane := Q₁
  lower_image := h₀
  upper_image := h₁

variable {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Two transverse Lagrangian embeddings give chord-flow coordinates at every chord of a
zero-Hamiltonian datum between their supports, on any compact or noncompact target. -/
theorem nonempty_zeroHCoordinates (hω : form.IsSymplectic) (P : StripData form)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁)
    (htrans : ∀ a b, i₀ a = i₁ b → IsCompl (LinearMap.range (mfderiv I₀ I i₀ a).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ b).toLinearMap))
    {L₀ L₁ : Set M} (h₀ : range i₀ = L₀) (h₁ : range i₁ = L₁) (g : HamiltonianChord P L₀ L₁) :
    Nonempty (ChordFlowCoordinates P L₀ L₁ g.val
      (BoundaryCoordinates (Module.finrank ℝ B₀))) := by
  subst h₀ h₁
  obtain ⟨a, ha⟩ := g.property.1
  obtain ⟨b, hb⟩ := g.property.2.1
  have hconst := Native.Gluing.chord_constant_of_zeroHamiltonian P hH g chordFinish
  have hab : i₀ a = i₁ b := by rw [ha, hb, hconst]
  obtain ⟨W⟩ := ContinuationWeight.exists_zeroHEndRateWitness hω P hL₀ hL₁ false hab
    (htrans a b hab)
  have hx : g.val chordStart ∈ W.ψ.source := by
    rw [← ha]
    exact W.hx
  have hzero : W.ψ (g.val chordStart) = 0 := by
    rw [← ha]
    exact W.hcenter
  exact ⟨zeroHCoordinatesOfChart P hH g W.ψ hx hzero _ W.P₁ W.hside₀ W.hside₁⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ B₀] [I₀.Boundaryless]
  [IsManifold I₀ ∞ N₀] [FiniteDimensional ℝ B₁] [I₁.Boundaryless] [IsManifold I₁ ∞ N₁] in
/-- A zero-Hamiltonian nondegenerate pair with the identity flow is transversality of the two
embeddings at every common point. -/
theorem transverse_of_nondegeneratePair_zero {P : StripData form}
    {hform : form.IsNondegenerate} {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) P hform i₀ i₁
      (fun _ x ↦ x)) :
    ∀ a b, i₀ a = i₁ b → IsCompl (LinearMap.range (mfderiv I₀ I i₀ a).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ b).toLinearMap) := by
  intro a b hab
  have h := hnd.2.2.2 a b hab
  change IsCompl (((mfderiv I₀ I i₀ a).range).map (mfderiv I I id (i₀ a)).toLinearMap)
    ((mfderiv I₁ I i₁ b).range.map (tangentSpaceCast I (i₁ b) (i₀ a)).toLinearMap) at h
  rw [mfderiv_id] at h
  change IsCompl (((mfderiv I₀ I i₀ a).range).map LinearMap.id)
    ((mfderiv I₁ I i₁ b).range.map LinearMap.id) at h
  simpa only [Submodule.map_id] using h

end ZeroH

end JainFirst.Unconditional.ContinuationBreakingPreglue
