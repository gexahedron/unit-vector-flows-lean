module

public import JainFirst.Unconditional.CrossBlock.Compactness.Necks
public import JainFirst.Floer.StripNeckConnectedConfinement
public import JainFirst.Floer.StripEndTopology
public import JainFirst.NativeStripSeparatedWindows
import all JainFirst.Floer.StripCore
import Mathlib.Topology.Order.IntermediateValue

/-!
# Entire exterior necks in the original confined cylindrical strip

The compact set containing the actual strip maps also makes the relevant
part of the lower boundary compact. The original closed upper boundary and
discrete intersections then turn the analytic small-window estimate into
uniform control of both complete exterior necks, including their asymptotic
endpoints. The target and the boundary carriers need not be compact.

No neck convergence, discarded-tail estimate or compactified-map convergence
is assumed. The argument retains the original datum, maps and full chords.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 StripCompactness Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "CI" => ChordInterval

private theorem stripParameter_strictMono : StrictMono stripParameter := by
  have h : StrictMono stripParameterHomeomorph := by
    refine stripParameterHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      stripParameterHomeomorph.injective
    rw [stripParameterHomeomorph_bot, stripParameterHomeomorph_top]
    exact zero_le_one
  intro a b hab
  simpa only [stripParameterHomeomorph_coe] using h (EReal.coe_lt_coe_iff.mpr hab)

private theorem param_cases (s : CI) : s = 0 ∨ s = 1 ∨ ∃ a : ℝ, s = stripParameter a := by
  by_cases h₀ : s = 0
  · exact Or.inl h₀
  by_cases h₁ : s = 1
  · exact Or.inr (Or.inl h₁)
  have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne s.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  exact Or.inr (Or.inr ⟨_, (stripParameter_finiteStripParameter s hs).symm⟩)

/-- The original real-source width estimate extends to compactified necks;
at an asymptotic endpoint the whole zero-Hamiltonian chord is constant. -/
theorem confined_compact_slice_width
    {input output : HamiltonianChord P L₀ L₁}
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (u : ℕ → Strip P input output) (core : ℕ → Set ℝ) (S : ℕ → Set CI)
    (hS : ∀ n s, stripParameter s ∈ S n → s ∈ core n)
    (hWidth : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
      ∀ t ∈ Icc (0 : ℝ) 1,
        dist ((u n).complexMap ((s : ℂ) + t • Complex.I))
          ((u n).complexMap (s : ℂ)) < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ S n, ∀ t : CI,
      dist ((u n).map (s, t)) ((u n).map (s, chordStart)) < ε := by
  have hread (n : ℕ) (s : ℝ) (t : CI) :
      (u n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) =
        (u n).map (stripParameter s, t) := by
    have hz : Complex.equivRealProdCLM ((s : ℂ) + (t : ℝ) • Complex.I) =
        (s, (t : ℝ)) := by
      change (((s : ℂ) + (t : ℝ) • Complex.I).re,
        ((s : ℂ) + (t : ℝ) • Complex.I).im) = _
      ext <;> simp
    change stripMap (u n).map (Complex.equivRealProdCLM _) = _
    rw [hz]
    change (u n).map (stripParameter s, chordParameter (t : ℝ)) = _
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  intro ε hε
  filter_upwards [hWidth ε hε] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · change dist ((u n).map (chordStart, t))
      ((u n).map (chordStart, chordStart)) < ε
    rw [(u n).atOutput, (u n).atOutput,
      Native.Gluing.chord_constant_of_zeroHamiltonian P hH output t, dist_self]
    exact hε
  · change dist ((u n).map (chordFinish, t))
      ((u n).map (chordFinish, chordStart)) < ε
    rw [(u n).atInput, (u n).atInput,
      Native.Gluing.chord_constant_of_zeroHamiltonian P hH input t, dist_self]
    exact hε
  have ht := hn x (hS n x hs) (t : ℝ) t.property
  have hzero : (u n).complexMap (x : ℂ) =
      (u n).map (stripParameter x, chordStart) := by
    simpa using hread n x chordStart
  rw [hread, hzero] at ht
  exact ht

/-- Small original radius-two masses on the two exterior half-strips
force uniform convergence there to the actual complete end chords. -/
theorem confined_exterior_neck_close
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    (u : ℕ → Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (huK : ∀ n, range (u n).map ⊆ K) (a b : ℕ → ℝ)
    (hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a n,
      (u n).longitudinalWindowMass s 2 < ε)
    (hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b n,
      (u n).longitudinalWindowMass s 2 < ε) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (a n), ∀ t : CI,
      dist ((u n).map (s, t)) (output.val t) < ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (b n), ∀ t : CI,
      dist ((u n).map (s, t)) (input.val t) < ε) := by
  have hWidth (core : ℕ → Set ℝ) (S : ℕ → Set CI)
      (hS : ∀ n s, stripParameter s ∈ S n → s ∈ core n)
      (hm : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
        (u n).longitudinalWindowMass s 2 < ε) :=
    confined_compact_slice_width hH u core S hS
      (nativeStrip_locallySmallNeck_controls_confined he he' hω hj₀ hj₁
        hL₀ hL₁ hC₀ hC₁ hK u hH huK hA hm).1
  have hCompact : IsCompact (L₀ ∩ K) := hK.inter_left hC₀
  have hDiscrete : IsDiscrete ((L₀ ∩ K) ∩ L₁) :=
    hDisc.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hOutput₁ : output.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian P hH output chordFinish]
    exact output.property.2.1
  have hInput₁ : input.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian P hH input chordFinish]
    exact input.property.2.1
  let out : ↥((L₀ ∩ K) ∩ L₁) := ⟨output.val chordStart,
    ⟨output.property.1, by
      rw [← (u 0).atOutput chordStart]
      exact huK 0 ⟨(chordStart, chordStart), rfl⟩⟩, hOutput₁⟩
  let inc : ↥((L₀ ∩ K) ∩ L₁) := ⟨input.val chordStart,
    ⟨input.property.1, by
      rw [← (u 0).atInput chordStart]
      exact huK 0 ⟨(chordFinish, chordStart), rfl⟩⟩, hInput₁⟩
  have hBoundary (n : ℕ) (s : CI) :
      (u n).map (s, 0) ∈ L₀ ∩ K ∧ (u n).map (s, 1) ∈ L₁ :=
    ⟨⟨(u n).atLower s, huK n ⟨(s, chordStart), rfl⟩⟩, (u n).atUpper s⟩
  have hLeft := eventually_connectedNeck_close_of_slice_width hCompact hC₁ hDiscrete out
    (fun n ↦ (u n).map) (fun n ↦ Iic (stripParameter (a n))) (fun _ ↦ chordStart)
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Iic, (stripParameter (a n)).property.1⟩)
    (Eventually.of_forall fun n s _ ↦ hBoundary n s)
    (tendsto_const_nhds.congr fun n ↦ ((u n).atOutput chordStart).symm)
    (hWidth (fun n ↦ Iic (a n)) (fun n ↦ Iic (stripParameter (a n)))
      (fun _ _ h ↦ stripParameter_strictMono.le_iff_le.mp h) hMassL)
  have hRight := eventually_connectedNeck_close_of_slice_width hCompact hC₁ hDiscrete inc
    (fun n ↦ (u n).map) (fun n ↦ Ici (stripParameter (b n))) (fun _ ↦ chordFinish)
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Ici, (stripParameter (b n)).property.2⟩)
    (Eventually.of_forall fun n s _ ↦ hBoundary n s)
    (tendsto_const_nhds.congr fun n ↦ ((u n).atInput chordStart).symm)
    (hWidth (fun n ↦ Ici (b n)) (fun n ↦ Ici (stripParameter (b n)))
      (fun _ _ h ↦ stripParameter_strictMono.le_iff_le.mp h) hMassR)
  constructor
  · intro ε hε
    filter_upwards [hLeft ε hε] with n hn s hs t
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hH output t]
    exact hn s hs t
  · intro ε hε
    filter_upwards [hRight ε hε] with n hn s hs t
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hH input t]
    exact hn s hs t

end JainFirst.Pairwise.NativeCylindricalRigid
