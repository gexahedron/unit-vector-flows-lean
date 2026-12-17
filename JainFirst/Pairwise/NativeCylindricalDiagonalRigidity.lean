module

public import JainFirst.Pairwise.NativeCylindricalDiagonalBoundary
import all JainFirst.Floer.StripParameterInverse

/-!
# Equal-end cylindrical strips have constant planar projection

The original projected graph sign forces the actual boundary order. The
native compactification supplies both boundary limits, so equal projected
ends force that boundary to be constant. Fibre-local holomorphic rigidity
then makes the whole original compactified strip projection constant.

The one-sided image exclusion and projection-preserving geometric data are
explicit inputs. No boundary monotonicity, constant interval, projected CR
equation, or desired constant projection is assumed.
-/

@[expose] public noncomputable section

open Set Filter TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer NativePlanarProjection NativePlanarRigidity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem lower_limits (v : C(ChordInterval × ChordInterval, ℂ)) :
    Tendsto (fun s : ℝ ↦ (v (stripParameter s, chordStart)).re) atBot
      (𝓝 (v (chordStart, chordStart)).re) ∧
    Tendsto (fun s : ℝ ↦ (v (stripParameter s, chordStart)).re) atTop
      (𝓝 (v (chordFinish, chordStart)).re) := by
  have hc : Continuous (fun a : ChordInterval ↦ (v (a, chordStart)).re) :=
    Complex.continuous_re.comp (v.continuous.comp (continuous_id.prodMk continuous_const))
  exact ⟨hc.continuousAt.tendsto.comp stripParameter_tendsto_atBot,
    hc.continuousAt.tendsto.comp stripParameter_tendsto_atTop⟩

/-- The boundary order gives the corresponding order of the actual
compactified endpoints, with the original input/output convention. -/
theorem compactified_lower_end_order (v : C(ChordInterval × ChordInterval, ℂ))
    (hm : Monotone (fun s : ℝ ↦ (v (stripParameter s, chordStart)).re)) :
    (v (chordStart, chordStart)).re ≤ (v (chordFinish, chordStart)).re :=
  (hm.le_of_tendsto (lower_limits v).1 0).trans
    (hm.ge_of_tendsto (lower_limits v).2 0)

/-- The reverse boundary order gives the reverse endpoint inequality. -/
theorem compactified_lower_end_order_antitone (v : C(ChordInterval × ChordInterval, ℂ))
    (hm : Antitone (fun s : ℝ ↦ (v (stripParameter s, chordStart)).re)) :
    (v (chordFinish, chordStart)).re ≤ (v (chordStart, chordStart)).re :=
  (hm.le_of_tendsto (lower_limits v).2 0).trans
    (hm.ge_of_tendsto (lower_limits v).1 0)

/-- Equal endpoint coordinates force the entire lower graph boundary to
be the same complex point, including its compactified endpoints. -/
theorem compactified_lower_constant (v : C(ChordInterval × ChordInterval, ℂ))
    {σ : ℝ → ℝ} (hb : ∀ a, (v (a, chordStart)).im = σ (v (a, chordStart)).re)
    (hm : Monotone (fun s : ℝ ↦ (v (stripParameter s, chordStart)).re) ∨
      Antitone (fun s : ℝ ↦ (v (stripParameter s, chordStart)).re))
    (he : (v (chordFinish, chordStart)).re = (v (chordStart, chordStart)).re) :
    ∀ a, v (a, chordStart) = v (chordStart, chordStart) := by
  have hf : ∀ s : ℝ, (v (stripParameter s, chordStart)).re =
      (v (chordStart, chordStart)).re := by
    intro s
    rcases hm with hm | hm
    · exact le_antisymm (he ▸ hm.ge_of_tendsto (lower_limits v).2 s)
        (hm.le_of_tendsto (lower_limits v).1 s)
    · exact le_antisymm (hm.ge_of_tendsto (lower_limits v).1 s)
        (he ▸ hm.le_of_tendsto (lower_limits v).2 s)
  have hreal : ∀ a : ChordInterval, (v (a, chordStart)).re =
      (v (chordStart, chordStart)).re := by
    intro a
    rcases lt_or_eq_of_le a.property.1 with h0 | h0
    · rcases lt_or_eq_of_le a.property.2 with h1 | h1
      · have h := hf (V4.finiteStripParameter a)
        rwa [V4.stripParameter_finiteStripParameter a ⟨h0, h1⟩] at h
      · have ha : a = chordFinish := Subtype.ext h1
        simpa [ha] using he
    · have ha : a = chordStart := Subtype.ext h0.symm
      simp [ha]
  intro a
  apply Complex.ext (hreal a)
  rw [hb a, hb chordStart, hreal a]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}
  (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
  {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {U : Set ℂ} (hU : IsOpen U)
  (hGraph : {w : ℂ | w.im = σ w.re} ⊆ U)
  (hLower : ∀ x ∈ L₀, (π x).im = σ (π x).re)
  (hJ : ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace I x,
    mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
      Complex.I * mvfderiv I π x v)
  (hX : ∀ (t : ℝ) (x : M), π x ∈ U →
    mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0)

include hσ hU hGraph hLower hJ hX

/-- The original one-sided actual strip geometry fixes the triangular
order of its complete original end chords. -/
theorem native_projected_end_order
    (hside : ∀ p, σ (π (u.map p)).re ≤ (π (u.map p)).im) :
    (π (output.val chordStart)).re ≤ (π (input.val chordStart)).re := by
  have h := compactified_lower_end_order (projectedMap π u)
    (native_lower_graph_monotone π u hσ hU hGraph
      (fun a ↦ hLower _ (u.atLower a)) hside hJ hX)
  change (π (u.map (chordStart, chordStart))).re ≤
    (π (u.map (chordFinish, chordStart))).re at h
  simpa only [u.atOutput, u.atInput] using h

/-- The endpoint order for a strip on the opposite side of the lower
graph is reversed, with no change to the original input/output convention. -/
theorem native_projected_end_order_below
    (hside : ∀ p, (π (u.map p)).im ≤ σ (π (u.map p)).re) :
    (π (input.val chordStart)).re ≤ (π (output.val chordStart)).re := by
  have h := compactified_lower_end_order_antitone (projectedMap π u)
    (native_lower_graph_antitone π u hσ hU hGraph
      (fun a ↦ hLower _ (u.atLower a)) hside hJ hX)
  change (π (u.map (chordFinish, chordStart))).re ≤
    (π (u.map (chordStart, chordStart))).re at h
  simpa only [u.atOutput, u.atInput] using h

/-- Equal projected original ends force the whole lower boundary of the
same native strip to be constant. The boundary order is a conclusion. -/
theorem native_same_end_lower_constant
    (hside : (∀ p, σ (π (u.map p)).re ≤ (π (u.map p)).im) ∨
      (∀ p, (π (u.map p)).im ≤ σ (π (u.map p)).re))
    (he : (π (input.val chordStart)).re = (π (output.val chordStart)).re) :
    ∀ a, π (u.map (a, chordStart)) = π (output.val chordStart) := by
  have hm : Monotone (fun s : ℝ ↦ (π (u.map (stripParameter s, chordStart))).re) ∨
      Antitone (fun s : ℝ ↦ (π (u.map (stripParameter s, chordStart))).re) := by
    rcases hside with hs | hs
    · exact Or.inl (native_lower_graph_monotone π u hσ hU hGraph
        (fun a ↦ hLower _ (u.atLower a)) hs hJ hX)
    · exact Or.inr (native_lower_graph_antitone π u hσ hU hGraph
        (fun a ↦ hLower _ (u.atLower a)) hs hJ hX)
  have h := compactified_lower_constant (projectedMap π u)
    (fun a ↦ hLower _ (u.atLower a)) hm (by
      change (π (u.map (chordFinish, chordStart))).re =
        (π (u.map (chordStart, chordStart))).re
      simpa only [u.atInput, u.atOutput] using he)
  simpa only [projectedMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, u.atOutput] using h

/-- The paper's diagonal-fibre conclusion for the actual native strip:
one-sided planar geometry and equal original projected ends force every
point of its original compactification into that same planar fibre. -/
theorem native_same_end_constant_projection
    (hside : (∀ p, σ (π (u.map p)).re ≤ (π (u.map p)).im) ∨
      (∀ p, (π (u.map p)).im ≤ σ (π (u.map p)).re))
    (he : (π (input.val chordStart)).re = (π (output.val chordStart)).re) :
    ∀ p, π (u.map p) = π (output.val chordStart) := by
  exact native_strip_constant_projection π u hU
    (hGraph (hLower _ output.property.1))
    (native_same_end_lower_constant π u hσ hU hGraph hLower hJ hX hside he) hJ hX

end JainFirst.Pairwise.NativeCylindricalDiagonal
