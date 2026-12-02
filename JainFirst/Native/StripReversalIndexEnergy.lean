module

public import JainFirst.Native.StripReversalTopology
public import JainFirst.Floer.StripOrbitEnergy

/-!
# Reversal and the native index fibres

Reversal preserves the actual energy on the native translation quotient.
Consequently an affine index--energy formula and its chord-action symmetry
imply index preservation, without a separate comparison of Fredholm operators.
The affine formula remains an explicit premise; this module does not construct
the Fredholm index or identify it with a relative Maslov index.
-/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer.StripAntiSymmetry

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  (A : StripAntiSymmetry D L₀ L₁)

/-- The homeomorphism of actual strip quotients preserves geometric energy. -/
@[simp] theorem stripModuliHomeomorph_energy
    {input output : HamiltonianChord D L₀ L₁} (u : StripModuli input output) :
    (A.stripModuliHomeomorph u).energy = u.energy := by
  induction u using Quotient.inductionOn with
  | h u =>
    rw [stripModuliHomeomorph_mk, StripModuli.energy_mk, StripModuli.energy_mk]
    exact A.strip_energy u.val

variable (index : ∀ {input output : HamiltonianChord D L₀ L₁},
    StripModuli input output → ℤ)
  (action : HamiltonianChord D L₀ L₁ → ℝ) (κ c : ℝ)
  (hκ : κ ≠ 0)
  (henergy : ∀ {input output : HamiltonianChord D L₀ L₁}
    (u : StripModuli input output),
    u.energy = κ * (index u : ℝ) + action input - action output)
  (haction : ∀ x, action (A.chord x) = c - action x)

include hκ henergy haction

/-- The affine energy formula determines the index of the reversed strip. -/
theorem stripModuliHomeomorph_index
    {input output : HamiltonianChord D L₀ L₁} (u : StripModuli input output) :
    index (A.stripModuliHomeomorph u) = index u := by
  have h := henergy (A.stripModuliHomeomorph u)
  rw [A.stripModuliHomeomorph_energy, henergy u, haction, haction] at h
  have he : κ * (index (A.stripModuliHomeomorph u) : ℝ) = κ * (index u : ℝ) := by
    linarith
  have hi := mul_left_cancel₀ hκ he
  exact_mod_cast hi

/-- Reversal restricts to a homeomorphism of the actual index fibres.
Only the ordinary affine energy formula and the action symmetry are needed. -/
@[no_expose] def indexFiberHomeomorph
    {input output : HamiltonianChord D L₀ L₁} (k : ℤ) :
    {u : StripModuli input output // index u = k} ≃ₜ
      {u : StripModuli (A.chord output) (A.chord input) // index u = k} :=
  A.stripModuliHomeomorph.subtype (fun u ↦ by
    rw [A.stripModuliHomeomorph_index index action κ c hκ henergy haction])

end JainFirst.Floer.StripAntiSymmetry
