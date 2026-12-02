module

public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Transport small necks out of the Hamiltonian moving frame

The exact time flow on the compact target transports a uniformly confined
straightened strip to a physical strip uniformly close to the entire chord.
-/

@[expose] public noncomputable section

open Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M} {P : StripData form}
  {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}

/-- Uniform confinement near an isolated intersection in the straightened
frame forces uniform closeness to the full physical Hamiltonian chord.
The same tolerance works on every slice of every member of the sequence. -/
theorem hamiltonianStrip_neck_physical_close_of_inverse_flow
    {X : Type} {p : Filter X} (hω : form.IsNondegenerate)
    (g : HamiltonianChord P L₀ L₁) (u : X → Strip P input output)
    (S : X → Set ChordInterval)
    (hclose : ∀ δ > 0, ∀ᶠ n in p, ∀ s ∈ S n, ∀ t : ChordInterval,
      dist (chordFlow P t.val 0 ((u n).map (s, t))) (g.val chordStart) < δ) :
    ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ S n, ∀ t : ChordInterval,
      dist ((u n).map (s, t)) (g.val t) < ε := by
  let F : ChordInterval × M → M := fun q ↦ chordFlow P 0 q.1.val q.2
  have hF : Continuous F :=
    (chordFlow_contMDiff P hω).continuous.comp
      ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  filter_upwards [hclose δ hδ] with n hn s hs t
  let q := (t, chordFlow P t.val 0 ((u n).map (s, t)))
  let r := (t, g.val chordStart)
  have hqr : dist q r < δ := by
    change max (dist t t) (dist (chordFlow P t.val 0 ((u n).map (s, t)))
      (g.val chordStart)) < δ
    rw [dist_self, max_eq_right dist_nonneg]
    exact hn s hs t
  have hq : F q = (u n).map (s, t) := by
    change chordFlow P 0 t.val (chordFlow P t.val 0 ((u n).map (s, t))) = _
    rw [chordFlow_trans P hω, chordFlow_self]
  have hr : F r = g.val t := chord_eq_flow P hω g t
  rw [← hq, ← hr]
  exact hδF hqr

end JainFirst.Floer.V4
