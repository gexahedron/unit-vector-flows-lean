module

public import JainFirst.Unconditional.ContinuationPhaseNormalization.Core
public import JainFirst.Unconditional.ContinuationPhaseNormalization.SequenceRoots

/-!
# Small returns to the original physical phase

The phase is used on its own open coordinate domain.  Its only derivative
hypothesis is the normalized physical shift at the limiting representative.
The source sequence consists of continuous maps and has no derivative
hypothesis.  The normalization changes the end centre along that sequence.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPhaseNormalization

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

/-- Compact-open convergence and the original normalized phase produce small
returns on the same sequence, with the original phase domain retained. -/
theorem exists_small_returns_of_normalized_phase
    {M : Type} [TopologicalSpace M]
    (domain : Set C(Point, M)) (hDomain : IsOpen domain)
    (phase : C(Point, M) → ℝ) (hPhase : ContinuousOn phase domain)
    (u : C(Point, M)) (hu : u ∈ domain) (hzero : phase u = 0)
    (hderiv : HasDerivAt (fun r : ℝ ↦ phase (physicalTranslate (-r) u)) 1 0)
    (m : ℕ → C(Point, M)) (hm : Tendsto m atTop (𝓝 u)) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, physicalTranslate (q n) (m n) ∈ domain ∧
        phase (physicalTranslate (q n) (m n)) = 0 := by
  let T (p : ℝ × C(Point, M)) := physicalTranslate (-p.1) p.2
  have hT : Continuous T :=
    continuous_physicalTranslate.comp (continuous_fst.neg.prodMk continuous_snd)
  let U := T ⁻¹' domain
  let F (r : ℝ) (m : C(Point, M)) := phase (T (r, m))
  have hU : IsOpen U := hDomain.preimage hT
  have hCentre : (0, u) ∈ U := by simpa [U, T] using hu
  have hF : ContinuousOn (uncurry F) U :=
    hPhase.comp hT.continuousOn (fun _ hp ↦ hp)
  have hFzero : F 0 u = 0 := by simpa [F, T] using hzero
  obtain ⟨r, hr, hRoot⟩ :=
    exists_roots_tendsto_zero_of_local_continuity F hU hCentre hF hFzero hderiv m hm
  refine ⟨fun n ↦ -r n, ?_, ?_⟩
  · simpa only [neg_zero] using hr.neg
  · exact hRoot

end JainFirst.Unconditional.ContinuationPhaseNormalization
