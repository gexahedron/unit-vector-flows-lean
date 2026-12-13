module

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Write the matched complete chords as a single path list. Transport changes only
the endpoint types and preserves the actual collared areas. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

open Floer.FixedTransition

variable {i o : C(ChordInterval,M)} {n : ℕ} {X : Fin (n+1) → Layer form}

theorem Fits.path (h : Fits X i o) :
    ∃ p : Fin (n+2) → C(ChordInterval,M), p (Fin.last (n+1)) = i ∧ p 0 = o ∧
      ∀ j : Fin (n+1), (X j).output = p j.castSucc ∧ (X j).input = p j.succ := by
  let p := Fin.lastCases (motive := fun _ : Fin (n+2) ↦ C(ChordInterval,M)) i
    (fun j ↦ (X j).output)
  have he (j : Fin (n+1)) : (X j).output = p j.castSucc := by
    simp only [p,Fin.lastCases_castSucc]
  have hi : p (Fin.last (n+1)) = i := by simp only [p,Fin.lastCases_last]
  refine ⟨p,hi,(he 0).symm.trans h.1,fun j ↦ ⟨he j,?_⟩⟩
  induction j using Fin.lastCases with
  | last => exact h.2.1.trans hi.symm
  | cast j => exact (h.2.2 j).trans (he j.succ)

local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, R2), R2⟯

theorem Layer.relabel (X : Layer form) (prj : Projection) (f g : ℝ → ℝ)
    (ho : X.output = o) (hi : X.input = i) :
    ∃ w : ContinuationStrip X.data X.lower X.upper i o, w.map = X.strip.map ∧
      w.energy - collaredArea prj f g X.clock w =
        X.strip.energy - collaredArea prj f g X.clock X.strip := by
  subst i o
  exact ⟨X.strip,rfl,rfl⟩

theorem Fits.strips (h : Fits X i o) (prj : Projection) (f g : ℝ → ℝ) :
    ∃ p : Fin (n+2) → C(ChordInterval,M), p (Fin.last (n+1)) = i ∧ p 0 = o ∧
      ∃ w : ∀ j : Fin (n+1), ContinuationStrip (X j).data (X j).lower (X j).upper
        (p j.succ) (p j.castSucc), (∀ j, (w j).map = (X j).strip.map) ∧
        ∀ j, (w j).energy - collaredArea prj f g (X j).clock (w j) =
          (X j).strip.energy - collaredArea prj f g (X j).clock (X j).strip := by
  obtain ⟨p,hi,ho,hp⟩ := h.path
  choose w hw he using fun j ↦ (X j).relabel prj f g (hp j).1 (hp j).2
  exact ⟨p,hi,ho,w,hw,he⟩

end JainFirst.Unconditional.MovingEndInverse
