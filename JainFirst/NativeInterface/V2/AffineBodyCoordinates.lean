module

public import JainFirst.NativeInterface.V2.AffineBodyParentContinuity
public import JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.StableMarkedRigidity

/-!
The moving body charts have their actual continuous inverse coordinates.
Their three marked anchor points keep the representative normalizer fixed.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private theorem stableNormalizer_componentBodyChart {n : ℕ} (d : Domain n) (hn : 2 ≤ n)
    (t : Fin (n - 2) → ℝ) :
    stableNormalizer hn (componentBodyChart d hn t) = stableNormalizer hn d := by
  have hFrame : frameTriangle hn (componentBodyChart d hn t) = frameTriangle hn d := by
    apply domain_eq_of_angles
    funext i
    change (componentBodyChart d hn t).angle (frameIndex hn i) = d.angle (frameIndex hn i)
    apply componentBodyChart_angle_anchor
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  unfold stableNormalizer
  rw [hFrame]

private theorem stableNormalizedDomain_componentBodyChart (k : ℕ) (d : Domain (k + 2))
    (hn : 2 ≤ k + 2) (t : Fin k → ℝ) :
    stableNormalizedDomain hn (componentBodyChart d hn t) = normalizedDomainFromCoordinates t := by
  apply Subtype.ext
  apply domain_eq_of_punctures
  intro i
  rw [← stableNormalizer_puncture hn (componentBodyChart d hn t) i, stableNormalizer_componentBodyChart]
  let p : SewingParameters 0 k := (fun _ ↦ 0, t)
  exact normalizedRepresentativeSewingPatch_embed_puncture (fun _ ↦ ()) (fun _ ↦ ()) d ∅ p i

/-- The component body coordinates of a moved representative recover its
original chart parameter exactly. -/
theorem componentBodyCenter_bodyChart {n : ℕ} (d : Domain n) (hn : 2 ≤ n) (t : Fin (n - 2) → ℝ) :
    componentBodyCenter (componentBodyChart d hn t) hn = t := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      change normalizedDomainCoordinates (stableNormalizedDomain hn (componentBodyChart d hn t)) = t
      rw [stableNormalizedDomain_componentBodyChart]
      exact normalizedCoordinates_left_inv t

theorem continuous_componentBodyCenter {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun d : Domain n ↦ componentBodyCenter d hn) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      exact (normalizedDomainHomeomorph k).symm.continuous.comp (continuous_stableNormalizedDomain hn)

namespace DomainTree

variable {O : Type}

/-- Read the body parameter of each installed representative and assemble
them in the actual flattened order of this tree chart. -/
def bodyCoordinates (T : DomainTree O) (hT : T.Valid) (d : ∀ v, Domain (T.arity v)) :
    Fin T.bodyCount → ℝ := fun j ↦
  let x := T.bodyIndex.symm j
  componentBodyCenter (d x.1) (hT.1 x.1) x.2

theorem continuous_bodyCoordinates (T : DomainTree O) (hT : T.Valid) :
    Continuous (T.bodyCoordinates hT) := by
  apply continuous_pi
  intro j
  let x := T.bodyIndex.symm j
  exact ((continuous_apply x.2).comp (continuous_componentBodyCenter (hT.1 x.1))).comp (continuous_apply x.1)

/-- The simultaneous body chart has the stated continuous left inverse. -/
theorem bodyCoordinates_bodyDomains (T : DomainTree O) (hT : T.Valid) (u : Fin T.bodyCount → ℝ) :
    T.bodyCoordinates hT (T.bodyDomains hT u) = u := by
  funext j
  unfold bodyCoordinates bodyDomains
  dsimp only
  rw [componentBodyCenter_bodyChart, T.bodyIndex.apply_symm_apply j]

end DomainTree
end JainFirst.NativeInterface.V2
