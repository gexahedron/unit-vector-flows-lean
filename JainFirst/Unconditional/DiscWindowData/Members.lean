module

public import JainFirst.Unconditional.DiscWindowData.General
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary

/-!
# Statement B: every member and stage, round target at the boundary times

For a member `P` of `OrdinaryStageFamily G φ a F aL`, a stage `s` and `t₀ ∈ {0, 1}`, the general
statement `discWindowDataConverges (P.data s)` has target structure the structure of `P.data s` at
the time `t₀`, which is the round structure `potentialProductStructure (Dart E)` by the proved
`roundBoundaryData` (action `ordinary-stage-data--round-boundary-data`).
-/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DiscWindowData

open JainFirst.Floer JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- The structure of a stage datum of a member at a boundary time is the round structure. -/
theorem memberBoundaryStructure (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (fun (_ : ℂ) (y : Dart E → UnitSphere) ↦
        (P.data s).complexStructure.tangentEndomorphism (t₀, y)) =
      fun _ y ↦ (V4.potentialProductStructure (Dart E)).toEndomorphism y := by
  funext _ y
  exact roundBoundaryData G φ a F aL P s t₀ ht₀ y

/-- **Action `equation-convergence--disc-window-data` (B).** -/
theorem memberDiscWindowDataConverges : MemberDiscWindowDataConverges G φ a F aL := by
  intro P s dseq r locus t₀ ht₀ hL hcol
  have h := discWindowDataConverges (P.data s) dseq r locus t₀ hL hcol
  rwa [memberBoundaryStructure G φ a F aL P s ht₀] at h

end JainFirst.Unconditional.DiscWindowData
