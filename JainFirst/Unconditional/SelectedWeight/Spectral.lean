module

public import JainFirst.Unconditional.SelectedWeight.Interfaces
public import JainFirst.Unconditional.OrdinaryStage.Selection
import all JainFirst.NativeInterface.V2.Application

/-!
# Native spectral admissibility at the height stages, uniformly in the member

`EndSpectralRealization` (NativeInterface/V2/Strips.lean:145) depends on the datum only through its
chord flow and its structure along the chord graph. A height stage of a member has the reference
Hamiltonian (hence the reference flow and chords) and the round structure on a neighbourhood of
every chord graph, which is the reference structure. So the realization of the reference chord holds
verbatim for the member, with the same gap. The gaps come from the finite reference carrier, before
any member (`mixedStage_uniform_spectralWeight_of_nondegenerate`, MixedStageEndWeights.lean:92).
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.SelectedWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "σ" => sphereProductForm D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-- The end spectral realization of a reference chord holds, with the same gap, for the same chord
of any datum with the reference Hamiltonian and round structure near its chord graphs. -/
theorem endSpectralRealization_of_roundEnds (axes : D → Vec3) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) {s : Finset E}
    (hRound : MixedStageCompatibleCoreRoundEnds G A s) (g : mixedStageChord G A s)
    (g₀ : mixedStageChord G (mixedStageRoundData axes) s) (hg : g.val = g₀.val) {gap : ℝ}
    (h : EndSpectralRealization (mixedStageRoundData axes) B₀ (nativeStageBrane s)
      (chordFlow (mixedStageRoundData axes) 0) g₀ gap) :
    EndSpectralRealization A B₀ (nativeStageBrane s) (chordFlow A 0) g gap := by
  rw [mixedStageCompatibleCore_chordFlow_eq axes hH]
  obtain ⟨gv, gp⟩ := g
  obtain ⟨g0v, g0p⟩ := g₀
  change gv = g0v at hg
  subst hg
  obtain ⟨U, -, hGraph, hJU⟩ := hRound ⟨gv, gp⟩
  unfold EndSpectralRealization at h ⊢
  obtain ⟨h1, frame, J, F₀, F₁, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, frame, J, F₀, F₁, h2, fun t ht w ↦ ?_, h4, h5, h6⟩
  have hJt : A.complexStructure.tangentEndomorphism (t, gv (chordParameter t)) =
      (mixedStageRoundData axes).complexStructure.tangentEndomorphism
        (t, gv (chordParameter t)) := by
    rw [mixedStageRoundData_tangentEndomorphism]
    exact hJU (t, gv (chordParameter t)) (hGraph t ht)
  calc J t (frame t w)
      = frame t ((mixedStageRoundData axes).complexStructure.tangentEndomorphism
          (t, gv (chordParameter t)) w) := h3 t ht w
    _ = frame t (A.complexStructure.tangentEndomorphism (t, gv (chordParameter t)) w) := by
        rw [hJt]

/-- The reference chords of generic axes have realized end gaps above one positive bound `m`,
chosen from the finite reference carrier. -/
theorem exists_reference_spectralCap {a : D → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ m > (0 : ℝ), ∃ gap : ∀ s : Finset E, mixedStageChord G (mixedStageRoundData a) s → ℝ,
      ∀ s g, m < gap s g ∧ EndSpectralRealization (mixedStageRoundData a) B₀ (nativeStageBrane s)
        (chordFlow (mixedStageRoundData a) 0) g (gap s g) := by
  obtain ⟨m, hm, gap, hgap⟩ := mixedStage_uniform_spectralWeight_of_nondegenerate G φ
    (mixedStageRoundData a) (fun s ↦ genericHeightAxes_nondegenerate G φ ha s)
    (fun s ↦ genericHeightAxes_finite G φ ha s)
  exact ⟨m, hm, gap, fun s g ↦ ⟨(hgap s g).1.2, (hgap s g).2⟩⟩

end JainFirst.Unconditional.SelectedWeight
