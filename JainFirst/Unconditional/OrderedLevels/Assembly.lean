module

public import JainFirst.Unconditional.OrderedLevels.Interfaces
public import JainFirst.Unconditional.EquationPassage.Main
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
import all JainFirst.NativeInterface.V2.Application

/-!
# Ordered principal levels: the assembly implications

The action `OrderedPrincipalLevels` (`Interfaces.lean`) follows from two named statements:

* `OrdinaryStage.StageNondegenerate` (native nondegeneracy of every stage of every member; package P1 of
  `research/agents/ordered_levels/survey/PLAN.md`), and
* `ProfileNoConcentration` (a selected profile has no concentration off its concentration set, at every positive
  threshold; package P2),

together with the proved inputs: the general selected extraction on the literal stage pair
(`GraphCoefficients.exists_actualStage_selected_strip_profiles`), chord finiteness of every stage
(`OrdinaryStage.chordFiniteness`, node `ordinary-stage-data--chord-finiteness`), `equation-convergence`
(`principalEquationPassage`) and `degree-energy-bound` (`nativeSelectedStage_fixedIndex_uniform_energy_bound`).

* `memberOrderedLevels_of_parts`: P1, P2 ⟹ `MemberOrderedLevels` (every stage, any bounded energy).
* `orderedSelectedProfiles_of_member`: `MemberOrderedLevels` ⟹ `OrderedSelectedProfiles` (degree-energy-bound).
* `orderedPrincipalLevels_of_selectedProfiles`: the consumer export implies the action.
* `orderedPrincipalLevels_of_parts`: P1, P2 ⟹ the action.
-/

@[expose] public noncomputable section

open Filter Set TauCeti Topology

namespace JainFirst.Unconditional.OrderedLevels

open JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.EquationPassage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- A selected profile keeps every field when its cost is lowered. -/
def lowerCost {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {x y : HamiltonianChord A G.vertexConstraint (edgeStage s)} {u : ℕ → Strip A x y} {c : ℕ → ℝ}
    {χ χ' : ℝ} (h : χ' ≤ χ) (p : GraphCoefficients.ActualStageSelectedProfile G u c χ) :
    GraphCoefficients.ActualStageSelectedProfile G u c χ' :=
  { p with
    window_mass := p.window_mass.mono fun _ hn ↦ h.trans hn
    concentration_mass := fun z hz r hr ↦
      (p.concentration_mass z hz r hr).mono fun _ hn ↦ h.trans hn }

/-- **Assembly.** Native nondegeneracy of every stage and the window lemma give the general extraction for
every member, every stage and every bounded-energy sequence. -/
theorem memberOrderedLevels_of_parts (hND : StageNondegenerate G φ a F aL)
    (hWin : ProfileNoConcentration G) : MemberOrderedLevels G φ a F aL := by
  classical
  intro P
  obtain ⟨δP, hδP, hPass⟩ := principalEquationPassage G φ a F aL P
  have hStage (s : Finset E) := GraphCoefficients.exists_actualStage_selected_strip_profiles G φ
    (P.data s) s (hND P s) (chordFiniteness G φ a F aL P s)
  choose χs hχs hExt using hStage
  obtain ⟨s₀, -, hmin⟩ := Finset.univ.exists_min_image χs ⟨∅, Finset.mem_univ _⟩
  refine ⟨χs s₀, hχs s₀, ?_⟩
  intro s x y u B hB
  obtain ⟨N, σ, c, hσ, hBudget, hOrder, hOrdered, hProfiles, hSmall⟩ := hExt s u hB
  have hle : χs s₀ ≤ χs s := hmin s (Finset.mem_univ s)
  let p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) (χs s₀) :=
    fun i ↦ lowerCost G hle (hProfiles i).some
  refine ⟨N, σ, c, p, (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans hBudget, ?_⟩
  dsimp only [OrderedLevelsAlong, LevelsOrdered]
  refine ⟨hσ, ⟨hOrder, hOrdered⟩, fun i ↦ ?_, hSmall⟩
  dsimp only [PrincipalLevel, LevelCarries]
  refine ⟨⟨(p i).radius, (p i).radius_pos, (p i).window_mass⟩, hWin (p i), ?_⟩
  exact (hPass s x y (u ∘ σ) (c i) (p i).concentration ((hWin (p i)).2 δP hδP)).1 _
    (p i).convergence

/-- **degree-energy-bound** turns the general extraction into the consumer export of the action: the energy
bound `B` of the fixed retained index `k` is chosen before the stage, the chords and the sequence. -/
theorem orderedSelectedProfiles_of_member (h : MemberOrderedLevels G φ a F aL) :
    OrderedSelectedProfiles G φ a F aL := by
  intro P δ hw k
  obtain ⟨χ, hχ, hM⟩ := h P
  obtain ⟨B, -, hB⟩ := nativeSelectedStage_fixedIndex_uniform_energy_bound G φ P hw k
  refine ⟨χ, hχ, B, ?_⟩
  intro s hs x y u hk
  exact hM s x y u B fun m ↦ hB s hs x y (u m) (hk m)

/-- The consumer export implies the action. -/
theorem orderedPrincipalLevels_of_selectedProfiles (h : OrderedSelectedProfiles G φ a F aL) :
    OrderedPrincipalLevels G φ a F aL := by
  intro P δ hw k
  obtain ⟨χ, hχ, B, hP⟩ := h P hw k
  refine ⟨χ, hχ, B, ?_⟩
  intro s hs x y u hk
  obtain ⟨N, σ, c, p, hB, hO⟩ := hP s hs x y u hk
  exact ⟨N, σ, c, _, _, hB, hO⟩

/-- **The action from the two packages.** -/
theorem orderedPrincipalLevels_of_parts (hND : StageNondegenerate G φ a F aL)
    (hWin : ProfileNoConcentration G) : OrderedPrincipalLevels G φ a F aL :=
  orderedPrincipalLevels_of_selectedProfiles G φ a F aL
    (orderedSelectedProfiles_of_member G φ a F aL (memberOrderedLevels_of_parts G φ a F aL hND hWin))

end Members

end JainFirst.Unconditional.OrderedLevels

/-- info: 'JainFirst.Unconditional.OrderedLevels.memberOrderedLevels_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.memberOrderedLevels_of_parts

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedSelectedProfiles_of_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedSelectedProfiles_of_member

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels_of_selectedProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels_of_selectedProfiles

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels_of_parts
