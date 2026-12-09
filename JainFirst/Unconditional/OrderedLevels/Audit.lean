module

public import JainFirst.Unconditional.OrderedLevels.Main

/-!
# Ordered principal levels: audit

* Enforced three-axiom guards for every public theorem of `Nondegenerate.lean`, `NoConcentration.lean`,
  `Main.lean` and of this module.
* Hypothesis-free `example`s: the packages P1, P2, the general form, the consumer export and the action, the last
  two also written out in full (so the proved statement is visible here, not only its name), and the two required
  cases `k = 1`, `k = 2`.
* Non-vacuity with content: the empty level family exhausts no sequence with a window of positive mass
  (`not_levelsExhaust_empty`); hence for every member, weight and index, every constant sequence of a strip with the
  retained index and a window of positive mass has at least one ordered principal level, and the level cost is at
  most the bound (`orderedPrincipalLevels_constant_pos`). The same holds for the consumer export
  (`orderedSelectedProfiles_constant_pos`), where moreover every level comes with its selected profile, whose
  concentration set lies in the closed strip and which is essential (a concentration point or a nonstationary
  filled strip).
-/

@[expose] public noncomputable section

open Filter Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.OrderedLevels

open JainFirst.Floer JainFirst.Pairwise JainFirst.StripCompactness JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.EquationPassage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-! ## Non-vacuity of the exhaustion clause -/

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord A L₀ L₁}

/-- **The empty level family exhausts no sequence with a window of positive mass.** If infinitely often (here:
always) some radius-`2` window carries mass at least `η > 0`, then no family of zero levels satisfies
`LevelsExhaust`. -/
theorem not_levelsExhaust_empty {u : ℕ → Strip A x y} (c : Fin 0 → ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ n, ∃ r, η ≤ (u n).longitudinalWindowMass r 2) : ¬ LevelsExhaust u c := by
  intro h
  obtain ⟨R, -, hR⟩ := h η hη
  obtain ⟨n, hn⟩ := hR.exists
  obtain ⟨r, hr⟩ := hpos n
  exact (not_lt.2 hr) (hn r fun i ↦ i.elim0)

end General

/-! ## The statements, with no hypothesis -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- P1 with no hypothesis. -/
example : StageNondegenerate G φ a F aL := stageNondegenerate G φ a F aL

/-- P2 with no hypothesis. -/
example : ProfileNoConcentration G := profileNoConcentration G

/-- The general form (every stage, the base stage included) with no hypothesis. -/
example : MemberOrderedLevels G φ a F aL := memberOrderedLevels G φ a F aL

/-- The consumer export with no hypothesis. -/
example : OrderedSelectedProfiles G φ a F aL := orderedSelectedProfiles G φ a F aL

/-- The action with no hypothesis. -/
example : OrderedPrincipalLevels G φ a F aL := orderedPrincipalLevels G φ a F aL

/-- The action, written out in full. -/
example : ∀ (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) (k : ℤ),
    ∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = k) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) (Z : Fin N → Finset ℂ)
        (v : Fin N → ℂ → Dart E → UnitSphere), (N : ℝ) * χ ≤ B ∧
        StrictMono σ ∧
        ((∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
          ∀ᶠ n in atTop, StrictMono fun i ↦ c i n) ∧
        (∀ i, (∃ R > (0 : ℝ), ∀ᶠ n in atTop, χ ≤ (u (σ n)).longitudinalWindowMass (c i n) R) ∧
          ((Z i : Set ℂ) ⊆ complexStrip ∧
            ∀ δ' > (0 : ℝ), WindowEnergySmall δ' (levelWindow (u ∘ σ) (c i)) (Z i)) ∧
          PrincipalLimit (P.data s) G.vertexConstraint (edgeStage s) (levelWindow (u ∘ σ) (c i)) (Z i)
            (v i)) ∧
        ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
          (∀ i, R ≤ |r - c i n|) → (u (σ n)).longitudinalWindowMass r 2 < η :=
  orderedPrincipalLevels G φ a F aL

/-- The consumer export, written out in full: the same `σ` and centres, and the selected profiles whose
concentration sets and filled strips are the exceptional sets and the limits of the levels. -/
example : ∀ (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) (k : ℤ),
    ∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = k) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        (N : ℝ) * χ ≤ B ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c
          (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) :=
  orderedSelectedProfiles G φ a F aL

/-- The two required cases: retained index one and two. -/
example (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) :
    (∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = 1) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        (N : ℝ) * χ ≤ B ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c
          (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) ∧
    (∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = 2) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        (N : ℝ) * χ ≤ B ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c
          (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :=
  ⟨orderedSelectedProfiles G φ a F aL P hw 1, orderedSelectedProfiles G φ a F aL P hw 2⟩

/-- The base stage, which has no retained index, is covered by the general form for every bounded-energy
sequence. -/
example (P : OrdinaryStageFamily G φ a F aL) : ∃ χ > (0 : ℝ),
    ∀ (x y : HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E)))
      (u : ℕ → Strip (P.data ∅) x y) (B : ℝ), (∀ m, (u m).energy ≤ B) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        (N : ℝ) * χ ≤ B ∧
        OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E)) χ u σ c
          (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) := by
  obtain ⟨χ, hχ, h⟩ := memberOrderedLevels G φ a F aL P
  exact ⟨χ, hχ, h ∅⟩

/-! ## Non-vacuity with content -/

/-- **Non-vacuity of the action.** For every member, weight and index, every constant sequence of a strip with
the retained index `k` and a radius-`2` window of positive mass has at least one ordered principal level
(`0 < N`); in particular the level cost satisfies `χ ≤ B`. -/
theorem orderedPrincipalLevels_constant_pos (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (w : Strip (P.data s) x y),
      (fderiv ℝ (selectedSection G φ P hw hs w).chart.sectionMap 0).index = k →
      ∀ r₀ : ℝ, 0 < w.longitudinalWindowMass r₀ 2 →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) (Z : Fin N → Finset ℂ)
        (v : Fin N → ℂ → Dart E → UnitSphere), 0 < N ∧ (N : ℝ) * χ ≤ B ∧ χ ≤ B ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ (fun _ ↦ w) σ c Z v := by
  obtain ⟨χ, hχ, B, h⟩ := orderedPrincipalLevels G φ a F aL P hw k
  refine ⟨χ, hχ, B, fun s hs x y w hk r₀ hr₀ ↦ ?_⟩
  obtain ⟨N, σ, c, Z, v, hB, hO⟩ := h s hs x y (fun _ ↦ w) fun _ ↦ hk
  have hN : 0 < N := by
    refine Nat.pos_of_ne_zero fun hN0 ↦ ?_
    subst hN0
    exact not_levelsExhaust_empty (u := (fun _ ↦ w) ∘ σ) c hr₀ (fun _ ↦ ⟨r₀, le_rfl⟩) hO.2.2.2
  have hχB : χ ≤ B :=
    (le_mul_of_one_le_left hχ.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN.ne')).trans hB
  exact ⟨N, σ, c, Z, v, hN, hB, hχB, hO⟩

/-- **Non-vacuity of the consumer export.** The same, with the selected profiles: every constant sequence of a
strip with the retained index and a window of positive mass has at least one level, and every level comes with
a selected profile whose concentration set lies in the closed strip, which is essential (a concentration point
or a nonstationary filled strip) and which carries the cost `χ` on a fixed window around its centre. -/
theorem orderedSelectedProfiles_constant_pos (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (w : Strip (P.data s) x y),
      (fderiv ℝ (selectedSection G φ P hw hs w).chart.sectionMap 0).index = k →
      ∀ r₀ : ℝ, 0 < w.longitudinalWindowMass r₀ 2 →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G ((fun _ ↦ w) ∘ σ) (c i) χ),
        0 < N ∧ χ ≤ B ∧
        (∀ i, ((p i).concentration : Set ℂ) ⊆ complexStrip ∧
          ((p i).concentration.Nonempty ∨ (p i).strip.Nonstationary) ∧
          ∃ R > (0 : ℝ), ∀ᶠ n in atTop, χ ≤ w.longitudinalWindowMass (c i n) R) ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ (fun _ ↦ w) σ c
          (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) := by
  obtain ⟨χ, hχ, B, h⟩ := orderedSelectedProfiles G φ a F aL P hw k
  refine ⟨χ, hχ, B, fun s hs x y w hk r₀ hr₀ ↦ ?_⟩
  obtain ⟨N, σ, c, p, hB, hO⟩ := h s hs x y (fun _ ↦ w) fun _ ↦ hk
  have hN : 0 < N := by
    refine Nat.pos_of_ne_zero fun hN0 ↦ ?_
    subst hN0
    exact not_levelsExhaust_empty (u := (fun _ ↦ w) ∘ σ) c hr₀ (fun _ ↦ ⟨r₀, le_rfl⟩) hO.2.2.2
  have hχB : χ ≤ B :=
    (le_mul_of_one_le_left hχ.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN.ne')).trans hB
  refine ⟨N, σ, c, p, hN, hχB, fun i ↦ ⟨(p i).concentration_subset, (p i).essential,
    (p i).radius, (p i).radius_pos, (p i).window_mass⟩, hO⟩

end Members

end JainFirst.Unconditional.OrderedLevels

/-! ## Axiom guards -/

/-- info: 'JainFirst.Unconditional.OrderedLevels.stageNondegenerate_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.stageNondegenerate_base

/-- info: 'JainFirst.Unconditional.OrderedLevels.stageNondegenerate_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.stageNondegenerate_height

/-- info: 'JainFirst.Unconditional.OrderedLevels.stageNondegenerate_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.stageNondegenerate_final

/-- info: 'JainFirst.Unconditional.OrderedLevels.stageNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.stageNondegenerate

/-- info: 'JainFirst.Unconditional.OrderedLevels.exists_closedBall_strip_setIntegral_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.exists_closedBall_strip_setIntegral_lt

/-- info: 'JainFirst.Unconditional.OrderedLevels.nativeSelectedStripProfile_noConcentrationOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.nativeSelectedStripProfile_noConcentrationOff

/-- info: 'JainFirst.Unconditional.OrderedLevels.profileNoConcentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.profileNoConcentration

/-- info: 'JainFirst.Unconditional.OrderedLevels.memberOrderedLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.memberOrderedLevels

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedSelectedProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedSelectedProfiles

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels

/-- info: 'JainFirst.Unconditional.OrderedLevels.not_levelsExhaust_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.not_levelsExhaust_empty

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels_constant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedPrincipalLevels_constant_pos

/-- info: 'JainFirst.Unconditional.OrderedLevels.orderedSelectedProfiles_constant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.orderedSelectedProfiles_constant_pos
