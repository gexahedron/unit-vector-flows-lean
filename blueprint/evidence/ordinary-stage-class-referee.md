# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## First referee: the four ordinary-stage-data actions

Source: `research/agents/ordinary_stage_data/referee/REPORT.md`

## Referee report on the statements of `ordinary-stage-data` (agent `osd-referee`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee could not write files other than
scratch). Refereed object: `JainFirst/Unconditional/OrdinaryStage/Interfaces.lean` at sha256 `7c288509…`.
Scratch evidence in this folder: `ScratchNonempty.lean` (proves `OrdinaryStageData G φ` in about 40 lines, standard
axioms), `ScratchTransport.lean` (the final-frame structure at t=0 equals `φ₁_*J₀` whenever `J(0,·) = J₀`), logs
`scratch1.log`, `scratch2.log`.

### Verdicts

| Action | Lean statement | Verdict |
|---|---|---|
| `ordinary-stage-data` | `OrdinaryStageData` | NOT FAITHFUL to the current blueprint wording: the Lean proves that a class of families is nonempty; the blueprint says one family P is chosen. The Lean design is right; the blueprint must be reworded. |
| `--round-boundary-data` | `RoundBoundaryData` | FAITHFUL WITH WORDING CHANGE |
| `--transported-boundary-data` | `TransportedBoundaryData` | FAITHFUL WITH WORDING CHANGE. Right boundary, right direction, push-forward. Equivalent, stage by stage, to the round boundary values. |
| `--chord-finiteness` | `ChordFiniteness` | FAITHFUL WITH WORDING CHANGE. It is exactly the `StageCounts` carrier. "Selected P" must become "every member". |

No statement is false. None is vacuous or self-contradictory for any graph.

### Wording proposed by the referee

**`ordinary-stage-data`**
- Statement: "For one height axis family a whose time-one image of L_V is transverse to every stage brane, and for
  every local packet (F, aL) with 0<ε<π, the class 𝒫(a,F,aL) is nonempty. A member P has: P(∅) = the vertex product
  of F.data aL; P(univ) with zero Hamiltonian if L_V∩L_E=∅; at every other stage, the common height Hamiltonian H_a;
  for s≠∅, J₀ at t=0 and t=1; at every height stage, J₀ near the chord graphs of every stage. The interior J of the
  height stages is free."
- Assumptions: "P denotes a member of 𝒫 for the fixed a of this node and the packet produced by the local selector
  after a is fixed (cap β(a)). This node selects no member. The member used by all count fields is selected inside 𝒫
  by `mixed-regularity`, which must include every genericity requirement on P. Statements before that selection hold
  for every member; statements after it are about the selected member. The base stage is fixed and is handled by the
  selected local packet."
- Evidence: "`OrdinaryStageData` = the transverse-test-image selector together with class nonemptiness. The
  nonemptiness witness has constant J₀ at every height stage and is not claimed regular. No regularity, strip
  finiteness, weight or end estimate is established."
- Reword `mixed-regularity` to: "There is a member P of 𝒫(a,F,aL) such that every relevant all-index ordinary strip
  of P has surjective derivative."

**`--round-boundary-data`** — Statement: "Every member has J(t,·)=J₀ on all of M at t=0 and t=1, at every stage
including ∅." Evidence: "For s≠∅ this is the defining field `boundary_round` (the manuscript's own requirement, tex
762). For ∅ it is `varying-vertex-data--round-time-boundary` carried through the vertex product."

**`--transported-boundary-data`** — Statement: "For every member and stage, the final-time frame of P(s) has zero
Hamiltonian, lower brane φ₁(L_V) where φ₁ is the time-one map of P(s), and upper brane Y_s. Its boundary structures
are φ₁_*J₀ at t=0 and J₀ at t=1." Evidence: "Equivalent to round-boundary-data by the definitions of
`chordFinalFrameData` and `roundDiscHamiltonianPushACS`. It says nothing about the initial-time frame, disc classes,
disc characters or regularity on the image brane."

**`--chord-finiteness`** — Statement: "For every member and every stage, the complete carrier
HamiltonianChord(P s; L_V, Y_s) — the generator type of `StageCounts G s` — is finite." Evidence: height stages from
the genericity of a via `finite_chords_of_nondegenerate_endpoints`; ∅ from `height-chords` and
`split-chords--finite`; disjoint final stage empty. "This is not the reference finiteness `hfinite` that the
compatible-core theorems need at ∅ and `univ`."

### Findings

#### HIGH

**H1. No family P is chosen, yet the blueprint says it is.** Recorded as proved under the current wording, this
misleads readers of about 19 downstream nodes. The Lean statement is existence of generic axes and nonemptiness of a
class; the nonemptiness is trivial; the only non-definitional input is the proved selector
(`SimultaneousHamiltonianImage.lean:98`). The manuscript fixes stage data together with regularity (tex 777–790;
"Use split regular data", tex 3158). The class contains members with no known regularity (the constant-J₀ member).
So `mixed-regularity` as worded ("for the single selected stage family P") cannot be proved for an arbitrary member;
it has to become the selector of P. Nodes that say "same selected P" and come before that selection must read
"every member" (small-energy, equation-convergence*, degree-energy-bound, the mixed-regularity sub-nodes,
joint--base-*, joint--final-hamiltonian, pair-square--*, continuation-data); nodes after it (strip-compactness*,
strip-gluing--*, target) must read "the selected member". The class reading itself is the honest one: regularity
needs a generic interior J, and nobody can prove a generic choice at this node. Also: the packet (F, aL) is
universally quantified; the packet used downstream must be selected after a, with cap β(a); the blueprint arrow
`ordinary-stage-data → varying-vertex-data` suggests the reverse order.

#### MEDIUM

**M1. `ends_round` freezes more than the manuscript and more than the label-pair precedent.** Each height-stage
datum equals J₀ near the chord graphs of all 2^|E| stages, not only its own. The manuscript's stage paragraph fixes
only the time-boundary values (tex 758–763). The label-pair version (`RoundGraphChordGraphNeighborhoods`,
`RoundGraphRelativeTailC1.lean:112–115`) is per pair. Cause: the consumer signature
(`MixedStageCompatibleCoreFredholm.lean:102–108`, `exists_mixedStageCompatibleCore_uniform_normalizedEndC1`); the
Fredholm body uses the hypothesis only at the strip's own stage (:185). Not false: the neighbourhood is existential
and can be small. But `mixed-regularity--admissible-perturbation-region` must then prove an escape lemma for the
union of all stages' chord graphs. Fix: record this in the parent's assumptions and in that node, or weaken the field
to the own stage and add a per-stage variant of the consumer theorems.

**M2. The three sub-actions carry no content of their own.** Round boundary for s≠∅ is the projection of a field
(honest: the manuscript requires it); the only content is ∅. Transported boundary data is a definitional corollary.
Chord finiteness at height stages follows from the class index `axes_generic`. The evidence must say this.

**M3. The base stage is completely frozen**, including its interior J; `mixed-regularity` has no freedom at ∅. The
compatible-core theorems exclude ∅. This is the manuscript's split-regular choice (tex 3158), not a defect; but
downstream "every … of P" silently includes ∅, which must be handled by the local packet and product lemmas that do
not exist yet. State this in the parent's assumptions.

**M4. Blueprint `needs` do not match what the statements rest on** (table below).

#### LOW

- **L1.** The `Nonempty E →` premise of `OrdinaryStageFamilyNonempty` is unnecessary (if E is empty then V is empty
  and the fields do not clash) and its docstring is wrong. Harmless: the consumer supplies `[Nonempty E]`.
- **L2.** Docstring overclaim ("fix only what the manuscript fixes"): the manuscript does not fix the Hamiltonian
  and roundness near chords is not part of its stage data. A common H_a is a legitimate strengthening.
- **L3.** The parent bundles two conclusions. Either state one existence
  `∃ a, GenericHeightAxes G φ a ∧ ∀ {ε} F aL, 0<ε → ε<π → Nonempty (OrdinaryStageFamily …)` or attribute the choice
  of axes to `transverse-test-image`.
- **L4.** `TransportedBoundaryData` covers only the final-time frame (matches tex 803–808 and the current consumer);
  the initial-time frame is only the optional `InitialFrameTransportedBoundaryData`; the disc-character transport
  (tex 746–747) is not included. Either say "final-time frame" in the statement, or add the initial frame.
- **L5.** `GenericHeightAxes` demands nondegeneracy of H_a at ∅ and at univ, where no member uses H_a; justified by
  the compatible-core theorems' `hnd`, `hfinite` at all stages; the reason should be stated.
  `mixed-regularity--selected-weight` needs `CompatibleCoreReference` (from the parent's a), not `--chord-finiteness`.
- **L6.** The `files` fields of the four nodes should point to the new modules.

### Answers to the brief's questions

- Smuggling: no field is a nontrivial claim stored as data; `axes_generic` is a hypothesis on the index, proved
  separately; `base`, `height`, `final_zero`, `boundary_round` are choices; `final_zero` is verbatim
  `FiniteCountWitness.finalHamiltonian`. No hypothesis restates a conclusion. The sub-actions are emptied by
  definition (M2).
- Frozen versus free: fixed and needed fixed — H, boundary J, zero Hamiltonian at a disjoint final stage. Free and
  needed free — interior J at height stages (matches the label-pair selection). Over-frozen — round ends at all
  stages (M1), the whole base datum (M3). Free but needed fixed — the packet (F, aL) and the weight δ.
- Consistency: all fields consistent, including E empty; `HeightStage` excludes exactly the disjoint final stage;
  `GenericHeightAxes` is satisfiable for every graph.

### Blueprint `needs` versus what the statements rest on

| Action | Blueprint `needs` | Listed but not used | Used but not listed |
|---|---|---|---|
| `ordinary-stage-data` | pairs, varying-vertex-data | `pairs` (only its zero-if-disjoint convention is copied); `varying-vertex-data` (the statement quantifies over every packet) | `transverse-test-image` |
| `--round-boundary-data` | parent | — | `varying-vertex-data--round-time-boundary`, `local-factor-presentation--coordinates` |
| `--transported-boundary-data` | parent, round-boundary | — | `transverse-test-image--zero-h-final-frame`, `round-minimal-disc-charts--pushed-round-structure` (definitions only) |
| `--chord-finiteness` | parent, finite-generators | the object of `finite-generators` (only its general lemma is used) | `height-chords`, `split-chords--finite`, `intersection` |

Consumer-side mismatch: `mixed-regularity--selected-weight` lists `--chord-finiteness`, but its theorem needs the
reference nondegeneracy and finiteness of H_a at every stage, which comes from the parent's a.


---

## Second referee: the four adjacent count-field actions

Source: `research/agents/ordinary_stage_data/referee2/REPORT.md`

## Second referee report: four adjacent actions (agent `osd-referee2`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message. Compiled evidence in this folder:
`Referee2Fit.lean` (sha256 `67dcd336…`), log `Referee2Fit.log`, exit 0.

### Result

All four actions can be recorded as proved, but only with new wording. The Lean theorems are exact, compile against
the real consumers with no conversion, and use only the three standard axioms. For three of the four the content is
the definition of the class `OrdinaryStageFamily`, and the old records hid that.

Compiled fit:
- the binder types `hH`, `hJ` of `GraphNativeCount.lean:27-34` (with `D := fun _ ↦ F.data aL`, `c := 0`,
  `P := P.data ∅`) and the type of `FiniteCountWitness.finalHamiltonian`, copied word for word, are proved by the
  bare theorems;
- `nativeBaseCounts … (baseHamiltonian … P) (baseComplexStructure … P)` elaborates; `baseNonempty … P` has type
  `Nonempty (stage ∅).Gen` for `nativeBaseCounts` and for `canonicalStageCounts G φ ∅ (P.data ∅) …`;
  `nativeBaseCounts … = canonicalStageCounts … ∅ …` by `rfl`; `nativeBaseCounts_matrixOver_zero` accepts the two
  theorems as `hH`, `hJ`;
- a complete `FiniteCountWitness G f` for one member in the endpoint's classical setting uses
  `baseNonempty` and `finalHamiltonian` with no conversion; axioms `[propext, Classical.choice, Quot.sound]`.

### Verdicts

| Action | Verdict | What the proof is |
|---|---|---|
| `joint--base-hamiltonian` | ACCURATE WITH WORDING | field `base` + the `rfl` readout `vertexProductStripData_hamiltonian`; exact equality with constant 0; no factorization of an independently chosen datum is proved |
| `joint--base-complex-structure` | ACCURATE WITH WORDING | field `base` + `vertexProductStripData_structure`; dart-by-dart form, exactly the consumer's `hJ` |
| `joint--final-hamiltonian` | ACCURATE WITH WORDING | the field `final_zero`, word for word `FiniteCountWitness.finalHamiltonian`; a clause of the proved parent |
| `joint--base-nonempty` | ACCURATE WITH WORDING | real but short content: `nonempty_nativeBase_chords` with `hH := baseHamiltonian` and one local chord per vertex from `prescribedHeightChordEquiv` and `nativeLabelChordEquiv` |

The statements, assumptions and evidence to record are those written into `blueprint_apply_joint.py` (`EDITS`),
taken from the referee's proposals.

### Findings

- **H1.** A status flip alone would be inaccurate: the old records speak of "the selected P" and their evidence
  contradicts the new route. Statements, assumptions and evidence must be replaced.
- **M1.** Three actions are true only by definition; titles ("Factor …", "Impose …") suggest geometric work. The
  burden moved into the class definition and into `mixed-regularity`: P(∅) is completely fixed, so its regularity
  must come from the local datum, and the final Hamiltonian must stay zero. The evidence must say this.
- **M2.** `joint--base-nonempty` lacks the prerequisite `height-chords`.
- **M3.** The vertex-product construction (`GraphVertexProductData.lean`) has no blueprint node; cite it.
- **M4.** `files` listed only the consumers; add the proof files.
- **L1.** The proof files were not committed at the time of the review.
- **L2.** Say "the one selected local datum at every vertex" (the Lean uses `F.data aL` at every vertex).
- **L3.** The relabelling `nativeLabelChordEquiv` has no node; cite it.
- **L4.** Under the project's pruning rule these actions restate clauses of the proved parent; their justification
  as separate nodes is the exact shape the consumers need. Keeping or merging them is the user's call.

### `needs` versus use

- base-hamiltonian, base-complex-structure: `varying-vertex-data` is not used (the theorems hold for all F, aL);
  harmless provenance.
- final-hamiltonian: `pairs--disjoint-convention` is provenance only.
- base-nonempty: uses all listed inputs plus `height-chords` (was missing).
