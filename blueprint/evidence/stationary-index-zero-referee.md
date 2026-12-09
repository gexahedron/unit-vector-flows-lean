# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--stationary-index-zero

Source: `research/agents/weight_actions/stationary/referee/REPORT.md`

## Statement referee report: `mixed-regularity--stationary-index-zero` (proposed) and the disc-face implication

Referee agent `siref` (independent of the authors), 5 Dec 2026. The referee's own write of this file was refused by
the harness; the coordinator transcribed the report from the referee's final message without changing its content.
The section "Applied by the coordinator" at the end is the coordinator's and not part of the referee's report.

Checked against `origin/main` 32badae; all of `research/agents/weight_actions/edits_stationary.py` was read.

**Verdict: ACCURATE WITH WORDING.** The Lean proves what the new action says, for every member. The implication is
exactly "class = stationary class + Maslov-two disc class ⇒ retained index two", on both sides. Changes M1–M3 are
required; L1–L6 are recommended.

### Build receipts and the referee's check

**Proof builds.** The dfs/dfa receipts in `checks/leanq-receipts.jsonl` are strict builds with exit 0, and their
source hashes equal the current files: Interfaces (dfs, 14:20, 49664ce4, same as the origin/main blob),
StationaryIndexZero (dfa, 14:50, 1a96c53e), ClassIndexTwo (dfa, 14:52, 2f5373df), Main (dfa, 14:52, 0f7236ae),
Audit (dfa, 14:54, ab022739; 18 enforced three-axiom guards).

**The check.** `research/agents/disc_face_index/referee/siref_Check.lean`, run with `leanq.py check --agent siref
--memory-mb 8192`: strict, exit 0. Receipt 2026-12-05T15:03:23, sha cc8b3f8264ee, 27.8 s. Log:
`research/agents/disc_face_index/referee/siref_check.log`. It has eight enforced three-axiom guards, five on the
referee's theorems and three on `stationaryRetainedIndexZero`, `stationaryRetainedBijective` and
`upperDiscFaceClassIndexTwo`. It proves:

1. **`siref_hypotheses_satisfiable`.** For `Nonempty E` there are generic axes and a cap ε > 0 such that, for every δ
   in (0, ε) and every packet with 0 < εL < π, the class is nonempty and every member has `StageWeight G φ P δ`.
2. **`siref_energy_bound_shape`.** `stationaryRetainedIndexZero` discharges the index hypothesis of
   `nativeSelectedStage_fixedIndex_uniform_energy_bound` (degree-energy-bound) at k = 0, with no conversion and with
   this file's own `Fact (1 ≤ 4)` instance. So it is the same `selectedSection` and the same expression.
3. **`siref_absolute_index` (content).** At a chord z, every `u : Strip (P.data s) z z` has retained index equal to
   `mixedStageClosedDeterminantMaslov` of its closed difference with the stationary strip.
4. **`siref_lower_disc_face` (content).** A strip with class `class c₀ + disc(a)` has index 2, has energy exactly 2π,
   and is not the stationary strip.
5. **`siref_lower_hyp_is_disc_class`.** The class hypothesis is equivalent to `class g = disc(a)`, because the
   stationary class is 0.

### 1. Package A against the proposed statement

**It matches.** `StationaryRetainedIndexZero` (`DiscFaceIndex/Interfaces.lean:83–88`) quantifies over every axes,
packet, member P, δ with `StageWeight G φ P δ`, stage s ≠ ∅, chord pair i o, and strip u with `¬ u.Nonstationary`.
Its conclusion is `(fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index = 0`. That is the literal
shape of `nativeSelectedStage_chart_index_sub_eq_maslov` (`Pairwise/NativeSelectedStageRelativeIndex.lean:51–60`) and
of degree-energy-bound (`NativeSelectedStageEnergyBound.lean:76–84`). It is proved with no hypothesis (`Main.lean:47`).

**No regularity selection is needed.** `stationaryRetainedLinearizationInvertible`
(`StationaryIndexZero.lean:255–269`) uses only `P.height` and `P.ends_round`; `hw.1`, and the first part of the
pair-admissibility clause of `StageWeight`. The only non-height stage with s ≠ ∅ is the full stage with disjoint final
supports, which has no chords (`hw.2.2`).

**The proof.** `:65–233` repeats `surjective_linearization_of_not_nonstationary`
(`StageRegularity/Stationary/Main.lean:78`). It ends with `C.linearization = t ∘ L ∘ e⁻¹` (`:225–233`), where `L` is
the invertible model (`:222–223`, from the weight's end-model clause `hinv`) and `e, t` come from `frameConjugacy`
(`:94`). Exported: `IsInvertible` of the fderiv (`:274`), `Bijective` (`:285`), and index 0 (`:297`, via
`index_eq_zero_of_bijective`). The index is TauCeti's algebraic index, finrank ker minus finrank coker. For a
bijective map this is the genuine Fredholm index 0.

**Non-vacuous.** The weight and the member are satisfiable (check 1). At every chord, the actual stationary strip
qualifies (`Audit.lean:156–166`; `chordStationaryStrip_not_nonstationary`, `StationaryIndexZero.lean:307`). A chord
need not exist. There is none at the full stage with disjoint final supports, and no proved action supplies one at a
given height stage. At a chordless stage the statement is vacuous.

### 2. Package B

**It is exactly the stated implication, on both sides.** `LowerDiscFaceClassIndexTwo` and
`UpperDiscFaceClassIndexTwo` (`Interfaces.lean:93–112`, proved at `Main.lean:52` and `:57`) say: for every member, δ
with `StageWeight`, s ≠ ∅, chord z, fibre element a and strip `g : Strip (P.data s) z z`, `class g = class c₀ +
disc(K s, false/true, a.1.val)` implies index 2. Lower side: a is in the Maslov-two evaluation fibre of
`potentialProductStructure` at z(0) on the vertex brane (`mixedStageDiscMaslov G φ none`). Upper side: the same at
z(1) on the stage brane (`mixedStageDiscMaslov G φ (some s)`).

**Proof** (`ClassIndexTwo.lean:100–131`): the relative index formula; the closed difference is the disc (`:52–75`);
Maslov number 2 from the fibre's subtype (`:84–85`); the index of c₀ is 0, by package A. Only `a.1` (the class and
its Maslov number) is used, not the disc `a.2`.

**Satisfiability.** The fibre hypothesis is satisfiable: the vertex fibre has exactly 3|V| elements
(`graphVertexNativeMaslovTwoFibre_card`, `Pairwise/GraphVertexNativeMaslov.lean:133`; its artifact is not built, so
this was not compiled). The class hypothesis is not known to be satisfiable. No proved action supplies a strip from z
to z in the class c₀ + disc(a). By check 4 such a strip would have energy 2π, the disc area. So the implication may
be vacuous at present.

**Recording it only as evidence of the Open disc-face-index is right.** The action's statement is about the genuine
smoothings of the correction family, and these have no Lean object. No action concludes their class identity. The
remaining obligation is exactly that family and the class of each smoothing. The supplied-family form
(`discFaceIndexFor_of_lower/upperSmoothingClass`, `Main.lean:64–81`) shows nothing else remains.

### 3. Node policy and arrows

**Package A should be its own proved node.** It is a self-contained statement about different objects (all
stationary strips of all stages s ≠ ∅), and it is proved outright. It is a named prerequisite of the chosen proof of
disc-face-index, whose assumptions say "The stationary main has its same-Q realized full index zero". The manuscript
says the same: s2 tex lines 2750–2758, "Thus the stationary strips are regular of index zero". Putting it into
`mixed-regularity` would add a second conclusion to that action, which exports only "onto". It is not a duplicate: at
stationary strips it is strictly stronger than the stationary clause of `mixed-regularity`.

**Consumers.** `local-index-gluing--disc-face-index` needs it. `uniform-right-inverse` does not need it: a right
inverse at the face needs the strip side to be onto, which `mixed-regularity` supplies. Add no arrow, but its
evidence becomes stale (M3). No other active record relies on it.

**Inputs of the new node.** `mixed-regularity--selected-weight` and `mixed-regularity--selected-physical-section` are
right. Add `ordinary-stage-data`: the proof uses `P.height` and `P.ends_round`, and the sibling records list it. Add
no arrow from `mixed-regularity`. Its selection statement is not used, only lemmas from its files (`frameConjugacy`,
`Stationary/ConstantFrame.lean`).

**Proposed arrows.** Both are right: new node → disc-face-index; `local-index-gluing--proper-stage` →
disc-face-index (used at `ClassIndexTwo.lean:108` and `:126`).

**Existing arrows of disc-face-index.** `round-minimal-disc-charts` stays: it identifies the face discs, and the
fibres used are exactly the ones it covers. `disc-index` and `strip-fredholm` should go. The record itself says the
route does not use them, and they stay in the graph through `local-index-gluing--proper-stage`, which needs both.

### 4. Required changes

**M1 — disc-face-index evidence** (replace entries; the old sentences match the committed record exactly once).

1. Replace "No gluing theorem is needed for the index itself: with that class identity, the relative index formula of
   local-index-gluing--proper-stage would give retained index two (survey argument, not formalized) for P(s), s ≠ ∅,
   once the stationary strip is known to have retained index zero (its linearization is conjugate to an invertible
   model in the proof of mixed-regularity; not exported)." by "No gluing theorem is needed for the index itself: with
   that class identity, the relative index formula of local-index-gluing--proper-stage and the retained index zero of
   the stationary strip (mixed-regularity--stationary-index-zero) give retained index two for P(s), s ≠ ∅ (proved as
   an implication; see the update of 5 Dec below)."
2. Replace "Lean shapes, none proved: StationaryRetainedIndexZero, LowerDiscFaceClassIndexTwo,
   UpperDiscFaceClassIndexTwo, DiscFaceIndexFor and the missing inputs LowerDiscFaceSmoothingClass,
   UpperDiscFaceSmoothingClass (JainFirst/Unconditional/DiscFaceIndex/Interfaces.lean)." by "Lean shapes
   (JainFirst/Unconditional/DiscFaceIndex/Interfaces.lean): StationaryRetainedIndexZero, LowerDiscFaceClassIndexTwo
   and UpperDiscFaceClassIndexTwo are proved; DiscFaceIndexFor for the genuine family and its missing inputs
   LowerDiscFaceSmoothingClass, UpperDiscFaceSmoothingClass are not."
3. Replace "The inputs disc-index and strip-fredholm are not used by this route; it would use
   local-index-gluing--proper-stage, mixed-regularity and a class-addition action for disc-face corrections, which
   does not exist yet." by "The route uses local-index-gluing--proper-stage, mixed-regularity--stationary-index-zero
   and a class-addition action for disc-face corrections, which does not exist yet; disc-index and strip-fredholm
   enter only through local-index-gluing--proper-stage."

**M2 — disc-face-index inputs.** Remove `disc-index` and `strip-fredholm`.

**M3 — uniform-right-inverse evidence.** Replace "At a stationary strip — the strip side of a minimal-disc face — the
retained linearization is onto (stationaryRetainedRegular,
JainFirst/Unconditional/StageRegularity/Stationary/Main.lean); its proof conjugates it to the invertible constant end
model, so invertibility is available there although it is not exported." by "At a stationary strip — the strip side
of a minimal-disc face — the retained linearization is onto (stationaryRetainedRegular,
JainFirst/Unconditional/StageRegularity/Stationary/Main.lean) and invertible
(mixed-regularity--stationary-index-zero: stationaryRetainedLinearizationInvertible,
JainFirst/Unconditional/DiscFaceIndex/StationaryIndexZero.lean)." Add no new arrow.

**L1 — new node, statement.** "For every member P of the class 𝒫(a, F, aL) of ordinary-stage-data, every δ with
StageWeight(P, δ) (in particular the retained weight of mixed-regularity--selected-weight), every stage s ≠ ∅, every
chord pair of P(s) and every stationary strip u of P(s) between them (one that is not nonstationary; the stationary
strip at each chord of P(s) is one), the linearization of the retained completed physical section Cᵤ of
mixed-regularity--selected-physical-section — its derivative at the centre, from the weight-δ completion W^{1,4}_δ of
its moving trace planes to L⁴, equal to the derivative at zero of the retained chart — is invertible (a continuous
linear equivalence, in particular bijective); hence its index, in the shape used by degree-energy-bound and
local-index-gluing--proper-stage, is zero. The full stage with disjoint final supports has no chords. Nothing is
claimed for P(∅)."

**L2 — new node, assumptions.** "Finite graph G with incidence enumeration φ; any member P (no regular member is
selected) and any δ with StageWeight(P, δ). At the height stages the proof uses only the height Hamiltonian and the
round chord ends of the member and the clause of StageWeight that the constant round end model at the input chord is
invertible at δ. Stages s ≠ ∅ only, where the retained sections exist; at a stage without chords the statement is
vacuous. The operator is the same retained object as in mixed-regularity, degree-energy-bound and
local-index-gluing--proper-stage; nothing is re-selected."

**L3 — new node, inputs, files and checks.** Add `ordinary-stage-data` to the inputs. Add
`JainFirst/Unconditional/StageRegularity/Stationary/ConstantFrame.lean` to the files. Replace the check on
`stationaryRetainedRegular`, which the proof does not use, by one on `stationary_straightened_eq` (ConstantFrame.lean;
"Height Hamiltonian; a strip that is not nonstationary.").

**L4 — disc-face-index appended evidence.** Replace "an element of the Maslov-two evaluation fibre on the vertex
brane or on the stage brane" by "an element of the Maslov-two evaluation fibre on the vertex brane at z(0) or on the
stage brane at z(1) (only its class, of Maslov number two, is used)".

**L5 — disc-face-index assumptions.** Replace "The stationary main has its same-Q realized full index zero." by "The
stationary main has its same-Q realized full index zero (for P(s), s ≠ ∅: mixed-regularity--stationary-index-zero)."

**L6 — follow-up, not part of this change.** The remaining obligation, the class of each genuine disc-face
smoothing, has no node. When it is created, an Open class-addition action for disc-face corrections (needs
`face-pregluing--disc-corrections`) should become an input of disc-face-index, as `strip-gluing--stage-class-addition`
is for the stage case.

---

### Applied by the coordinator (not part of the referee's report)

- M1, M2, M3 and L1–L5: applied with the referee's wording in the record change. L6: not done (a follow-up).
