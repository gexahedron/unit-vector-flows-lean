# Independent review: unconditional retained mass and original selected no-concentration

Date: 6 December 2026. Referee: `/root/mathematical_referee`.
Reviewed repository HEAD: `01351f886ffb41560615469c4fc721936a9e855e`.
The three new source files were untracked at review time. This is a source and mathematical contract review, not a claim that the new sources have compiled. No Lean source, blueprint metadata, paper text, or donor cache was edited by the referee.

## Verdict

**PASS on mathematical statement, same-witness assembly, and audit source design. Strict compiler and source-bound receipt acceptance remains required.**

The new unconditional source supplies the full existing `cross-block-bubbles--profile-bubble-mass` and `cross-block-bubbles--residual-chain-index` contracts. The selected source supplies the existing `cross-block-bubbles` action on the originally selected cylindrical members at the retained positive weight. No weakening of these actions' statements or assumptions is needed. A single genuine missing dependency must be restored: `cylindrical-test-curves--member-chords-finite` into `cross-block-bubbles--profile-bubble-mass`.

The original report recommended Conditional while the energy-index predecessor was Open. That was a chronological dependency qualification. The upstream accepted retained-member energy-index identity now discharges it, and the new sources make the discharge explicit. Do not treat either this source verdict or the earlier hosted-validation design verdict as an executed strict-build receipt.

## 1. Upstream energy-index theorem fits the original data

Read `JainFirst/Unconditional/CrossBlock/Energy/RetainedMemberEnergyIndexCore.lean`, `RetainedMemberEnergyIndex.lean`, the selected and audit sources, and the tracked independent review `blueprint/evidence/cylindrical-chain-energy-index-referee.md`.

The outgoing and incoming supplier theorems use the exact `retainedData hQ W p s b`, original lower and upper embeddings, full original chord types, and the supplied physical-family selection. The reference structures, end family, stage, end parameter, cylindrical parameter and selection remain universal. The incoming theorem adds exactly `edge ∉ s`, including the empty stage. There is no independent regularity, mass, class-conservation, index-budget or replacement-family premise.

The index is the full reference linearization index used by the mass and total-index consumers. Its equality with every certified weighted derivative follows from that same selection's `index_eq_reference` certificate, preserving the frame, tube and symbol. At the selected positive weight, the retained all-strip regularity supplies an onto certified derivative of that same index. The earlier independent upstream report includes actual strict consumer checks; this referee's present review does not replay those builds.

## 2. Unconditional retained mass and nonpositive residual index

`NativeCylindricalProfileMassUnconditional.lean` exports six theorems, three for each profile. The strong chain theorem invokes the original geometric mass construction and supplies its hEI from the upstream theorem on the exact same datum and selection. Its conclusion retains a strict subsequence and a nonempty `RetainedProfileChain` of that source subsequence. The chain's full exterior and intermediate chords, native profiles, centres, compact-window convergence and original-density mass readback remain stored in the retained chain. The original source energy bound is `c.toMatchedChain.energy + 2π ≤ (u 0).energy`.

Each residual-index theorem obtains exactly one triple `(ψ, c, hBudget)` from that strong theorem and applies `chainIndex_nonpos_of_budget` directly to `c.toMatchedChain` and the original source `u 0`. Its conclusion retains the same ψ and c, the original budget and the nonpositive total index together. It does not choose another chain through the weaker `ProfileBubbleMass` projection. No regularity or distinct-end hypothesis enters this step, and no energy or index budget is supplied by the caller.

The separate `ProfileBubbleMass` consumer theorems are correct useful projections. They do not replace the stronger theorem as evidence for the retained-profile action.

## 3. Selected exclusion uses one chain and one original selector

`NativeCylindricalProfileMassSelected.lean` defines two explicit predicates and proves their stagewise and final-selection forms.

`SelectedStageCrossIncomingNoConcentration` quantifies over each required incoming stage proof, every pair of complete original chords satisfying `CrossIncomingEnds WB`, every sequence of actual strips on that exact member, and every proof that all full physical indices equal two. Its conclusion excludes concentration of the original physical density at any source point.

`selectedStageCrossIncomingNoConcentration` extracts one retained chain c from the unconditional nonpositive-index theorem using `S.inSelect s hs b`. It then invokes `chainIndex_pos` on exactly `c.toMatchedChain`, with exactly `S.inSelect s hs b`, exactly `hRegular.2 hs`, and the distinct full chords supplied by `hCross.ne`. Its contradiction is literally the nonpositive and positive indices of that same chain. Stationary levels are not discarded: positivity follows from nonnegativity of every regular level and the nonstationary level forced by distinct exterior chords.

`SelectedStageProfileConcentrationEmpty` quantifies over every supplied `ConfinedSelectedStripProfile` in the actual full ambient embedding, retaining its original centres and arbitrary positive extraction cost. This cost is an extraction threshold, not an assumed geometric bubble-cost certificate. Its proof applies the already accepted shifted-sequence theorem with the exact member's now-proved energy-index identity and mass budget, at the same retained selection and weight. The underlying theorem translates the actual original source strips, preserves their full indices using the same hEI, and reads their original translated densities. No profile is replaced or reselected.

The final theorem calls `select_originalPacket_and_regularCylindricalMembers` exactly once. It returns unchanged β, rate, δ with the original strict bounds, F, aL, the original local packet, the packet's cylindrical-weight property, stationary and cross regularity, pStar in the prescribed open set, end-tuple and diagonal regularity, S, and bStar in every prescribed open set. It preserves all-stage regularity and appends the two conclusions for the same `S.inSelect s hs (bStar s)` and the same δ. It introduces no independent energy-index, mass or regularity premise. This closes the actual selected-data assembly rather than asserting regularity for arbitrary unselected parameters.

## 4. Supplemental audit

`NativeCylindricalProfileMassSelectedAudit.lean` directly publicly imports and imports-all both new implementation origins. It inventories declarations by actual module ownership, includes generated/private declarations, checks public visibility and nonprivate names, and requires exact declaration kinds for all eleven named public heads: six unconditional theorems, three selected theorems and two selected predicate definitions. Duplicate required heads and duplicate owner entries are rejected. The required-owner inventory has two nonempty owners, not an arbitrary namespace prefix.

Every originating declaration is inspected with recursive `collectAxioms`; only `propext`, `Classical.choice` and `Quot.sound` are accepted. It emits per-declaration, per-origin and aggregate records. The old construction/weights audit stays separate and byte-identical. Together the two audits cover four implementation origins and seventeen required public heads, comprising fifteen theorems and two definitions; actual complete declaration/private counts must come from the executed audit transcripts.

The new audit source has the correct intended acceptance semantics. A successful strict compilation of all three new roots and independent parsing of the fresh transcript remains mandatory before claiming executed acceptance.

## 5. Blueprint and acceptance boundaries

After successful strict source-bound validation, the three existing mass, residual-index and selected concentration actions can be marked Formalized without altering their statements or hypotheses. Remove obsolete `conditionalOn` fields only when all their actual inputs are Formalized. Keep the broad broken-end-weight/count/compactification actions unchanged: the source supplies mass and concentration consequences, not the topology of a compactified moduli space, gluing, collars, a full bubble inventory, a no-neck energy identity, class conservation, or the weighted boundary count. Continuation and homotopy bubbling remain separate.

The mass construction directly consumes finite complete chord carriers. Upstream appropriately dropped that unused prerequisite from the energy-index action, which removed its old ancestral path to mass. Add exactly `cylindrical-test-curves--member-chords-finite` to mass's prerequisites; the source of that prerequisite is already Formalized. No second missing prerequisite was found. Keep the catalogue and source-audit active contract synchronized. This is a structural edge repair, not an ordinary status-only edit: preserve all existing node coordinates, panel/area positions and existing edge routes, add only the required new edge, update the exact structure and lock hashes/counts, and run the unchanged blueprint validation. `build.py`'s generic freeze() regenerates the whole layout and should not be used to silently move it.

## 6. Manuscript judgment

The paragraph in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` saying a Maslov-two bubble leaves an index-zero strip suppresses the case of a broken residual chain. A local replacement is useful mathematical precision, not a finding that the surrounding compactification theorem is established by this Lean contribution. Keep the initial compactification sentence and subsequent paper boundary-count argument, replacing only the intervening energy/bubble explanation with:

```tex
Equation~\eqref{eq:fixed-index-energy} gives a common source energy $E_0$.
If bubbling occurs, retain a nonempty finite matched chain of strip
profiles $v_1,\ldots,v_k$ with the prescribed exterior generators;
stationary levels may be kept. Every nonconstant disc or sphere bubble
costs at least $2\pi$. The original-energy bound and the chain form of
\eqref{eq:relative-index-area}, with cancellation at matched intermediate
generators, therefore give
\[
 2\pi\le E_0-\sum_{i=1}^k E(v_i)
 =\pi\left(2-\sum_{i=1}^k\operatorname{ind}D_{v_i}\right).
\]
Thus the total strip index is nonpositive. Regularity makes every level
index nonnegative, and translation gives a nonzero kernel vector at every
nonconstant level, making its index positive. At least one level is
nonconstant: matching a chain of constant strips would equate the exterior
generators, which lie in different end fibres. The total index of this
same chain is therefore positive, a contradiction excluding both disc
and sphere bubbling.
```

The common lower bound suffices for both discs and spheres; no separate negative sphere-index argument is needed. The formula requires only the original-energy inequality, not equality of the source energy with a complete collection of limiting components. Formalization evidence must continue to distinguish this fixed-member concentration exclusion from the paper's broader compactification and weighted-boundary statements.

## 7. Exact source bindings

`profile-mass-referee-all-sources.json` records SHA256 for all six reviewed files. The original three hashes were independently compared with the earlier frozen referee inventory and are unchanged. The two new implementation hashes were compared with the implementer's inventory; the supplemental audit was independently hashed. Any source change invalidates this exact binding and requires review of its diff.
