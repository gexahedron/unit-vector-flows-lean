# Continuation recovery energy convergence

Claim: [#194](https://github.com/gexahedron/unit-vector-flows-lean/issues/194).
Action: `continuation-maps--breaking-energy-convergence`.
Baseline: `a288d3696904c763b280d842895a7d1d955650ad`.
Branch: `codex/continuation-energy-convergence-20261209-5b52`.

## Current checkpoint

The latest completed scoped check is the failed `89876191` run
`48484131668`, attempt 1. After an owned-cache miss, the authenticated full
checkpoint and locked package caches restored successfully. All twenty owned
implementation modules compiled. Nineteen have clean new Lake build results;
Consumer has two unused-section-instance warnings, so the unchanged warning
gate rejects the build. The previous ambiguous-domain errors and all four
downstream warnings have disappeared. There are no hard Lean source errors.

Audit compiled during the incremental build and emitted all 91 required public
types, all 18 definition bodies, 20 implementation origins and a census of 378
declarations whose recursive axioms lie in the standard three. This is useful
incremental diagnostic output. The mandatory strict fresh-root stage was not
reached, and no compiler or action acceptance is claimed.

The complete original failed-run packet is preserved under `hosted-8987/`,
including binary archives, full journal and incremental Audit output, provider
records, authenticated donor receipt and both source-tree bindings. The repair
removes the unused `[FiniteDimensional ℝ X]` instance from the generic Families
section. It was automatically included in two helper theorems but is absent
from both predicate definitions. All definition bodies, proof bodies and
explicit theorem headers remain unchanged. This does remove an unnecessary
implicit hypothesis from those two generic helpers; the paper application and
original same-state contract are unchanged. The warning check stays enabled,
and only the matching Consumer source pin changes in the producer. The exact
review is recorded in `hosted-8987-repairs.md`.

The required inventory remains **20 implementation roots plus Audit**, **91
public heads** and **18 complete definition bodies**. The original action stays
Open with its five original prerequisites. Earlier dated sections below are
historical checkpoints, not current compiler-state claims.

## Original contract

For every allowed breaking, the energies of the literal native recoveries of
the same retained coherent continuation correction family tend to the sum of
the continuation component energy and the autonomous end component energy.
The original positive weight, full endpoint paths, frames, phase, complete
coordinate region and states remain fixed. Only neck thresholds may increase.
Both breaking signs, both moving directions and all nine original paper
constructors must be covered.

The five original prerequisites are unchanged:

- `continuation-maps--breaking-finite-energy`
- `continuation-maps--breaking-physical-jets`
- `capped-weights--continuation-coherent-class-addition`
- `continuation-energy-identity`
- `continuation-energy-identity--end-limits`

## Mathematical review and chosen route

The cited absolute native class-area formula requires fixed Lagrangian labels
and constant asymptotic chord paths. Its hypotheses do not cover the full
original continuation contract. In the moving comparison, the coefficient
lower label contains the entire planar factor, and its symplectic restriction
does not vanish. Coefficient-class equality alone therefore cannot discard the
planar boundary contribution. This is a limitation of that prospective
formalization route, not a counterexample to the manuscript statement.

The direct analytic route uses the original positive weighted W1,4 correction
norm. Holder's inequality with the inverse exponential weight gives quantitative
unweighted L2 control of the correction value and derivative. The fixed smooth
readout and compact feature set give a uniform bound for the difference between
the corrected and preglued ambient longitudinal velocities. Exact end collars
and the original preglue formulas then reduce energy convergence to the two
component energies and exponentially small splice errors. The preglue is
off shell: the comparison uses the tame quadratic longitudinal density, which
equals the physical energy density only for maps satisfying the equation.

A separate actual-curvature integral convergence lemma is also recorded. It
uses the finite support of the original cylindrical curvature and locally
uniform convergence of the unshifted central maps, without a compact-target
or energy-convergence assumption.

## Acceptance status

Research in progress. No blueprint status is changed by this checkpoint.
New source files are proof candidates until their exact compiler receipts,
complete actual-origin/type/recursive-axiom audit and independent original
contract/evidence reviews are recorded here. Existing source-qualified Linux
caches are reused; every owned implementation and audit root must be freshly
checked with warnings treated as errors.

The analytic paper theorem is
`JainFirst.Unconditional.ContinuationEnergyConvergence.paperEnergyConvergence`
in `Paper.lean`; the stronger same-state application theorem is
`paperEnergyConvergence_from_equation` in `Consumer.lean`. It covers all nine original constructors through the original
packet weight, rate suppliers, complete chord limits and exact collars. The
state-level `NegativeFamilyEnergyConvergence` and
`PositiveFamilyEnergyConvergence` definitions conclude convergence on the full
real neck tail, preserving every supplied state and native recovery.

The earlier 19-root implementation checkpoint has since gained Consumer;
all 20 implementation roots and the exhaustive actual-origin audit remain
unaccepted pending successful fresh compiler receipts. The previously
published 16-root hosted diagnostic was triggered by commit
`cde78768c1af1b466c89f9a0e26158f326a2269d` (run `48427554998`). The updated
manifest additionally owns `Family`, `RetainedFamilies` and `Paper`; the pure
real-tail helper's imports have been reduced without changing its statement.
No full action acceptance is claimed.

## Latest validation checkpoint

The reduced-memory `DensityComparison` and pure-Mathlib `NeckLimit` probes
also ended with SIGKILL and empty compiler logs. Their exact attempted source
bytes, elapsed-resource samples and completion receipts are retained under
`local-resource-diagnostics/`. There is no diagnosed failing theorem and no
successful new Lean root. The JSON queue/status records are dated snapshots,
not claims that a hosted compiler has started.

The superseded 16-root scoped run was cancelled only after the complete
19-root candidate was published. GitHub confirmed the cancellation, then
created the complete candidate's job without assigning a runner. No peer run
was cancelled. The existing pinned dependency checkpoint remains appropriate:
3,129 of the 3,145 imported project module sources are identical, none changed,
and only 16 are absent from its source commit. Source equality alone is not
cache coverage or mathematical evidence.

Independent detailed reviews are in `original-contract-review.md` and
`final-scope-review.md`. After their main source freeze, two unused binders
were renamed with leading underscores. The latter report identifies the
exact old/new source hashes and verifies the changes are only alpha-renamings.
The source pins and exhaustive audit are refreshed for these final bytes.

## Reviewed elaboration repair checkpoint

A subsequent exact-API review found missing explicit section-hypothesis
includes, one derivative reflexivity completion, and narrowly unused section
instances. The eight owned source-file repairs and their exact hashes are
recorded in `api-elaboration-review.md` and
`source-repair-checkpoint.json`. The paper theorem and original five
prerequisites remain unchanged. No linter is disabled.

At the 23:36 UTC GitHub observation on 9 December 2026, the common Lean CI run
`48427554996` was actively executing its build/fresh-check step on the earlier
`cde78768` source. The full candidate's dedicated run `48428233687` was
still queued without a runner. Thus there is an active real hosted build,
but still no successful fresh receipt for any new owned root or for this
repair batch. The local workspace then disconnected; publication and CI
inspection continue through GitHub. All earlier diagnostic snapshots remain
historical records and must not be interpreted as current job state.

A further locked-API check completed the elementary Holder pointwise inequality
in WeightedL2 and made its L2Space import explicit. The exact follow-up source
hash and unchanged contract are recorded in `weighted-l2-api-repair.json`
and the final section of `api-elaboration-review.md`. Earlier source-hash
snapshots describe their stated parent/checkpoint, not this later repair.
No successful compiler receipt or blueprint closure is implied.

## First genuine hosted compiler result

Scoped run 48428233687 completed with a failed build of the earlier e58 source.
The authenticated donor restored successfully; Lake built NeckLimit and
FamilyContract, and reported errors in six other owned roots. The strict
fresh/audit acceptance stage did not complete. Complete diagnostics and exact
provenance are now stored in `hosted-e58/job.log` and
`hosted-e58/receipt.json`.

The next source batch repairs those six roots against current b077 source,
with exact hashes and independent source/API review recorded in
`hosted-diagnostic-repairs.md` and the receipt. These repairs still need a
new compiler run. The action stays Open, and the full paper theorem remains
unaccepted. Earlier statements that no hosted diagnostics were available are
historical checkpoints, superseded by this result.

## Same-state application consumer

A further source-reviewed `Consumer.lean` applies the existing energy theorem to
the arbitrary supplied retained family, constructing the smooth-recovery and
finite-energy proof witnesses from the original regional zeros. Only the literal
same-state physical continuation equation remains as an additional recovery input.
The original coherent family, its states, threshold, full region, weight, phase,
frames and complete endpoints are retained.

The contribution now has **20 implementation roots plus Audit**, **91 required
public heads**, and **18 complete definition-body dumps**. Every old implementation
statement is unchanged by this adapter. See `same-state-consumer-review.md` for the
exact source identities, all-nine branch review, and remaining conditional boundary.
The new adapter and expanded inventory still require compiler/audit acceptance.
The blueprint and its original five arrows are unchanged at this checkpoint.

The authenticated earlier-revision run `48432758834` is preserved in
`hosted-864/` as failed diagnostic evidence. Its source predates the six-root
repair at `cb8cd8c8`; it is not a check of that repaired candidate.

## Compiler repairs after the cb8 hosted check

Run `48437714000` produced genuine compiler progress: DensityComparison,
Curvature, WeightedL2, NeckLimit and FamilyContract built. Thirteen errors remain
across EnergyQuadratic, CompactImage, SpliceIntegral and Readout, plus two
deprecation warnings. The exact complete log and failed artifact identities are
preserved in `hosted-cb8/`.

The four modules are repaired in this checkpoint, with independent exact-source
and pinned-API reviews recorded in `hosted-cb8-repairs.md`. The Readout completeness
requirement is derived from its existing proper-product hypothesis; it is not a
new assumption. Consumer and its expanded audit/manifest remain unchanged.
All twenty implementation roots plus Audit still require the new exact-source
check; the blueprint remains Open.
