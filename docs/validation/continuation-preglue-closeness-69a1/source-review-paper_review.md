# Independent source review: continuation preglue closeness

Reviewer: `paper_review`, separate from the authors of the modules listed
below. Date: 2026-12-10. Action:
`continuation-maps--breaking-preglue-closeness`; coordination claim: #217.

## Scope and finding

The listed sources match the original action at source level. They compare
the original continuation sequence with the literal retained negative or
positive preglue on the **entire compactified square**, including both
infinite tails and the complete joining neck. The comparison retains the
supplied central component, autonomous representative, full endpoint paths,
chord-flow coordinates and normalized neck sequence. The central component
is not translated. Every analytic confinement input is discharged for all
nine original `PaperContinuation` constructors and every stored family
member.

This document records mathematical and statement review. It does **not**
certify Lean elaboration, complete compiler receipts, exhaustive axiom/type
audit results, checkpoint compatibility, or blueprint acceptance. Those
require separate source-qualified evidence. In particular, the initial
two-root energy checkpoint does not certify the later final paper theorem.

I did not author the modules in the following table. My own
`EnergyExhaustion`, `NativeResidual`, `Readings`, and `NormalizedControl`
modules are excluded from this independent-review claim; another agent
reviewed those sources.

## Reviewed source identity

The checkout HEAD at this review was
`88d7ad67de4a5692d968bf14b8a15c47be021f30`. The final `NativeProperty`,
`Paper`, and `OriginalConvergence` modules were present in the worktree and are identified by their
full hashes below. All paths are under
`JainFirst/Unconditional/ContinuationPreglueCloseness/`.

| Module | SHA-256 |
| --- | --- |
| `TwoLevelControl.lean` | `3c41ecb6da663175fd606908ee397a54a583e557edfa0b79f969b83008bab9a2` |
| `NativeControl.lean` | `c18c3244cda0d8a658df881ef80db9897ba4f0b51d8869fde3ae6194f4df111f` |
| `NativeConfinement.lean` | `32bb803e60962fec5a4950c69d8ed91f77d8022266f6d5221436743e26288eec` |
| `CompactControl.lean` | `715103f9d1c956f41b5512a01639ef1d2476a57feeb66d29fb2a85881b313ca2` |
| `MovingControl.lean` | `b6e806b36284d9a823fd0aa57c9c4caebd3929a04e1f079c8dfd1ea5840f090c` |
| `PaperControl.lean` | `ddc3dc21b7a3492c3b1895c75775c7609f2c5ae8a37ece788de1d44cf82d340a` |
| `Windows.lean` | `d90989ccc30c8fddcf414e75b3307afaeaea1e330966555a39a7b84c834e3135` |
| `PreglueValues.lean` | `85e340a863d9b8596113fd2e22b36997060e80719d0e9ea5976f0e6ed9e84c51` |
| `NativeComparison.lean` | `490296ebde80751331974ae8216831fc2216e8499f14fb0b5af0e964d753fd16` |
| `NativeProperty.lean` | `fda9543b25d4ef8d1d59a96279722ddd4d1f16d27cb3855d43d519bf2ea65575` |
| `Paper.lean` | `72cadf8c51dbb435a735bb4af2aab1010e0697954c4dac8088981660a93f2574` |
| `OriginalConvergence.lean` | `d4a548cb825de34eaf129108646be851a10e693cee6e8bba0b0d41cc6c168926` |
| `Audit.lean` | `60ec822e96fa67e74639d8fb65302599a27a819df5c06b368cdd4ac617c43b0d` |

After the original inspection, real compiler diagnostics on source
`88d7ad6` prompted proof-only elaboration changes in `TwoLevelControl`.
I reviewed the replacements: explicit changes reduce the ordered two-centre
inequalities to `min (a n) 0 ≤ 0` or `0 ≤ max (a n) 0`, and their gaps to
`0 - a' n` or `a' n - 0` before applying the same signed divergence.
The statements, original eventual centres and all witnesses are unchanged.
The table records the corrected reviewed source hash; compiler execution
of that correction remains a separate requirement.

A later actual compiler diagnostic at `Windows.lean:133:28` identified
an inconsistent universe binder in the compact-reading helper. I checked
the existing `ContinuationLimitUniqueness.CompactReading` declaration:
its target already has `M : Type`. The repair changes only the `Slices`
section binder from `M : Type*` to `M : Type`; the separate generic metric
section keeps `X : Type*`. I also independently reviewed the identical
single-binder repair in `NativeControl`'s `Readings` section, whose helper
uses the same existing `CompactReading` API. A byte-level comparison
confirmed that each file has only that section-local replacement.
All native and paper target binders already have `M : Type`; no original
paper target, selected witness, analytic hypothesis or conclusion changes.
The table binds both corrected sources. Successful final compiler and
evidence checks remain pending.

The completed standard run `48488734682/1`, job `148956565714`,
compiled source `a1a9ec2aa5315e53bcf4d04d9edf26096369bdf2` from topic
head `6ebf65e5d6761524f9e7d0ca18dfdc70911cae73`. I independently fetched
its original job log and reviewed the five narrow source repairs that
followed. In `CompactControl` and `MovingControl`, changing the leading
`apply nativeBreakingConfinement_of_originalEnds` to `refine` preserves
the written order and local binder contexts of the same supplied proof
holes. All arguments and following proof bullets remain byte-identical.
The ambiguous `Pairwise` opening is qualified as
`_root_.JainFirst.Pairwise` in `MovingControl`, `PaperControl` and
`Paper`; no linter is disabled. Both `OriginalConvergence` quotient
expressions now explicitly name `JainFirst.NativeInterface.V2.stripPoint`.
I checked its original definition in `StripTopologyCore.lean` and the
unchanged `NegativeConverges`/`PositiveConverges` clauses: this is exactly
the original quotient map with the same datum, full chords and supplied
nonstationary representative. The original `hu` witness is retained.
All five candidate hashes were independently recomputed from immutable
pre-repair bytes plus these exact replacements. Their line counts,
mathematical hypotheses, selected witnesses and intended conclusions are
unchanged. The table binds the repaired source; fresh current-source
compiler and final evidence acceptance remain pending.

## Original contract and exact assumptions

The original blueprint action fixes the same selected problem and allowed
breaking used by `continuation-maps--breaking-preglue`. The latter explicitly
fixes a native continuation component and a fixed autonomous representative;
its coordinates are selected once from the endpoint datum and matched full
chord. The existing preglue producers are universal in the actual matched
component pair. Therefore a result universal in the supplied coordinate
object and component pair applies to those exact retained objects without
choosing a replacement.

`NativeBreakingPreglueCloseness` quantifies over each of those actual
objects before its hypotheses. For each sign its inputs are:

1. The original source sequence `w`, central component `centre`, endpoint
   component `u`, full input/output and matching Hamiltonian chords, and
   chord-flow coordinate object `C`.
2. The original endpoint centres `a`, escaping to the correct signed end;
   the supplied necks `R` tending to positive infinity; and precisely the
   physical phase normalization error `R n - |a n| → 0`.
3. Original `SmoothReading` convergence on compact subsets of the closed
   physical strip, at centre zero for `centre` and at `a` for `u`.
4. Convergence of the original physical energies to
   `centre.energy + u.energy`.
5. The eventual actual `NegativeBreakingPreglueAtLength` or
   `PositiveBreakingPreglueAtLength` certificate for this same `C`, `centre`
   and `u`.

These are the declared outputs of the action's original convergence,
normalization and preglue prerequisites. The finite-dimensional retained
chart models satisfy the explicit `ProperSpace` chart-model requirement.
There is no new assumed no-neck estimate, local proximity hypothesis,
energy-density convergence hypothesis, endpoint extraction theorem, choice
of subsequence, or analytic confinement property in the paper conclusion.
The original convergence and phase-normalization construction nodes remain
upstream obligations; this contribution does not prove or silently assume
that the whole Jain proof is unconditional.

The final conclusion is convergence to zero of the metric distance in
`ContinuousMap` from `(w n).map` to the actual
`negativeBreakingPreglue C centre u (R n)` or
`positiveBreakingPreglue C centre u (R n)`. On the compactified source square
this is the uniform metric, not merely convergence on finite strip windows.

## Mathematical checks

### Native confinement keeps the actual sequence and centres

`NativeControl` derives a bound for the full original energy sequence from
its convergent original total-energy sum. Its call to the existing
`eventually_slice_near_chord` theorem uses exactly the two centres `0` and
`a`; the far-window energy hypothesis comes from the energy-exhaustion
modules, rather than a new no-neck premise. The extraction input yields
actual endpoint chords of the same signed datum, including their full
transverse paths.

`TwoLevelControl` uses finite separation of those full chord sets and the
two supplied component readings to identify the chord in each remaining
region. Its clipping of a finite prefix to order the two centres is
internal: eventual equality restores the original `a` in every conclusion.
The negative conclusion controls the output tail, matching neck and input
tail at the correct signed positions. The positive conclusion reverses
the component order while preserving the original full outer paths.

`CompactControl` supplies endpoint extraction and exact collars from the
same stored compact continuation family and selected member.
`MovingControl` uses the original selected cylindrical data and moving
lower track, with its compact target window and original complete finite
endpoint-chord sets. Neither changes the continuation datum or replaces
moving boundary conditions with fixed ones.

### The comparison covers all longitudinal regions

`Windows.twoLevel_comparison` takes two arbitrary centres `a` and `b` with
gap tending to infinity. It enlarges a fixed component window until all
four limiting component ends and the complementary controls have the
required bound. The condition `b - a ≥ 2T + 2` puts the entire midpoint
window inside the joining interval. Each exterior is partitioned into its
outer tail, finite component window and inner end. All of these regions
are checked; no bounded-neck restriction replaces the full neck.

`compactReading_uniform_slices` turns the original closed-strip compact
reading into convergence in the metric of complete transverse paths,
uniformly over the bounded longitudinal interval. The use of half the
tolerance makes the passage from pointwise slice bounds to the continuous
map supremum estimate valid even when a supremum is attained only as a
limit.

### The literal retained preglue is used

`PreglueValues` proves small displacement of the flowed chart splice from
the actual common full chord. Only the two original common-face identities
are needed for this estimate; no fixed-boundary assumption is added.
The negative and positive splice formulas are read from the actual
`AtLength` certificate, preserving the original moving tracks.

The global assembly checks each finite physical point against the exact
exterior formulas and treats both compactified end faces separately using
their full path identities. The negative exterior uses `u(s + R, t)`;
the positive exterior uses `u(s - R, t)`. These are the signs specified
by the original preglue action.

`NativeComparison` combines the unchanged central compact reading, the
same autonomous reading at its normalized centre, and the transported
three-region controls. The error budget is explicit: component and splice
bounds at `ε/4` give every point distance below `ε/2`, which gives the
uniform distance at most `ε/2 < ε`. Its conclusion therefore includes
the entire compactified square, not merely its dense finite part.

### All original paper constructors are present

`PaperControl.paperBreakingConfinement` discharges the native confinement
inputs for ordinary, compact physical, compact final, both incoming
comparison directions, selected compact, both selected incoming
directions, and selected moving problems. It quantifies over every member
of the same stored family. The ordinary constructor includes the empty
stage, and the selected-moving constructor keeps either original moving
direction.

`Paper.paperBreakingPreglueCloseness` applies the native comparison to
that same per-constructor confinement. It introduces no new selections.
The statement remains universal in the original chart object, so it
specializes to exactly the coordinate choices already retained by
`ContinuationBreakingPreglue.Paper`.

## Quotient convergence and manuscript correspondence

The fixed-representative strip-level input in the active action is exactly
what the final native property consumes. The existing
`ContinuationLimitUniqueness.NegativeConverges` and `PositiveConverges`
definitions additionally package their autonomous representative and
centres existentially, together with the original quotient identity.
`OriginalConvergence.negativeConverges_preglue_closeness` and its positive
counterpart unpack those witnesses exactly once. Their conclusions retain
the same representative, centres, quotient equality, original smooth
readings and energy convergence, followed by uniform closeness for every
supplied coordinate object and normalized neck sequence. Neither equates
the original witness with a different preselected representative of the
same quotient. The two short proofs call the corresponding sign of the
same native property with those exact witnesses. This additional direct
interface is faithful to the existing convergence definitions.

In `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, the continuation
paragraph in section 3 passes from compactness up to breaking to the chain
maps and inverse chain homotopies by breaking and gluing. The reviewed
action supplies a concrete part of that passage: the complete uniform
comparison needed to put a nearby broken sequence into the retained
preglue neighborhood. I found no conflict with the manuscript and no
manuscript correction required by this action. The theorem does not claim
the later local surjectivity, inverse, gluing count, or chain-map identity.

## Independent audit-source review

I also reviewed `Audit.lean`, written by the separate build/evidence agent.
Its source implementation meets the stated inventory and recursive-axiom
audit purpose. This is review of the audit program, not a claim that its
final revision has executed successfully.

A separate source scan matched all 42 explicitly declared non-private
public heads in the 16 implementation modules against the audit's
name/origin/kind inventory: no missing or spurious row was found. All eight
predicate definitions are in the contract-body inventory. The two
`OriginalConvergence` theorem heads are present with their actual origin
and theorem kind. Generated declarations are checked by the Lean
environment traversal, not by this supplementary source scan.

The audit requires exactly 16 owner modules and 42 required public heads.
Each owner must be both a direct public import and a direct `import all`,
so its private declarations are available. It rejects duplicate owners,
duplicate required names, missing modules, extra imports from this
contribution omitted from the owner inventory, unknown owner references,
missing or non-exported required heads, private required heads, wrong
actual origins and wrong declaration kinds. Origin checks use Lean's
recorded module index, not namespace spelling.

For every required public head the audit checks that its elaborated type
is closed and records the level parameters, readable complete type and
type fingerprint. Printing enables deep terms, proof terms, function
binder types and let-variable types with a large step budget, and rejects
the omission marker `⋯`. For each of the eight contract definitions it
also requires a genuine definition with a closed value, renders that value
under the same options, rejects the omission marker and records the body
and its fingerprint. This makes the actual predicate bodies available to
the independent original-contract reviewer instead of relying on their
names or on the types of their producer theorems alone. Pretty printing
is evidence for human review; the fingerprints are not cryptographic
source authentication.

The exhaustive pass groups every imported environment constant by its
actual recorded owner, including private helpers and generated
declarations. It rejects an empty owner inventory, duplicate counting,
new owned axioms, unsafe declarations, partial declarations and open
types. For every such constant it recursively calls `collectAxioms` and
rejects every axiom outside exactly `propext`, `Classical.choice` and
`Quot.sound`; this includes rejecting `sorryAx` even when it is hidden
behind an imported dependency. The output includes every declaration's
origin, kind, visibility, safety/partiality, required-head flag and
recursive axiom list, followed by per-origin and global totals.

The manually required public inventory is exact for this reviewed source
revision. The eventual execution still needs to be checked for complete
public/body rows and all actual-origin rows, and its source hashes must
match this revision or a reviewed successor. A new source-level public
head must be added to the required inventory and independently reviewed;
its automatic recursive axiom row alone would not provide its printed
contract. The audit program does not certify geometric correctness or
replace source-qualified compiler/evidence review.

## Acceptance still required

Before promoting the action, bind the final source hashes to successful
fresh checks of every owned root, verify exhaustive actual-origin
declaration coverage and standard-axiom closure, and independently review
the recovered producer evidence and cache provenance. Re-review source
changes after the hashes recorded above. A successful raw-evidence
collector is transport evidence only and does not discharge these gates.

## Application status under the unchanged blueprint rules

The compiled implication, after the remaining evidence review succeeds,
supports **Conditional** for the original action while its two original
construction inputs remain unfinished. It does not support Formalized
under the current `validate_action_inputs` rule: a Formalized action must
have every recorded direct input Formalized. This status qualification
does not narrow or replace the original statement, drop any of its four
incoming dependencies, or change the mathematical hypotheses reviewed
above.

The precise outstanding application inputs are:

- `continuation-maps--breaking-phase-normalization`: supply the exact
  retained neck sequence `R`, tending to positive infinity and satisfying
  `R n - |a n| → 0`, for the same endpoint centres `a` and unchanged
  autonomous representative `u`. The selected physical phase and its
  normalization are retained; this contribution does not construct a new
  phase, choose different necks, or translate the central component.
- `continuation-maps--index-one-broken-convergence`: supply the original
  strip-level convergence of the same sequence to the same central and
  autonomous components, including signed divergence of `a`, both
  `SmoothReading` statements, and convergence of the original total
  energies to `centre.energy + u.energy`. This contribution derives
  vanishing residual-window mass and full-square closeness from those
  data; it does not prove that convergence producer.

The other original direct inputs, the retained breaking preglue and the
actual continuation end jets, remain Formalized. All four dependencies,
the original action statement, and the same selected witnesses must be
preserved. If independently accepted peer work completes either pending
input, the eventual `conditionalOn` list must be rechecked against that
actual graph state. Until the full compiler and evidence gates pass, the
action remains Open.
