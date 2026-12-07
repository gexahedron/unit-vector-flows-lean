# Independent source review: retained trine index-two breaking

Date: 2026-12-07  
Reviewer: gap_selection  
Action: ordinary-low-dimensional-compactification--trine-index-two-breaking  
Result: PASS for the reviewed source and original-action correspondence, subject to Lean compilation and execution of the origin/axiom audit.

## Scope and exact reviewed sources

All paths below are relative to the repository and lie under
`JainFirst/Unconditional/NativeTrineIndexTwoBreaking/`.

| File | SHA256 of reviewed bytes |
|---|---|
| Profiles.lean | ae52919e29fe83065d098691c755c8de6ebcdb8443261c4f70f07107d40bce2c |
| Breaking.lean | 5a9a218ec1bae461897a28b968fad17ef77a105e84f8f24d00c8471740003b20 |
| Audit.lean | 944b3ccf52de717d878fb2ce1d576e3d2a01c336df9b8d101d3ae4b7ba0e2c4b |
| Check.lean | 13c9278f8927dd151eeacdf8a71e0446a5ce87e16286ef42db62c44c8dedd051 |

Profiles.lean and Breaking.lean were authored by selection_review. Audit.lean and
Check.lean were authored by root. I reviewed those files independently.

I authored Isolation.lean, SHA256
`0fdb92d46f56a4f363e4de63606b2ca3edeb4c3f00569b9b3ee580b4036ccb13`.
This report does not count my assessment of that proof as an independent review.
Root and selection_review separately reviewed its source. I did check that the
other modules apply its published interface to the same constructed level,
transport, certified tails, retained weight and index-one witness.

This report is newly reconstructed from completed review notes after the executor
became unavailable. Its own bytes are not asserted to match the earlier attempted
local report write. The source hashes above were obtained before the outage.

## Original action and retained data

The action concerns the exact retained selection K at the original datum
`K.family.data K.parameter`, with the already selected weight `K.weight`.
Starting with an actual certified index-two sequence and its selected family,
emptiness of all concentration sets must yield a one- or two-level broken strip
for the supplied subsequence, centres and profiles. A sole level must have actual
native index two; each of two levels must have actual native index one and an
isolated native translation-quotient point.

The reviewed theorem accepts arbitrary finite family size N. It does not silently
assume N is positive, assume a target BrokenStrip, assume the target convergence
relation, or assume the desired index sum. It does not impose a new energy cap or
a new inequality such as A < 2π. All arguments remain at the same K, datum, weight,
subsequence σ, centres c and profile family p.

The earlier published chain-existence theorem internally used the selected c and
p but did not expose equalities identifying its returned shifts and profiles with
them. The earlier conversion to BrokenStrip also hid some exact level identities.
The new source avoids inferring those identities from an existential conclusion
that does not state them. It constructs and exposes them directly.

## Profiles.lean

The singleton application of `TrineSpatialFiniteChainIndexAdditivity` compares
the supplied actual certified index with `K.localSystem.index` for the same
strip. The chain uses that local system's own transport and certificate. The
singleton class sum is discharged by the finite-sum identity. Thus transport
equality is unnecessary; the equality of certified indices is proved from the
existing additivity result.

The relative energy/index identity is then applied to each source strip and the
zeroth source strip. Their supplied indices are both two, giving equal energies.
If a source strip were stationary, the local system's zero-index theorem would
contradict its just-established index two. This supplies both source
nonstationarity and a uniform energy bound without adding them as assumptions.

The empty-family case is handled explicitly. For N = 0 the condition of lying
away from all selected centres is vacuous. The supplied small-window condition
and the existing small-window stationary-limit theorem force energy to tend to
zero. This contradicts the established positive energy gap for the nonstationary
source sequence. The proof does not extract replacement profiles or choose a
different subsequence. Strict monotonicity of σ is not needed for this particular
nonemptiness argument.

For the nonempty family, `selected_profile_accounting` obtains nonstationarity of
each literal profile from the empty concentration set and invokes the published
selected-family endpoint, energy and class theorem on those same profiles. It
gets positive actual indices from `K.localSystem`. After choosing a stage where
the eventual class identity holds, packet additivity compares the supplied
index-two source with the literal profile chain and proves that their indices
sum to two. Positivity then bounds the number of levels by two. Limit uniqueness
identifies the sum of profile energies with the fixed source energy.

The resulting accounting record retains the complete endpoint matching,
nonstationarity, eventual class conservation, energy limit and exact energy sum.
Its indices are precisely `K.localSystem.index (p i).strip`. The finite-one and
finite-two consequences correctly yield index two, or two positive indices each
equal to one. No target index sum, ordering conclusion or energy identity is
smuggled into the inputs.

## Breaking.lean

`SelectedBreaking` is indexed by the exact original u, σ, c and p. The constructed
chord sequence begins with the first profile's output and continues through the
profiles' inputs. The supplied matching theorem establishes the intervening
output identities.

The final reviewed version explicitly stores both full endpoint equalities:

- `profile_input`: `chord i.succ = (p i).input`;
- `profile_output`: `chord i.castSucc = (p i).output`.

It also stores equality of each retargeted level's map, energy and strip class
with the literal supplied profile. The endpoint casts retarget the original
profile strip and its transport, certified tails and actual-index witness
together. The actual index remains the local system's index of that same profile.
This is more than agreement of level count or aggregate invariants.

The native isolation call uses the retargeted level and its very same certified
transport and index-one witness. It introduces no new cap, selector, datum or
weight. The all-chart smooth-convergence fields use the original centres c and
subsequence σ. They include local uniform convergence and every chart derivative
order uniformly on compact subsets of the closed strip.

`toBrokenStrip` has length definitionally N and uses exactly the record's chord
sequence and levels. Its convergence theorem supplies the literal centres c to
the original `StripConvergesWithoutBubbles` relation and uses the retained
separation, smooth-convergence and eventual class fields. Fixed source energy and
the level energy sum provide the required energy convergence. The concrete
consumer exposes the original relation, length bounds, energy identity, and
actual one-level/two-level index and isolation alternatives.

The arbitrary-N constructor first proves nonemptiness and then handles the
successor case. The successor reindexing does not replace σ, c or p. I found no
hidden witness substitution in the Fin N empty case, full-chord casts, level maps,
native transport/index witnesses or centre-dependent convergence.

## Audit.lean

An independent source inventory matched the complete required-head list:

| Owner | Required manual heads |
|---|---:|
| Isolation | 1 |
| Profiles | 7 |
| Breaking | 8 |
| Total | 16 |

Across these owners the required manual public declarations are 13 theorems,
one definition and two structures. This is a source inventory, not a claim that
the compiled declaration census has run.

The audit checks actual module origins, including all declarations whose origins
are the three owned modules. Its scan is not restricted to the manual public
head list and does not filter out private or generated declarations. This matters
for private helpers, local instances, structure projections and recursors.
The manual list separately checks expected declaration names, owners, kinds and
exports. It checks closed types and emits their types and fingerprints.

The audit rejects missing or duplicate owners, unexpected owned direct imports,
missing required heads, incorrect origins and inappropriate declaration kinds.
It recursively collects axioms for the actual-origin declaration census, allowing
only `propext`, `Classical.choice` and `Quot.sound`. Per-owner and total census
rows support later evidence review.

I found no source-level gap that would allow an owned private helper to evade the
origin/axiom scan. This conclusion does not substitute for running that scan on
freshly compiled artifacts.

## Check.lean and dependent casts

The independent expanded consumer theorem exposes a plain original BrokenStrip,
rather than requiring a previously constructed SelectedBreaking record. Its inputs
are the original retained K, certified index-two sequence, arbitrary Fin N family,
σ, c, p, monotonicity, separation, small-window condition and empty concentration
sets.

Its output includes the original convergence relation; exact length N and the
one/two-level bounds; source energy constancy and broken-strip energy; both full
endpoint equalities; equality of every level map, energy and class with the
original profile; certified native transports; actual index two or index one
plus isolation; all-chart closed-side convergence at the original centres; and
eventual class conservation.

The use of `Fin.cast hLength` is in the correct direction from the returned
broken-strip index type to Fin N. The witness is constructed as
`b = B.toBrokenStrip` with `hLength = rfl`, because its length is definitionally N.
Consequently these casts reduce to the identity, the level and transport domains
agree definitionally, and the original p and c are preserved. The field assembly
does not require an unstated equality of dependent functions.

The expected axiom check for this expanded consumer is the same standard
three-axiom set. It has not yet been executed.

## Mathematical correspondence and remaining acceptance work

For the reviewed scope, the source agrees with the paper's bounded-energy
compactness and one/two-level index-two breaking step. It makes the retained
witnesses and native isolation explicit using existing analytic results. I found
no need to modify the manuscript for this action.

This review establishes source-level mathematical and original-contract
correspondence only. No local Lean executable was available, and no successful
Lean compilation or generated origin/axiom audit is claimed here. The action must
remain unaccepted as formalized until the strict compiler run, independent
expanded consumer, actual-origin audit and authenticated source-bound evidence
all pass. The separate offline artifact checker was still awaiting independent
review when this report was reconstructed.
