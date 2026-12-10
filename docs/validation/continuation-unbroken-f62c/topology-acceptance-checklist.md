# Topology acceptance checklist: continuation unbroken convergence

## Status and source binding

**Status: source-only checklist; executable evidence pending.**

This document records acceptance criteria prepared by the independent topology
implementation reviewer. It does not record successful compilation, a completed
axiom audit, or mathematical acceptance based on an executable transcript.

- Reviewed candidate: `b8eae87e5000ea139d7b4158ed13f378e731ef0f`, PR #223.
- Intended full workflow run: `48474494728`.
- Initial three-root diagnostic run: `48470597779`.
- No raw completed full-run transcript or strict receipt had been supplied to
  this reviewer when this checklist was prepared.
- The validation agent will provide actual checked source/merge SHA, run,
  attempt and job identifiers, raw logs, and strict receipts. These must be
  checked before any pending item below can be accepted.

The candidate's `Audit.lean` (blob
`6245d2503f6335bfe4f9f1c3380182e340551e74`) requests every actual-origin
declaration's complete elaborated type and recursive axiom set, plus complete
bodies of the principal mathematical carrier and contract definitions. Those
source instructions describe planned evidence; they are not evidence that the
audit executed or completed.

## 1. Bind the transcript to the checked source

Before interpreting mathematical output, verify:

- [ ] The full run is `48474494728`, with its actual attempt and job identifiers
  recorded.
- [ ] The build plan identifies the actual checked source or merge SHA. Do not
  infer that SHA from the PR head alone.
- [ ] The checked tree contains the reviewed implementation blobs below.
- [ ] Fresh owned-root receipts cover the requested implementation roots and
  audit. A dependency cache hit or initial core run cannot replace this evidence.
- [ ] The raw audit contains a nonempty `ORIGIN` section for all eight
  implementation modules, followed by `EXHAUSTIVE_ORIGIN_COUNT`.
- [ ] Every actual-origin declaration has a logged `TYPE` and recursive
  `AXIOMS` entry. Only the stated standard axioms are permitted. Audit errors,
  truncation, or missing completion must be reported.

| Implementation file | Reviewed blob |
| --- | --- |
| `Generic.lean` | `3293de81692d2c34da07f719fb0c06d1f3d4ba58` |
| `Tails.lean` | `0936122075cdee3d91b1c8aafb6ddb50b75dbfd3` |
| `Main.lean` | `598d3613e79e4ecee62715ca2cf0c4177975a88c` |
| `Compact.lean` | `4256a7bb46152be705440bea064aff26205940b4` |
| `Cylindrical.lean` | `0081d82431be377267cd3a01af8d44c66693a37f` |
| `Paper.lean` | `d60dcf0552c669ca75cf764e0affc3aac392ca34` |
| `NativeIndex.lean` | `4658edf91f12974b1f7d98af5b6b2d2104047f21` |
| `Fibre.lean` | `82bf9a636266300a3b08b90bdef302e61d5dbc69` |

All implementation paths above are under
`JainFirst/Unconditional/ContinuationUnbrokenConvergence/`.

The initial run `48470597779` concerns the three-root core checkpoint. Its
dependency progress or core results, if obtained, must remain separately
labelled. It cannot provide full adapter, paper, native-index, or fibre acceptance.

## 2. Generic whole-square convergence

Inspect the logged type of
`tendsto_compactified_maps_of_core_and_tails`.

- [ ] Source and limit are continuous maps on the entire compactified square:
  `C(ChordInterval × ChordInterval, M)`.
- [ ] Both endpoint-edge equalities quantify over every transverse parameter,
  not just the two corners.
- [ ] Core convergence is uniform over all `|s| ≤ R` and all
  `t : ChordInterval`.
- [ ] Tail control has the order
  `∀ ε > 0, ∃ R > 0, ∀ᶠ n, ...`, with uniform control over the relevant
  entire ray and every transverse parameter.
- [ ] The conclusion is `Tendsto u atTop (𝓝 v)` in the continuous-map
  topology, rather than only pointwise or locally uniform convergence on the
  open strip.

The supporting `dist_lt_of_near_atTop` and `dist_lt_of_near_atBot` types
must pin a continuous path to its specified original asymptotic endpoint,
using nearness on the entire ray.

This generic lemma legitimately takes tail control as an input. Acceptance of
the paper-level theorem additionally requires the next layer to derive that
control from the original residual clause.

## 3. Tails derived from the original residual clause

Inspect the logged type of `eventually_uniform_endpoint_tail`.

- [ ] The sequence consists of original
  `ContinuationStrip D lower upper input output` solutions.
- [ ] The residual premise quantifies over every compact window
  `W ⊆ closedStrip` and every shift sequence whose absolute value tends to
  infinity.
- [ ] Its mass is exactly
  `continuationNativeWindowMass u W (σ n) (a n)`.
- [ ] The escaping-limit input, endpoint datum, boundary labels, finite
  complete-chord type and original endpoint path all refer to that same
  continuation problem.
- [ ] The conclusion keeps `u (σ n)` and is uniform along the infinite ray.
- [ ] The chord in the distance conclusion is exactly
  `if b then input else output`.

Reject a weaker substitute that controls only selected slices, an arbitrarily
chosen nearby chord, or tails on a newly selected subsequence. Also reject an
outer theorem that silently adds the desired uniform-tail property as a new
hypothesis.

## 4. Same extraction, central map and full endpoints

Inspect the logged type of `converges_of_matched_central_only`.

The decisive inputs are:

```lean
{F : ContinuationCentreFamily Pred 0}
(S : OrderedCentreRefinement F)
(C : MatchedLevelChain ... u S ... ∅ vc)
(hC : C.Matched)
```

The required conclusion is:

```lean
∃ w : ContinuationStrip D lower upper input output,
  w.map = C.central.strip.map ∧
  (∀ z ∈ closedStrip, stripMap w.map z = vc z) ∧
  Tendsto (fun n => (u (S.subsequence n)).map) atTop (𝓝 w.map)
```

Check these in the actual elaborated type:

- [ ] Exactly zero escaping levels: the family parameter is `0`.
- [ ] Exactly empty central concentration set: `∅`.
- [ ] The caller supplies `S`, `C` and `vc`.
- [ ] The residual premise uses the same `S.centre` and `S.subsequence`.
- [ ] The resulting native strip has the original `D`, tracks and complete
  input/output paths.
- [ ] Its map equals the supplied central strip's map.
- [ ] Convergence uses the original `S.subsequence`, with no new existential
  refinement in the conclusion.

Also inspect the printed body of `sameEndStrip\).

- [ ] Its map and all equation, boundary-track, smoothness and finite-energy
  data are copied from the original completed central strip.
- [ ] Only endpoint proofs are transported across equal full paths.

## 5. Compact adapter retains the actual family and member

Inspect the logged type of
`compact_converges_of_matched_central_only` and printed definition of
`CompactUnbrokenConverges`.

The definition must quantify over:

- [ ] Every full incoming chord of `Ppos` and outgoing chord of `Pneg`.
- [ ] Every bounded-energy sequence of strips for `F.family.data b`.
- [ ] Every supplied central-only centre family, ordered refinement, matched
  chain and original residual clause.

Source and limit must both use that same `F.family.data b`, with the same
lower and upper labels.

The generic adapter may explicitly require endpoint completion, compact removal
branes and endpoint chord finiteness. The paper theorem must discharge those
original geometric inputs. It must not replace the supplied family or choose a
more convenient member.

## 6. Moving adapter retains the actual moving problem

Inspect the logged type of
`cylindrical_converges_of_matched_central_only` and printed definition of
`CylindricalUnbrokenConverges`.

In their expanded types and bodies, verify the identities behind local notation:

- [ ] `Aret = retainedData hQ W p s b`.
- [ ] `Lret = ...movingLowerTrack ... forward`.
- [ ] `Uret` is the specified upper-brane support.
- [ ] `Bret` is the specified cylindrical compact confinement region.
- [ ] `K` is the stored comparison family for this `Aret` and `forward`.
- [ ] Source and limit use `K.family.data c`, with the original moving lower
  track.
- [ ] Incoming and outgoing complete chords use the correct values of that
  track at `chordFinish` and `chordStart`.

Keep the retained-data parameter `b` and continuation-family member `c`
distinct. Neither may be replaced by a newly selected parameter.

The `forward` parameter must remain general, covering both moving directions.
A proof for only one direction or for a coefficient-only fixed boundary view
does not meet this contract.

## 7. Paper definition covers all nine original constructors

Inspect the printed body, not just the name, of `PaperUnbrokenConverges`.

- [ ] `ordinary`
- [ ] `compactPhysical`
- [ ] `compactFinal`
- [ ] `ordinaryToIncoming`
- [ ] `incomingToOrdinary`
- [ ] `selectedCompact`
- [ ] `ordinaryToSelectedIncoming`
- [ ] `selectedIncomingToOrdinary`
- [ ] `selectedMoving`

Each compact branch must quantify over every member `b` of its stored family.
The selected-moving branch must quantify over every member `c` of the stored
`Kf`, retaining the constructor's `s`, `p`, `b` and direction.

Inspect the logged type of `paperUnbrokenConverges`.

- [ ] It proves `PaperUnbrokenConverges ... problem` for an arbitrary original
  `PaperContinuation ... problem`.
- [ ] Its public type does not add escaping-limit, uniform-tail, finite-chord
  or autonomous-completion assumptions beyond the retained original geometric
  data.

## 8. Keep the index-fibre scope explicit

For the additional fibre results, inspect the printed bodies of:

- `RetainedNativeState`
- `RetainedNativeState.stateOperator`
- `RetainedIndexFibre`
- `retainedIndexFibreTopology`

Check:

- [ ] The carrier is a subtype of the original strips whose membership is
  witnessed by an actual retained regular state of index `k`.
- [ ] Its topology is induced by the literal native map.
- [ ] `stateOperator` is the literal state derivative at that witness's
  original chart, state and fixed parameter.

Inspect the logged type of
`retainedIndex_iff_index_of_nativeRegularAt_and_readback`.

- [ ] The same-operator readback remains an explicit premise.

Successful compilation of this bridge does not establish that readback or
identify an arbitrary caller-supplied index function with the retained derivative.

The pre-existing
`ContinuationClassLocalConstancy.Consumer.HasRetainedIndexOneWitness`
predicate has exactly the same represented-state clauses at `k = 1`.
Its logical pack/unpack comparison with the new predicate and the
`TopologicalSpace.induced_compose` comparison of native subspace topologies
are source-level contract observations in this review, not additional executed
theorems claimed by this checklist.

This scope distinction does not weaken the whole-square topology result. It
limits the additional claim about identification with an independently installed
index carrier. The original geometric Maslov character and relative-index law
also remain explicit predecessors of the index consumers.

## Handoff and later evidence review

The validation agent acknowledged that it will preserve raw logs, strict
receipts, actual checked source binding and run/attempt/job identifiers.

No checklist item is marked accepted here. When executable evidence arrives,
review the actual transcript against these criteria and record the precise
supporting output or the missing evidence. Preserve the difference between
compiler acceptance, exhaustive axiom checks and independent original-contract
acceptance. Do not infer completion of the full unbroken-limit action from this
supporting topological implication or its conditional index consumers.
