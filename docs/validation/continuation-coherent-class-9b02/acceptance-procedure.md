# Independent acceptance procedure for the consolidated proof

This is a prospective procedure. It records no successful owned compilation,
mathematical acceptance, blueprint promotion or merge. The original action is
`capped-weights--continuation-coherent-class-addition`, claim #171 / PR #174.

## Producer and fresh compiler evidence

Retrieve the exact run/attempt's artifact listing and full job JSON from the
authenticated repository provider. The full jobs response must identify the
source SHA, run, attempt and step conclusions; the reduced steps-only response
does not establish these bindings. Preserve the provider documents unchanged.
Download the bounded `continuation-coherent-class-9b02-RUN-ATTEMPT` ZIP. Bind its
size and SHA256 to the provider's artifact ID and digest before inspecting it.

The helper `verify-hosted-acceptance-evidence.py` takes these exact inputs:

```bash
python3 docs/validation/continuation-coherent-class-9b02/verify-hosted-acceptance-evidence.py \
  --repo /absolute/path/to/repository \
  --source-commit FULL_IMMUTABLE_COMMIT \
  --run-id RUN_ID --attempt ATTEMPT --artifact-id ARTIFACT_ID \
  --provider-artifacts /absolute/path/to/provider-artifacts.json \
  --provider-jobs /absolute/path/to/provider-jobs.json \
  --artifact-zip /absolute/path/to/original-artifact.zip \
  --packet /absolute/path/to/extracted-packet \
  --output /absolute/path/to/machine-evidence-review.json
```

The helper performs no network operation, Lean invocation, Git mutation or
blueprint edit. Arbitrary local JSON cannot authenticate a provider; the
reviewer must establish where the two provider documents and ZIP came from.
A zero exit code means machine consistency checks passed, with independent
mathematical acceptance still required. A rejected packet remains diagnostic
evidence and must never be relabelled as acceptance.

The helper checks the exact immutable Git bytes of the two owned sources,
contribution, configuration, common gates, bootstrap and workflow. It checks
the producer/source/plan binding and requires canonical
`strict-roots-passed-review-required` status, not an incremental-only success.
It requires exactly Implementation followed by Audit, both fresh receipts with
zero exit codes, unchanged sources/imports, the pinned official compiler,
warning-as-error, one worker, and all six fresh output facets per root.
Output hashes and creation times must agree with the packet inventory. Every
owned Implementation facet imported by Audit must be the identical fresh
facet produced in that run, not a cached owned output.

The bounded packet deliberately omits borrowed dependency binaries. Its
authenticated unchanged producer gate records their initial hashes and
before/after stability; the helper validates those receipt bindings and the
exclusion of owned artifacts from the borrowed namespace. This is not a local
replay of all omitted binaries. Preserve and review the compatible cache or
portable checkpoint provenance as the dependency basis, separately from the
fresh owned acceptance.

## Actual audit transcript

Use only `run/logs/JainFirst.Unconditional.ContinuationCoherentClass.Audit.log`
whose exact hash occurs in Audit's fresh receipt. The incremental build log,
console tail, previous run and source inventory alone cannot replace it.

The parser reads the literal required inventory from the immutable Audit
source. The current reviewed inventory contains **71 public heads** and
**26 complete definition bodies**. It does not guess the number of private
or generated declarations. The transcript emits:

| Marker suffix | Required interpretation |
| --- | --- |
| `PUBLIC` | Every required head in source order, exact kind and implementation owner, full elaborated type, universe parameters and type fingerprint. |
| `CONTRACT` | Each required definition body at its source-specified point, with its owner and body fingerprint. |
| `AXIOMS` | Every declaration actually originating in Implementation, including private and generated declarations, with public/private flags, kind, type fingerprint and recursively collected axioms. |
| `ORIGIN` | Actual per-owner declaration/visibility/required-kind counts and the union of recursive axioms. |
| `TOTAL` | One terminal aggregate agreeing with every actual row and the required inventory. |

All markers have prefix `CONTINUATION_COHERENT_CLASS_`. Duplicate JSON keys,
duplicate names, missing/extra required heads, missing contract bodies,
unknown markers, incomplete rendering, changed origins, mismatched type
fingerprints, incorrect counts and unexpected recursive axioms are rejected.
The allowed recursive axiom set is exactly `propext`, `Classical.choice`,
`Quot.sound`; an observed subset is permitted. The code checks source emitter
order and derives actual private/generated totals from emitted rows.

Parser development checks are labelled synthetic in
`acceptance-parser-selfcheck.json`; they are not Lean evidence. Fourteen
malformed-input cases are rejected. The real first failed hosted packet is
also rejected, as recorded in `acceptance-parser-failed-run-rejection.json`.
These checks validate rejection behavior, not the mathematical proof.

## Independent semantic review of emitted types and bodies

The reviewer must read the complete emitted types and all 26 bodies, using
`original-action.json` and `paper-to-final-theorem-map.md` as the preserved
contract. A matching name, fingerprint, axiom set or successful compiler exit
alone cannot show that the statement is the intended one.

Check these specific facts in the compiled output:

1. `NegativeBreakingChoice` and `PositiveBreakingChoice` contain only original
   matched components and full chord paths. They carry no desired class law,
   class-preserving homotopy or substitute correction.
2. Each `ClassAt` includes an admitted neck witness, then applies to every
   original regional state and every native strip with literally its tube
   readout map. Thus the statement cannot hold vacuously below the start.
3. The negative sum is the original autonomous strip's `toContinuation`
   class followed by the continuation component's class. The positive sum
   has the reverse component order specified by the original breaking.
4. The nine-case paper dispatch preserves the exact supplied retained frames,
   packet member, datum, positive weight, full endpoints and both moving
   directions. Moving output is in the original installed common labels.
5. The original analytic moving lower track is unchanged. Its coefficient
   view uses exactly the manuscript's fixed `ℂ × P′` label and unchanged upper
   support, with the same map, equation, energy and complete paths.
6. `finite_paper_breakings_common_neck` gives one bound at least the supplied
   `N`, for all indices of any original finite heterogeneous carrier and all
   later necks. It does not replace the supplied frame family or corrections,
   and does not assert unjustified uniformity over infinitely many parameters.
7. The four explicit native-recovery consumers use the same smooth recovery,
   original continuation equation and original density integrability. Map
   identity is literal; no stronger smoothness, energy or homotopy conclusion
   is silently assumed as a new premise.
8. The regional homotopy and preglue-to-literal-sewing comparison are derived
   from the original tube and selected geometry. No final homotopy or class
   identity is an input to the original paper consumer.

Record the actual declaration totals and axiom union only after examining the
real transcript. Bind the semantic review to its log hash, source SHA, public
type/body inventories and provider artifact. The original coherent producer
is still a prerequisite. Successful acceptance supports a **Conditional**
deduction; it does not establish an unconditional Jain proof.

## Target-only blueprint publication after acceptance

`conditional-publication-proposal.json` is a proposed field set, not a mutation
of the active blueprint. Before publication, refresh current main and compare
the complete reviewed dependency/source cone with the accepted producer.
Preserve every peer addition and obtain an independent final-diff review.

In `blueprint/milestones.json`, update only the target action's status,
implementation/evidence references and justified `conditionalOn` explanation.
Keep its ID, title, statement, assumptions, group, paper reference and all
**eight original needs** byte-for-byte. Keep every other mathematical node
unchanged. The stronger regional argument does not justify silently pruning
the original physical-jets edge in this publication.

Preserve the frozen structure/layout files and hashes, node positions, panels,
header and styles. Run the ordinary `python3 blueprint/build.py` with no
`--freeze` or `--relayout`. It checks the frozen structure and regenerates the
actual `blueprint/index.html` and derived SVG. Review generated differences
as consequences of the exact target update, including counts and computed
borders; do not introduce unrelated layout or editorial changes.

The original successful artifact or an exact, fully checked reconstruction
must be durably preserved with complete fresh receipts, logs, all owned
facets, source and provider provenance. A manifest or artifact URL alone is
not a complete archive. Earlier incomplete local evidence remains separately
labelled and is not interchangeable with successful hosted evidence.

Until every gate above is satisfied, the action remains Open and PR #174
remains a draft. This procedure grants no automatic acceptance or publication.
