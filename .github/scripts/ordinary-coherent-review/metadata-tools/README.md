# Narrow metadata integration for the two ordinary coherent consumers

This helper is prepared against reviewed main
`a98c24d77534f0e5c261d7aceb733c6947670718`. It has **not** been applied to a
repository. There is **no accepted run recorded in this directory**.
`acceptance.example.json` deliberately has `accepted: false` and empty pins.

## Scope and status gate

Only these action records are owned:

- `gluing-smoothness--stage-coherent-native-continuity`
- `local-index-gluing--stage-coherent-recovered-index-two`

At the reviewed main, both are Open and both still need
`strip-gluing--stage-coherent-smooth-recovery`, which is Open. All of their other
direct prerequisites are proved. The script retains Open while **any** recorded
prerequisite is unfinished, even after our source-level proofs are accepted. It
never removes a prerequisite or changes a peer action. When every input has
actually been recorded as proved in the integration checkout, it may set the
corresponding owned status to `proved`.

`baseline-contracts.json` pins the exact original statements, assumptions,
prerequisite order, labels and other protected fields. Drift from that contract
requires a new review; the script stops. It preserves all existing source
citations and appends the owned implementation/audit references. Its scope is:

| File | Allowed update |
| --- | --- |
| `blueprint/milestones.json` | The two owned nodes' `status`, `files`, `evidence` only |
| `blueprint/atomic/catalogue.json` | Identical two-node updates and one owned `sourceEvidence` packet |
| `blueprint/evidence/complete-source-audit.json` | The two owned `activeContracts`, 13 owned source fingerprints, one owned integration packet |

The source-audit digest covers `status`, `files` and `evidence` as well as the
mathematical contract. Therefore both affected digests must change even when
statuses remain Open. The helper calls the **current checkout's actual**
`reviewed_action_digest` function rather than assuming a stale digest format.
It appends exact declarations and resolves their line numbers from the accepted
source bytes. Previous source checks and review bases are retained.

All peer records, source fingerprints outside our ownership, archive decisions,
history and mathematical-reference bindings remain unchanged. The four frozen
structure/layout files are fingerprinted and checked before and after the
operation. The script neither modifies Lean nor invokes Git mutations, network
tools, `--freeze`, `--relayout`, or acceptance bypasses.

## Inputs required after independent proof acceptance

The parent supplies a completed manifest based on `acceptance.example.json`,
stored under `blueprint/evidence/` in the eventual integration checkout. It must
identify the exact accepted proof commit and GitHub run, all 13 accepted source
and audit hashes, and durable hashed repository files for:

- the successful strict compiler evidence;
- the accepted exhaustive two-lane axiom/origin/public-head audit;
- the independent mathematical statement/paper correspondence review.

Additional evidence-file roles are allowed. The compiler/audit roles may refer
to the same combined acceptance report if that report covers both, with the
same digest. Evidence paths must be real repository files, not artifact URLs;
the run URL is recorded separately. Do not include the manifest itself in its
own hash table. The integration packet automatically records the manifest hash.

The expected inventory is 13 strict roots, 11 implementation origins, 49
required public heads, 43 theorems and 6 definitions. Continuity has five
implementation origins and its audit; index has six origins and its audit.
The only allowed recursive axiom set is `propext`, `Classical.choice`,
`Quot.sound`. These are **requirements**, not claims that a run has passed.

The script validates manifest requirements and file hashes. It does not
reimplement the Lean checker, infer acceptance from the manifest, or replace
the parent's independent acceptance of compiler receipts and audits.

## Invocation at integration time

Use the fresh upstream main actually merged into the final integration
checkout. Metadata, the builder and frozen files must already be clean at its
HEAD; newly staged evidence files are allowed. Full immutable commit IDs are
required. The helper checks that the supplied base-main commit is an ancestor
of HEAD; freshness against GitHub is the parent's responsibility.

First run without `--apply`:

```bash
python /home/agent/jain-d525-build/metadata-tools/integrate_metadata.py \
  --repo /path/to/final/integration/checkout \
  --expected-head INTEGRATION_HEAD_SHA \
  --base-main FRESH_PUBLISHED_MAIN_SHA \
  --acceptance blueprint/evidence/ordinary-coherent/accepted-integration.json
```

The default mode prints only the proposed status decisions, unfinished inputs
and metadata paths; it writes nothing. Check those decisions. Then run the
same command with `--apply`. The helper saves the three original metadata files
under its own `backup-*` directory, writes only the narrow metadata delta, and
executes:

```bash
python blueprint/build.py
```

That is the actual repository builder, including its source-review, preserved
history, action-input, graph and frozen-layout checks. Its normal generated
pages may change. The helper verifies all accepted source/evidence bytes and
the frozen files again after success. No commit/push is performed.

On any failure, stop and inspect the reported cause. Do not delete a dependency,
change a peer record, bypass the builder, or label an unaccepted run successful.
If the failure occurs after writing, the exact pre-write three-file snapshot
remains in the printed backup directory; the script does not silently revert
concurrent work. Review generated-page diffs before any publication.

## Preparation checks performed

The helper was syntax-checked with `python -m py_compile`, and its command-line
help was exercised. Exact source declaration names were checked against the
current owned files. No metadata application or full repository build has been
claimed at preparation time.
