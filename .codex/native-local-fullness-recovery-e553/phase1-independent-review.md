# Independent source review of phase-1 hosted evidence recovery

Reviewer: `/root/frontier_review`. Driver/workflow author: `/root/build_setup`.
This review was performed through immutable Git blobs while the executor was
offline. It is a static source and interface review; it does not claim a Python
syntax execution, a YAML parser execution, a workflow run, or a new acceptance
receipt.

## Exact reviewed inputs

| Input | Git blob | SHA256 |
| --- | --- | --- |
| Driver `recover_phase1.py` | `a19f79fb4ee833f8920925459464c079b9c19517` | `b62e8e36fdaeb7eef8cb66cff8d76390a7f6eaf5a1cdab16f2a7654cbef6cf84` |
| Workflow `native-local-fullness-recovery-phase1.yml` | `b4b1576acb044ab1cbd5f897c723362ec31986c4` | `d022cabddb9e8e0628e8aa7f58ae6c8cbbf5f06ffc772ab6be1ec14b5fd15dee` |
| Request `phase1-request.json` | `0273c16448e8ab23fb18c5896225c18e9e968b03` | `5611ef888e8ed737f90713130a1e68db4c955979a9a73dd32fe2123fd4f55be0` |

All three were fetched from `gexahedron/unit-vector-flows-lean` through the
authenticated GitHub connector, retained in tool memory, and hashed. The JSON
request parses and its driver/workflow pins match the actual reviewed bytes.

The fixed proof is `1b176899008d295609fba86092ae6dcac749e21d`, main is
`f8f8ee6b8c3e0a8532ddc835149a2b9dfc7136b8`, original CI head is
`651592a6d30afa96980c58c51dc14733ca45bcdc`, and original baseline is
`1cabafaff1e8a0c9833e419511dd08a774218a27`.

## Controls verified in the actual source

1. **Reviewed workflow context.** The workflow runs only for the fixed same-repository
   recovery branch targeting main, with the phase-1 request path as its trigger.
   It checks out the event's exact head with persistent Git credentials disabled.
   The driver rechecks repository, head/base refs, same-repository PR identity,
   GitHub-hosted Linux runner, numeric run/attempt, and exact checked-out head.
   The full input inventory is fixed and its hashes are checked before and after
   verification. The driver location resolves to the intended automation root.

2. **Original evidence identity.** The request and driver pin original run
   `47711828853`, artifact `16014098070`, 29,562,591 ZIP bytes, and SHA256
   `d8410e090a1ad30e6f1a103d90d0f4c33680ab330c4707eb2008451c6aa344ac`.
   They retain exact hashes of the previously retrieved raw run/artifact/runtime
   records and provider job log. Fresh GitHub API queries independently check
   current artifact availability, original successful run/head identity, and
   runtime `774af88159042dba6d5f06829809c2e153b7897f` with exact ordered
   parents `[e18f88e6150a6571de970f157c3f5c55c36e404b, CI]`.
   Saved provider bytes are not altered to make them pass.

3. **Download credential boundary.** The authenticated API request suppresses
   automatic redirects. It checks the signed-storage redirect host before a
   separate request, which carries only a user-agent and never the GitHub
   Authorization header. ZIP bytes are streamed, size-bounded, hashed and
   rehashed. Tokens are absent from command arguments, output records and Git
   configuration files. Git push authentication is supplied through environment
   configuration with trace output disabled.

4. **Clean isolated source integration.** A new temporary Git repository fetches
   the four full pinned commits, checks them, starts at pinned main, and performs
   an ordinary merge of the pinned proof. The first commit must have exactly the
   ordered parents `[main, proof]`. No conflict is silently resolved. The tree
   must be clean and contain neither the recovery support path nor the recovery
   workflow. The exact starting commit/tree are recorded.

5. **Unchanged full acceptance checker.** The driver executes the exact core
   SHA256 `7c4952562f2149a2fc945994847d39218ab76e1e4f3fa64614ee51b5fc645e12`
   and provider-helper SHA256
   `2f149fca21fa741591a2790c17d2e13ceda47848206e05b0eea95723a06809c8`.
   It retrieves the original frozen helper files from the exact original CI
   commit. The invocation supplies the original ZIP and raw provider inputs,
   explicit original CI/run/artifact IDs, isolated proof/baseline repository,
   and exact verifier hashes. It invokes no Lean compiler. All previously
   reviewed source/configuration/current-tree, direct-receipt, recursive DAG,
   replay, retry, owned-output and axiom checks remain inside the unchanged
   checker and must finish successfully.

6. **New receipt identity and complete scope.** The driver requires checker
   success and an actual regular receipt with `PASS`, exact original proof/run/
   artifact/ZIP/verifier identities, and the isolated integration-start as
   `reviewedCurrentHead`. It additionally checks ten fresh strict roots, sixty
   owned output parts, nine implementation origins, twenty-eight public heads,
   twenty-five theorem heads, three definitions, 122 actual-origin declarations,
   and 63 private declarations. The field
   `audit.summary.allowed_recursive_axioms` used in its output was checked
   against the actual frozen `audit_evidence.py` at the original CI commit.
   The original receipt hash is recorded only as historical, with
   `oldReceiptBytesRecovered: false`; the new receipt gets its own actual hash.

7. **Output isolation and publication.** The only staged output is a fresh
   `recovery-output/native-local-fullness-e553/<recovery-run>-<attempt>/`
   directory. Its ancestors must be direct directories, and an existing
   destination is refused. Receipt, provenance, reviewed recovery inputs and
   accepted text evidence are copied there; owned binary compiler outputs stay
   in the Actions artifact. The output commit must be a clean single-parent
   descendant of the verified integration start, and every changed path must
   lie in that exact output directory.

8. **Create-only branch lease.** The sole push targets
   `codex/local-fullness-recovery-output-20261207-e553` with
   `--force-with-lease=refs/heads/<that branch>:`. The empty expected value
   permits only creation of an absent ref and rejects an existing or
   concurrently created ref. The command contains one explicit destination;
   main and the proof/PR30 branch are never push targets. The remote ref is
   checked against the exact output commit after publication.

The official action commit identities were independently resolved through
GitHub: checkout `3d3c42e5aac5ba805825da76410c181273ba90b1` and upload-artifact
`cf430e030ddbb5b0abf93d22962f4752f3646cd9`. The workflow uses those immutable
commits, a thirty-minute timeout, and non-cancelling concurrency.

## Outcome and limits

No concrete source, interface or publication-scope blocker was found in the
reviewed bytes. They are suitable for the authorized phase-1 recovery run.
Ordinary merge conflicts, source drift, unavailable artifacts, input mismatch,
checker rejection, or an occupied output ref must fail the run rather than
weaken a condition.

A successful workflow label alone is insufficient. The actual generated
receipt, immutable isolated output commit, raw provider provenance and complete
artifact must be inspected after the run. This review does not approve any
later metadata application, modification of the mathematical assumptions,
graph relayout, main update, or automatic PR30 merge. Those remain the parent's
separate reviewed integration step.

The corresponding current checker source-review record is a new post-outage
document, Git blob `3eca793dc543c12ad16ea640b5f3e649639ed749`, SHA256
`bf75eec6de1ba56c3ed6ae6c7ba644ae47f9db1f3edbd802152e17100ae8b309`.
