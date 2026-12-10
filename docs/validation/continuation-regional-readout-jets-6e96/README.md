# Regional readout jets: scoped fresh compiler evidence

The two production roots at source commit
`823065e09d10b0251c770b0f399ce9424fd15f50` passed the unchanged repository
compiler controller's scoped fresh gate. The full fresh audit was then reviewed
independently against the four intended mathematical contracts.

The action `continuation-maps--breaking-sliced-inverse` remains **Open**.
This contribution supplies four analytic readout lemmas. It does not establish
the complete continuation gluing theorem, a sliced inverse, uniform pregluing
estimates, or all geometric chart-transition identities.

## Immutable source and producer

| Item | Exact identity |
|---|---|
| Proof source | `823065e09d10b0251c770b0f399ce9424fd15f50` |
| Proof tree | `7f0155c5f61b64498148a5e6e41ef3496c430225` |
| Hosted orchestration | `17962d17dad3a1309bec657c583d8cf99f394fe4` |
| Workflow SHA256 | `e2b0f0a4c78f1e22fac10cc70c60a31421dc064d604ad13457f4ca398bc02b04` |
| Workflow run / attempt | `48500224010 / 1` |
| Job | `148992415232` |
| Fresh consumer run | `1796889846952544410` |
| Readable artifact | `16379708050`, `regional-readable-1`, 292,840 bytes |
| Original ZIP SHA256 | `6d6fc00572777f465a533be15666c048142b9d58e175086e1afe1b983ff72cff` |

The orchestration commit is distinct from the checked-out proof source. The
workflow explicitly checks out the proof commit, verifies its parent and pinned
controls, and uses the exact two-root contribution manifest. See the original
[workflow](hosted-run-48500224010-attempt1/workflow.yml),
[run API record](hosted-run-48500224010-attempt1/run-initial-api.json), and
[artifact API record](hosted-run-48500224010-attempt1/artifact-api.json).

The public producer is
[GitHub Actions run 48500224010](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48500224010).
The complete job concluded successfully, including checkpoint preservation and
upload; see the [completed job API record](hosted-run-48500224010-attempt1/completed-jobs-api.json)
and [completed-log provenance](hosted-run-48500224010-attempt1/completed-job-provenance.json).
The readable artifact is available through that run while GitHub retains it.
This directory preserves **13 original copied members directly and one exact
reconstructible member** independently of that retention period. The large
original `strict-inherited.json` is stored as 38 ordered UTF-8 text pieces on
line boundaries, each at most 64 KiB. Their concatenation is byte-for-byte the
original 2,270,056-byte receipt, with SHA256
`3a79494a09630e3cf5647664c4134281f0fe56dcc5a1229f8823643df0965fdd`.
The [ordered part manifest](hosted-run-48500224010-attempt1/strict-inherited-parts/parts.json)
records every part and the full receipt's hashes and sizes. This changes the
publication transport only; no original receipt content, compiler result, or
inspection report was rewritten. The ZIP and compiled cache binaries are not
republished here.

## Mathematical contracts checked

The four public theorems belong to
`JainFirst.Analysis.RegionalReadoutJets`.

1. **`exists_compact_readout_domain`** constructs a compact set of actual
   `(χ(z), ξ(z))` states inside the fibre-injectivity domain. It uses the original
   strict ball margin and the compact-closure premise of the bounded background
   domain. It retains the original closed strip and readout.
2. **`fderivWithin_readout_coordinate`** proves the exact closed-strip chain-rule
   identity for the coordinate derivative. The actual physical map is
   `z ↦ R (χ z, ξ z)`; the formula subtracts the background derivative and applies
   the smooth left inverse of the actual fibre derivative. Coordinate and
   background smoothness remain explicit premises.
3. **`exists_readout_coordinate_deriv_bound`** obtains a coordinate derivative
   bound from compact injectivity, a background derivative bound, and a bound
   on the derivative of the actual represented physical map. It does not assume
   the coordinate derivative bound it proves. The conclusion is uniform over
   strip points for the fixed supplied data.
4. **`readout_frameChange_memLp`** proves smoothness and essential boundedness of
   the actual finite-dimensional frame expression and its full strip fibre jet.
   It retains both readouts, both states, and all product-rule terms. This
   theorem does not itself assert a geometric equality of represented maps or
   identify a reverse frame expression as an inverse.

The private helper `contDiff_readout_fiberDerivative` was located through its
actual origin and user name. Its complete elaborated type was also checked.
The complete fresh public/private types are in the original
[fresh audit log](hosted-run-48500224010-attempt1/readable/run/logs/JainFirst.Analysis.RegionalReadoutJetsAudit.log)
and in the [independent review](hosted-run-48500224010-attempt1/independent-readable-review.json).
The separate reviewer's [full contract review](independent-contract-review.md)
and [independent verifier execution](hosted-run-48500224010-attempt1/evidence-reviewer-readable-verification.json)
also passed. The [pre-merge comparison](premerge-main-58abe.json) binds the
unchanged imported sources and controls to main
`58abe02da7f225570adffc57046f083269e20a33`; it is a source compatibility check,
separate from the compiler evidence.

## Fresh evidence and limits

Both roots were freshly compiled with Lean 4.36.0, warnings as errors, one
worker, and a 5,200 MiB compiler budget. The implementation took about 4.50
seconds in the fresh stage; the audit took about 3.11 seconds. Both fresh
records have exit code zero and stable source/import inputs. The audit imports
the newly produced implementation output, and the inherited namespace excludes
both owned roots.

The actual audit traversal reports **9 owned declarations, 5 private
declarations, and 4 exported theorems**. It emits all four required public
contracts and the one required private helper. Its recursive axiom set contains
only `propext`, `Classical.choice`, and `Quot.sound`. These counts were derived
from the emitted actual-origin records; no generated declaration count was
assumed.

The independent readable verifier rehashed the original ZIP and all 14 copied
text files. It checked the immutable source/control pins, exact fresh commands,
recorded fresh output/import relationships, and 5,733 inherited mappings. It
also checked that the full fresh types match the independently reviewed
mathematical contracts. The original records are:

- [Plan](hosted-run-48500224010-attempt1/readable/run/plan.json)
- [Summary](hosted-run-48500224010-attempt1/readable/run/summary.json)
- [Fresh results](hosted-run-48500224010-attempt1/readable/run/strict-results.json)
- [Inherited namespace, lossless text parts](hosted-run-48500224010-attempt1/strict-inherited-parts/parts.json)
- [Fresh driver log](hosted-run-48500224010-attempt1/readable/run/logs/fresh-driver.log)
- [Original copied-file inventory](hosted-run-48500224010-attempt1/readable/index.json)

The copied-file inventory is derived metadata produced by the hosted workflow;
the source files, compiler logs, and controller receipts it identifies are
unmodified originals. The review confirms their text and receipt consistency.
It does **not** claim an independent download, rehash, or replay of all imported
compiled binary bytes. Cached dependencies count as progress; the two owned
roots' fresh compiler results and the independent contract review supply the
scoped acceptance evidence.

The trusted seed remained standard run `48464673709`, attempt 1, artifact
`16366073462`, whose actual checkout was
`b3c2fb08af0ea3f07de0d14779a44e7555f9b8d2`. The unchanged controller performed its
normal authenticated restore checks. That seed's failed old proof roots were
never treated as proof acceptance for this contribution.

## Preserved failure history

| Hosted run | Proof source | Outcome |
|---|---|---|
| `48484351109 / 1` | `4152c8c12dfbdfed2709d3403e1e2b4870d8000f` | Two implementation elaboration errors and style warnings; no fresh acceptance. |
| `48491677499 / 1` | `4dd8c3d1a9bb53528d3d1195623e15d55562dca2` | Implementation built; the audit rejected the reserved identifier `matches`; no fresh acceptance. |
| `48496093331 / 1` | `823065e09d10b0251c770b0f399ce9424fd15f50` | Both incremental roots and audit passed; strict implementation replay hit Lean's explicit 2,600 MiB memory limit; no fresh acceptance. |
| `48500224010 / 1` | `823065e09d10b0251c770b0f399ce9424fd15f50` | Both fresh roots and full audit passed with a 5,200 MiB budget. |

Original failed plans, summaries, logs, workflow bytes, and artifact metadata
are retained under `history/`. The implementation repair changed proof syntax
and made the existing composition typing explicit; all five theorem headers
were unchanged. The audit repair renamed one local binder and its two uses.
The final retry changed exactly one workflow value, `2600` to `5200`; proof
sources, audit, manifest, controllers, seed, and fresh gate remained identical.
Separate earlier local attempts ended with external SIGKILL and supplied no
fresh acceptance; their private local inventories are not included in this
public hosted evidence packet.

## Repeating the readable review

The verifier is
[verify-hosted-regional-readable-823065.py](verify-hosted-regional-readable-823065.py).
It reuses the reviewed audit checks in
[verify-regional-evidence-823065.py](verify-regional-evidence-823065.py).
It runs no Lean, Lake, package download, or cache mutation. To repeat its exact
artifact authentication, first check and reconstruct the one split original
receipt with the [small reconstruction helper](reconstruct-hosted-receipt.py):

```bash
python3 reconstruct-hosted-receipt.py \
  --output hosted-run-48500224010-attempt1/readable/run/strict-inherited.json
```

The helper checks all part hashes, line boundaries, ordering, the original full
SHA256 and Git blob identity. Omitting `--output` performs a read-only check.
The successful inspection reports in this packet describe the original hosted
artifact before this publication-only split; they remain unchanged.

While the original artifact is retained, place that
original ZIP at
`hosted-run-48500224010-attempt1/regional-readable-48500224010-1.zip` and run:

```bash
python3 verify-hosted-regional-readable-823065.py \
  --packet hosted-run-48500224010-attempt1 \
  --git-repo /path/to/unit-vector-flows-lean
```

The Git checkout must contain the immutable proof source commit. The script
reads its blobs without fetching or altering refs. A fresh compiler replay can
instead be requested through the repository's standard contribution workflow
using the unchanged regional contribution manifest.
