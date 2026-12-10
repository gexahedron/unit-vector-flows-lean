# Independent procedure for reviewing the final raw evidence packet

Prepared by `paper_review` on 2026-12-10. This is a review procedure, not an
acceptance result. At preparation time the complete final producer packet
was not available. No run, root, audit or blueprint action is accepted by
this document.

The procedure was checked against the actual schemas and behavior in
`tools/lean/ci.py`, its unchanged `lean_gate.py`, the standard
`.github/workflows/lean-ci.yml`, the reviewed raw collector, and the final
contribution manifest
`ci/lean/contributions/continuation-preglue-closeness-20261210-69a1.json`.
It also follows the existing repository's strict companion and owned-import
checks, rather than inventing a second compilation route.

## 1. Fix the exact final producer and contribution

Record before reviewing the packet:

- Original repository, producer workflow, event, run ID and attempt.
- Original topic head and the actual compiled source commit. A pull-request
  merge commit is different from its topic head and must be retained as such.
- Provider artifact ID, URL, exact ZIP byte count and SHA-256 digest.
- Exact collector source hash, collector run/attempt, and its reviewed pin.
- The final source-review revision and the 16 implementation roots plus
  one exhaustive `Audit` root.

The initial source `f4cc968a7aae5832ba8618ca84e76b4f74007b70`, compiled as
`66d2aa63b1ae6bd1d223c93437902f1b046db9dd` in run `48462991651/1`, contains
only two implementation roots and its early Audit. Its packet may verify
that early checkpoint. It cannot certify the final 16-root paper endpoint.
Do not silently expand that old packet's scope or combine it with later
unqualified observations.

The expected final action is
`continuation-maps--breaking-preglue-closeness`. The expected plan root set
is the sorted union of the final manifest's 16 `roots` and its one `audits`
entry: **17 distinct fresh roots**. The expected audit implementation
origin set is those same 16 implementation modules, excluding `Audit`.

## 2. Authenticate transport and the complete original byte inventory

Use the reviewed collector's original provider records and successful
bounded-packet inventory, not merely its green workflow status. Check that
the retained collector source is the reviewed revision; the narrow raw-byte
escape-sequence correction is covered by its separate independent review.

Independently verify every retained packet member against the bounded
manifest's byte count and SHA-256, with canonical relative regular-file
paths and no duplicates or symlinks. The manifest itself is separately
hashed in the review record. Check its provider artifact digest, original
inner checkpoint checksum, source/attempt pin and selected run against the
saved provider metadata.

The original checkpoint marker must have schema
`jain-lean-checkpoint-v1`, the exact compiled source and all six exact
producer identity fields. Its complete `files_sha256` inventory must be
retained. All original tar members, including omitted borrowed cache bytes,
must have been verified by the collector against that authenticated
inventory. Rehash every retained `runs/...` member against both that marker
and the bounded packet inventory. Preserve the collector's explicit
`borrowed_binaries_included: false` and `checkpoint_code_executed: false`
semantics; do not claim a complete local dependency replay from this packet.

## 3. Bind source, configuration and compiler

Compare each of the 17 retained source files with the exact original
compiled Git tree, and with its `plan.source_sha256` entry. Compare the
contribution manifest with the reviewed final scope. Require a unique
current-source plan; its schema, action, sorted root set and audit list must
match, and `whole_project` must be `false` for this contribution.

The original summary must exist, contain that exact plan, and have the same
identity as the checkpoint marker. The identity must bind Linux/x86_64,
the actual recorded Lean/Lake versions, and the three original configuration
files `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Rehash those
files. Check the exact package revision lock, not just package names.

The expected official compiler SHA-256 is
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
The ABI key is recomputed from the complete identity using the same sorted
JSON serialization as `ci.py`; for the current unchanged configuration it
is `46bc52e7df9951794fac271d46a5013a`.

The retained controller files must match the unchanged reviewed controller
sources in the original compiled tree. At preparation their SHA-256 values
are:

| Source | SHA-256 |
| --- | --- |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| `.github/workflows/lean-ci.yml` | `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45` |

A controller change requires its own review. The evidence reviewer must
not edit these files to make a packet pass.

## 4. Require the complete original successful strict run

Check `summary.json` for `status == "strict-roots-passed-review-required"`,
`exit_code == 0`, exact plan and identity, and finite coherent start/finish
times. An incremental success, an interrupted run, or a successful collector
does not satisfy this condition. Preserve the original `acceptance` fields;
the independent reviewer issues a separate conclusion.

`strict-results.json` must have the exact single Audit entry and **17
distinct records**, whose module set equals the planned root set. Every
record must have:

- `status == "passed"`, `exit_code == 0`, and `inputs_stable == true`.
- The exact official compiler hash and the same source hash as the plan
  and original compiled source file.
- The original complete module log whose bytes match `log_sha256`.
- The original compiler command with warning-as-error enabled, one Lean
  thread, the recorded memory bound, exact private strict output paths and
  exact original source path. The current standard command has nine items:
  compiler, `-DwarningAsError=true`, `-j1`, `-M10000`, `-o`, the owned
  `.olean` path, `-i`, the owned `.ilean` path, and the `.lean` source.
- The gate invocation with exactly the same arguments after its executable;
  the reviewed gate only admits processes and appends resource limits.
- Finite nonnegative durations and start times consistent with the
  enclosing run.

Read `logs/fresh-driver.log` and the provider job log to confirm the actual
fresh-driver and each compiler invocation. Read the original module logs
for diagnostics; do not accept warning/error text hidden behind a summary.
Root logs can legitimately be empty when compilation emitted no diagnostic.

For every root require exactly the six original output companions:
`.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, and `.ir.sig`.
The exact output domain is `strict/<module-path><suffix>`, with no cached
or alternate output path substituted. Rehash all **102 final owned
companions** against their strict receipts, checkpoint inventory and packet
inventory. Require their files to be regular and present.

## 5. Verify fresh ownership and every recorded import

`strict-inherited.json` must have exactly the plan's `owned_roots`,
`inputs_stable == true`, and its original dependency-progress-only label.
Its complete `borrowed` map must be retained and hashed. Every target must
be in this original run's `strict` project namespace and map to the
corresponding original `.lake/build/lib/lean` source path with a valid
SHA-256. No owned module's `basename.*` may be present among borrowed files.
This must be checked against all 17 owners, including Audit.

Process strict records in their recorded dependency order. Start a known
input map with the complete inherited target hashes. After a successful
root, extend it with that root's actual six fresh output hashes under the
original absolute strict-run paths. Then require:

1. Every recorded project import is either a same-run inherited target or
   an earlier successful fresh owned output, with exactly matching hash.
2. Every directly imported owned module in the actual source is present
   in the input record through all six corresponding fresh companions.
3. If any owned module is imported, all its imported companions come from
   this original strict namespace and its preceding successful receipt.
   A cached or differently located owned import is a failure even if its
   basename or source looks correct.
4. Repeated external import paths have stable identical hashes across all
   root receipts. The actual dependency artifacts include private, server
   and IR companions, not only `.olean` files.
5. The final Audit consumed the fresh outputs of every one of its 16
   direct implementation imports, not previous cached proofs.

The complete original inherited receipt records the controller's
before/after byte-stability checks. Connect every consumed borrowed
compiler companion digest to the authenticated producer checkpoint/cache
inventory and the original source-qualified baseline or successful same-run
dependency build. The controller's `dependency_artifacts` additionally
globs ancillary `.hash` and `.trace` files beside imported outputs. Those
Lake metadata sidecars need not be individual members of the checkpoint
cache: report their receipt-bound stability separately rather than
claiming their raw bytes were retained or independently rehashed. All six
actual compiler companions still require their byte binding. Keep
the original restore/cache/build provenance from the provider logs. If a
consumed dependency cannot be connected to that provenance, record the
precise unresolved binding rather than calling a cache hit proof acceptance.
The bounded packet's missing dependency binaries limit local replay; they
do not justify inventing fresh checks that never ran.

## 6. Reconcile the complete fresh Audit transcript

Parse only the receipt-bound original
`logs/JainFirst.Unconditional.ContinuationPreglueCloseness.Audit.log` for
the following JSON row markers. The whole provider console also contains
the incremental Audit output, so scanning it without selecting the strict
segment would double-count and can accept the wrong execution.

| Marker suffix | Required domain |
| --- | --- |
| `PUBLIC` | Exactly 42 distinct required public names with expected actual origin and kind |
| `CONTRACT` | Exactly the eight reviewed predicate definitions, with complete body strings |
| `AXIOMS` | Every distinct actual-origin declaration, including private and generated declarations |
| `ORIGIN` | Exactly the 16 implementation origins |
| `TOTAL` | Exactly one consistent final summary |

The full marker prefix is `CONTINUATION_PREGLUE_CLOSENESS_`. Take the
expected name/origin/kind inventory from the reviewed source of `Audit`,
not from whatever names the transcript happens to report.

Every required head must be exported, non-private, of the expected kind,
and have the same type fingerprint in its `PUBLIC` and `AXIOMS` rows.
Each printed type must be nonempty and contain no omission marker `⋯`.
Every contract body must be nonempty and complete, with its source-reviewed
actual predicate semantics independently checked. In particular inspect
the native and paper closeness definitions and the two
`negativeConverges_preglue_closeness` / `positiveConverges_preglue_closeness`
types: same original witnesses, signed centres, literal normalization,
actual preglue and whole-map distance.

For every actual-origin row, require the origin to be one of the 16 owners,
unique declaration name, `unsafe == false`, `partial == false`, no new
axiom declaration kind, and recursive axiom set contained in exactly
`{propext, Classical.choice, Quot.sound}`. Reconcile all per-origin and
global counts by recomputing them from rows: declarations, private,
exported, required public, required kinds, contract bodies and distinct
axioms. The actual declaration/private counts are **not predicted in this
procedure**; obtain them from the complete execution and require every
summary to agree. Investigate every unexpected exported head outside the
reviewed public inventory before acceptance.

## 7. Bind the independent mathematical source reviews

Compare the recovered implementation and Audit hashes with
`source-review-paper_review.md` and `source-review-frontier.md`, respecting
their author-separated scopes. The independent reviews together must cover
all final implementation modules and Audit. If compilation required source
changes, review the actual changed source and update its recorded hash;
do not reuse an old review merely because the theorem name is unchanged.

Reconfirm the original action and unchanged prerequisites. The result
assumes exactly the original component smooth readings, original energy
sum, supplied phase-normalized necks and retained preglue certificate. The
paper producer discharges native confinement for all nine stored
constructors. No additional no-neck premise may appear in the final
elaborated types or definition bodies. Source review and standard-axiom
closure answer different questions and are both required.

## 8. Produce a separate bounded review outcome

Only after the actual packet passes the checks above, record the exact
producer source/run/attempt/artifact and collector identities, packet and
Audit log hashes, 17 successful fresh roots, 102 checked fresh companions,
actual declaration totals, owned-import freshness counts, inherited-file
counts and any replay limitations. Keep original receipts, logs, source and
provider metadata unchanged.

If any check fails or evidence is absent, give the precise failing root,
receipt field, source mismatch or missing provenance link. Successful
dependency or early two-root progress may be retained and reused after
qualification; it does not promote the final theorem. Any final blueprint
promotion needs the independently reviewed actual packet and actual final
source, not this prepared procedure.
