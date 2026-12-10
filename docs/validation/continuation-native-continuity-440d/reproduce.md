# Reproducing the original-family native-continuity contribution

This contribution owns `continuation-maps--breaking-native-continuity`, claimed
in issue #188. Its build scope is seven implementation roots and one exhaustive
audit root. A successful compiler run is evidence for the proof, with independent
review of the original contract, elaborated types, axioms and evidence still
required. The instructions below do not change the blueprint status.

## Immutable source inputs

| Role | Commit |
| --- | --- |
| Main baseline | `f733b04cb5f19babacbc90228efbb5179a9dc8e4` |
| Primary owned source checkpoint | `d66911d240fa17ae910f449fdb7a54b0c1396c82` |
| Equation-continuity predecessor, PR #134 | `ce64be11f681e2d7f4a14d503af8c8fc723df174` |
| Complete validation-only source union | `400b278e117ad0536615737c1e2e3cf2d386ec48` |

The validation commit has tree
`a3088ffbf0e78b4c7674a8f3c141d68a4a60271a`. Its branch is
`codex/continuation-native-continuity-validation-440d`. It contains the unchanged
primary checkpoint plus the 57 exact published predecessor source blobs. This
branch is for validation and must not be merged as a substitute for the
predecessor owner's integration. The primary contribution does not publish or
integrate the predecessor's separately gated raw evidence.

`validation-inputs.json` records every owned source's SHA-256 and Git blob ID,
and the 57 predecessor paths and blob IDs. The source union permits an ordinary
complete-checkout build without the local compiler namespace used to accelerate
development. Its eight owned Lean source bodies are identical to the primary
checkpoint. Later documentation or evidence commits do not change that proof
source identity.

## Exact owned manifest

The manifest is
`ci/lean/contributions/continuation-native-continuity-440d.json`. Every module
below begins with `JainFirst.Unconditional.ContinuationNativeContinuity.`.

| Suffix | Role |
| --- | --- |
| `Core` | Local coordinate continuity implies continuity of the identical map |
| `Interfaces` | Actual weighted source gauges and literal spatial tube readout |
| `Families` | Entire original closed neck ray, compact and moving families |
| `Paper` | All nine original paper cases, every member and both signs |
| `EquationAdapter` | Actual predecessor geometry proves regional readout continuity |
| `RetainedAdapter` | Apply that geometry to the identical supplied frame family |
| `PaperAdapter` | All-case theorem and exact named predecessor-family corollary |
| `Audit` | Full types, contract bodies, actual-origin and recursive axiom checks |

The first seven are the manifest's `roots`; `Audit` is its single `audits`
entry. The planner's `roots` array includes all eight. Other modules are build
dependencies, whose cached or rebuilt status must be recorded separately.

## Original mathematical prerequisites

The original action has these three prerequisite edges, which remain unchanged:

| Original action ID | Role in this implication |
| --- | --- |
| `continuation-maps--breaking-coherent-corrections` | Supplies the identical regional correction states and local continuity in their original inverse-gauge coordinates |
| `continuation-maps--breaking-equation-continuity` | Supplies the actual physical background and geometry used to prove full regional readout continuity |
| `continuation-maps--breaking-smooth-recovery` | Identifies the same literal tube maps as the intended recovered maps |

The continuity theorem applies to every supplied regional state family with
those coordinate-continuity properties. It keeps the original threshold `N`,
the entire ray `Set.Ici N`, the state, frame, weight and caller's gauges. The
target is the continuous-map space of the entire compactified square. The
concrete predecessor adapter discharges the regional evaluation premise; that
premise alone would not complete the original action. The theorem does not
construct the still-separate coherent corrections. See `proof-and-scope.md`
and `full-independent-source-review.md` for the mathematical argument and its
acceptance boundary.

## Fresh common gate from the complete validation checkout

Use the checked-in Lean toolchain and dependency lock. The repository's common
recipe is in `docs/build-cache.md`; the commands here select exactly this
contribution. Run them in a new checkout, preserving other agents' worktrees.

```sh
git clone --branch codex/continuation-native-continuity-validation-440d \
  https://github.com/gexahedron/unit-vector-flows-lean.git \
  continuation-native-continuity-validation
cd continuation-native-continuity-validation
git checkout --detach 400b278e117ad0536615737c1e2e3cf2d386ec48
git rev-parse HEAD
git rev-parse 'HEAD^{tree}'
elan toolchain install "$(cat lean-toolchain)"
lake --keep-toolchain env true
lake exe cache get
git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
python3 tools/lean/ci.py plan \
  --contribution ci/lean/contributions/continuation-native-continuity-440d.json
python3 tools/lean/ci.py build --plan .lean-ci/plan.json \
  --fresh --jobs 1 --memory-mib 10000
```

The two `git rev-parse` results must equal the validation commit and tree above.
`lake exe cache get` restores the standard locked Mathlib cache. An existing
compatible project cache can be shared through `JAIN_LEAN_CACHE`; a cold build
may take substantially longer. Ordinary Lake dependency tracking determines
which dependencies need compilation. Do not copy unqualified compiled files
into this checkout or use `lake --old`.

The explicit contribution plan is intentional. Adding `--base` against main
would also classify the validation-only predecessor files as changed roots.
Their integration and independent audit belong to the predecessor contribution.
This plan still builds all imported dependencies and freshly elaborates all
eight owned roots with `warningAsError=true`.

The gate writes its run under `.lean-ci/runs/`. Preserve `plan.json`,
`summary.json`, `strict-results.json`, `strict-inherited.json`, the eight module
logs, and the six generated compiler facets per owned module. Require the
summary status `strict-roots-passed-review-required`, exit code zero, a passed
and stable record for every owned root, and stable inherited inputs. A failure
or interruption remains a resumable checkpoint, not acceptance.

## Development acceleration and the recorded source union

The development run uses the repository's unchanged planner and `_strict`
entry point against a private qualified dependency namespace. The exact
invocation is recorded in its `invocation.json`. It records the compiler and
harness hashes, configuration hashes, and the entire dependency source cone
before and after the fresh run. The harness binding includes the source import
parser used to determine that cone. The two source-union records bind every project
module in that cone to the validation tree, and bind all eight owned bodies to
the primary checkpoint as well. This makes the composed local source input
explicit even when the working checkout's Git `HEAD` is the primary checkpoint.

The final dependency-join receipt must distinguish cached qualified producers
from freshly rebuilt dependencies. Development diagnostics are not replacements
for the final eight-root fresh run. `independent-cache-chain-review.md` explains
why sixteen affected predecessor implementations require new receipts after
five prerequisite output sets changed, while forty unaffected predecessor
implementations qualified for reuse. None of those imported binary bodies is
part of this contribution's export.

The exported local diagnostic and qualification scripts preserve their actual
development paths as evidence. They are not portable build commands without
configuring those paths. The complete validation checkout and standard common
gate recipe above are the portable reproduction route.

## Preparing the owned evidence packet

`export-owned-evidence.py` is a local preparation helper. It does not publish,
upload, merge, alter a source file, or change action status. It requires the
completed development common-gate run and its qualification directory. The
completion pointer must say `finished`, with exit code zero and stable inputs;
the helper also independently validates every owned strict record and its
actual source, log and output hashes.

```sh
python3 docs/validation/continuation-native-continuity-440d/export-owned-evidence.py \
  --repo /path/to/primary-checkout \
  --run /path/to/completed-common-gate-run \
  --build-dir /path/to/build-qualification \
  --completion /path/to/build-qualification/common-gate-active.json \
  --output /path/to/new-owned-evidence-directory \
  --check-only
```

After the final gate passes and the parent and independent reviewer approve
the helper and proposed packet, repeat that command without `--check-only`.
The destination must not exist. The helper prepares a new sibling directory,
checks that all selected inputs stayed unchanged, then renames that directory
to the requested destination. It leaves every original input in place. A
verification failure publishes no packet and cannot overwrite a previous one.

The packet contains only explicitly named files: the eight owned Lean sources,
their eight logs, exact common receipt file and per-module receipt values, six
owned compiler facets per module, source/manifest/configuration records, the
unchanged common harness, and a fixed allowlist of text provenance. It never
walks or packages a dependency namespace, peer archive, or predecessor output
directory. Imported-output hashes and source identities remain provenance;
imported binary bodies are excluded. The exported `inventory.json` and
`SHA256SUMS` bind every included file, while `export-verification.json` records
the checked source pins and ownership scope.

The helper is deliberately specific to the recorded development wrapper's
schema. A standard complete-checkout run above is independently reproducible
without that wrapper; it uses the usual common-gate `summary.json` rather than
the wrapper's completion pointer and source-union records. Do not relabel an
ordinary run as a development-wrapper run or fabricate missing provenance.
Review and archive its standard receipts directly.

Finally, independent review must reconcile the executed `Audit` transcript
with the seven actual implementation origins, all 23 named public types, all
13 contract bodies, and every actual-origin declaration's recursive axioms.
The allowlist is exactly `propext`, `Classical.choice`, and `Quot.sound`.
Source review, compilation, axiom review, evidence acceptance and upstream
integration remain distinct decisions.
