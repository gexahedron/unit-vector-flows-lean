# Independent workflow pin update

Reviewer: `/root/rank_gaps`, 2026-12-08. This is a review of a cache workflow
revision and its one-pin update in the independent evidence validator. It does
not accept a mathematical build or change the original action's status.

## Exact reviewed bytes

| File or record | SHA-256 |
|---|---|
| Previously pinned scoped workflow | `cb34a78351335a06566af6f31a34ee0e53109c79f39d58732de110ea1470d2cf` |
| Applied, independently reviewed scoped workflow | `316272209d501b129f9340dfea2357032a735438f05b7149708efc10121f125c` |
| Validator before this pin update | `b015e2fdf091917c32644f3ea112f977c582f79aa3842ba646b3ad52feec712a` |
| Validator after this pin update | `11eb7a3ff69358952d86595ac035ae3ac80cf70608b6136f82cf712567be915a` |
| Unchanged 27-test suite | `8745b3bfd66befbe232a376fceb68d3d50aa5d6bc4220e2c0a8ca716e354cf28` |
| Separate workflow review by `/root/trine_equation` | `5d31de00afb333c13dc13f66843bed0f3b6882391358bd55b8275f2e7f81bada` |
| Separate final machine review | `b37cbb01c1d289eb0bab87c27659dac98e5e497e9e0898a67f83653a421f56dc` |

The workflow is
`.github/workflows/disc-equation-continuity-check-31c2.yml`. I read its complete
diff against mathematical source
`0d4a9043bdf9d80f03633203c182c5278475a565`, the final prefix-only adjustment,
the independent workflow review and its bounded control-test results. I also
mechanically parsed both workflow versions and verified that removing the new
fallback step, its cache-step ID, and the three declared cache-key changes
recovers the exact original workflow structure. Every other step, permission,
command, concurrency setting and required fresh-build gate is unchanged.

The final prefix is
`lean-v1-${{ steps.key.outputs.key }}-disc-equation-31c2-full-48183448529-1-`.
It preserves the native ABI partition and limits this workflow's restore to
the designated full-baseline namespace. The exact final workflow differs from
the intermediate `e819e121…` proposal only in three cache-prefix strings. The
intermediate proposal was never pinned in this validator.

## Authentication and proof checks

On a complete miss in that namespace, the fallback downloads artifact
`16228592514` from standard run `48183448529`, attempt 1. The producer's
mathematical build failed; its preserved dependency progress confers no proof
acceptance. The original source, integration, artifact and official log
provenance are independently recorded in
[the separate review](../cache-fallback-independent-review.md) and its raw
API snapshots.

The fallback requires the exact outer ZIP size and SHA-256, exactly the two
expected distinct regular member names, the exact inner size and checksum-file
contents, and the pinned inner SHA-256 supplied to the unchanged common
`tools/lean/ci.py restore`. It extracts no source or arbitrary member path.
The restorer's compiler/configuration identity, destination restrictions,
member hashes and conflict rejection remain in force. The large real archive
was not downloaded locally for this review; those body and compatibility
checks must pass on the actual runner before its cache is admitted.

I independently verified that all ten owned Lean files, including Audit,
remain byte-identical to source `0d4a9043bdf9d80f03633203c182c5278475a565`.
The common controls, exporter, configuration and audit pins are unchanged.
The validator still requires the exact designated source and actual integration,
successful fresh compilation of all nine implementation roots plus Audit,
private output and input stability checks, all nine actual declaration origins,
all 44 required public heads, exhaustive private/generated declaration coverage,
recursive axioms confined to Std3, and the original action's unchanged fields.

## Validator delta and validation

The only executable validator change is the `PINS[WORKFLOW]` digest. Its adjacent
comment now points to this explicit re-review. No other constant, branch,
acceptance condition or required workflow step changed. The 27-test file is
byte-identical to its prior independently reviewed version.

The existing command was executed after the pin update:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 \
  blueprint/evidence/disc-equation-continuity-31c2/checkers/test_validator.py
```

It exited zero: **27 tests passed**. The validator diff also passed
`git diff --check`. The separate workflow reviewer reports all eight bounded
archive-admission tests passed. These synthetic checks do not replace Lean
execution or acceptance of a real complete hosted packet. The next actual run
must be bound to its own exact source, integration, original ZIP and official
API/log evidence before this validator can report acceptance.
