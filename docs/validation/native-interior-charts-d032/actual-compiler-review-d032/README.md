# Independent review of actual D032 compiler evidence

**Compiler-evidence verdict: passed.** This review independently checked the
actual successful hosted packet, not only the checker source or synthetic
fixtures. All 19 fresh receipts and all 114 physical owned output companions
match. Every direct owned import uses an already completed fresh six-tuple in
the same private namespace. No Lean compiler or transported executable was run
by this review.

Original-contract and actual declaration/audit acceptance are complementary
reviews. This compiler review does not itself change the action's mathematical
status.

## Exact producer and packet

- Provider run: [48373133683, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48373133683).
- Artifact ID: `16327771620`.
- Provider ZIP: 11,379,747 bytes, SHA-256 `5682c8cc91fc38fb4d98608f803addcac1b4462bfecb44eac92a42d166584040`.
- Fixed PR head: `e0c40ba3bd9495f53750c074550e77c5d20307a0`.
- Actual checked integration: `a00ab7760efa6ae715e366a0757c2ba2f44e5018`.
- Actual integration base: `53cb74c56ca869acc0db338fcf8856d998e4b278`.
- Original manifest SHA-256: `32f6cd92cc94a4535513c76e193a937783e24a8c76cece6e53dec7b175a2da78`.
- Actual pinned-checker report SHA-256: `12cae7180239824493e7c83abb0116738efc71b6134502338daf4b8dbac3ebd5`.

The actual two-parent integration relation, the original contribution and all
19 transported source files agree with the corresponding immutable Git objects.
The packet was checked at that integration, not retrospectively relabelled as a
build of a later branch or main commit.

## Actual receipts, files and imported bytes

The independent reviewer streamed and rehashed all **169 regular tar members**,
checked the complete manifest and inner gzip checksum, and compared the **114
physical owned output hashes** with their original strict receipts. Every root
has exit code zero, stable inputs, the pinned Lean 4.36 compiler hash and exactly
`-DwarningAsError=true -j1 -M6000`. All 18 implementation logs are empty; the full
193,575-byte Audit log is retained and matches its receipt and driver log.

The actual source imports and receipts yield **42 owned import edges**. Their
252 companion bindings equal the exact earlier fresh output tuples. The actual
records are serial, and all dependency completions precede their consumers.
AuditD032 imports all 18 completed implementation roots from that same namespace.

There are **1,178 actual imported-file bindings** across the 19 roots:

| Binding | Count |
|---|---:|
| Earlier fresh owned outputs | 252 |
| Original stable inherited project files | 715 |
| External files | 211 |
| Total | 1,178 |

Those records refer to **731 unique input paths**, with **zero cross-root hash
conflicts**. All 44,551 entries in the original inherited inventory retain the
expected original Lake-source/private-destination relationship, the global
stable-input result, and exclusion of every owned root. Every actually imported
project file is bound either to a freshly produced owned output or to its exact
original inherited hash. No project import escapes that private namespace.

Original strict-results SHA-256:
`df91c02e13816ba219bf593f89e7dafbdff8808b6a94ec09969d4d8891970af5`.
Original inherited-inventory SHA-256:
`8c5b07edfeb4e9d175ae90067742e03bb1a3a910a249d706f7f13126ddbb72a7`.

## Actual serial order

All rows below passed. Elapsed seconds are the original receipt's wall-clock
measurements, not measurements made by this review.

| Order | Root | Imported-file bindings | Recorded seconds |
|---:|---|---:|---:|
| 1 | `BaseForwardPhysicalCore` | 45 | 8.006 |
| 2 | `BaseRankUpper` | 97 | 27.299 |
| 3 | `BaseRank` | 57 | 11.087 |
| 4 | `LocalDimension` | 32 | 1.106 |
| 5 | `OpenChart` | 25 | 1.023 |
| 6 | `ChartIndex` | 64 | 4.557 |
| 7 | `BaseSlice` | 83 | 9.289 |
| 8 | `ClassOpen` | 110 | 3.639 |
| 9 | `StageClass` | 90 | 10.756 |
| 10 | `StratumTransport` | 25 | 1.029 |
| 11 | `BaseStratum` | 50 | 7.176 |
| 12 | `ProperSlice` | 51 | 7.462 |
| 13 | `ProperStratum` | 50 | 5.453 |
| 14 | `Ordinary` | 18 | 5.957 |
| 15 | `RetainedTrineChart` | 142 | 11.116 |
| 16 | `RetainedTrineStratum` | 76 | 6.652 |
| 17 | `Selected` | 18 | 2.725 |
| 18 | `ConsumerD032` | 25 | 8.159 |
| 19 | `AuditD032` | 120 | 10.315 |

## Preserved independent review

| File | Bytes | SHA-256 |
|---|---:|---|
| `review_actual_compiler_records.py` | 19,995 | `145bd9299bf4cd759000a5d6a74fa1cbaec34ffc7f720ba09d48a2b2ad5d89de` |
| `actual-compiler-review.json` | 45,318 | `f434db76b7dfad29849a535ef04d1ffbf1857c59fc785a5a491a8864e09b9686` |

The prepared reviewer passed on the actual packet without any source correction
or gate relaxation. Its JSON retains every root's output six-tuple, source/log
hashes, actual order, timing, direct owned imports and actual import counts.
It independently recomputes the evidence counts and compares them with the
pinned checker's actual result.

Replay accepts `--repo`, `--artifact`, `--run-json`, `--artifact-json`,
`--checker-report` and a new `--output` path. Use the exact original ZIP and
captured authority JSON named above; the repository must contain the immutable
checked integration object. The output path must not already exist.

## Limits

The packet deliberately excludes borrowed dependency binaries. Their exact
original stable source/destination and imported-file records are cross-bound
here; this review does not claim to recompile them or independently rehash their
physical bytes. External inputs likewise retain their original stable receipts
and cross-root consistency, without claiming that the packet contains every
external binary. The authenticated hosted execution and pinned compiler/common
build gates remain trusted infrastructure.

The complete actual axiom/type/body audit and the original paper/blueprint
contract require the separate author-independent reviewers. This result is
compiler-evidence acceptance, not whole-project or whole-conjecture acceptance.
