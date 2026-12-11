# Fresh compiler evidence for the continuation sliced-inverse construction

Proof source: [`23de6fc9dfe111497c9338837d4ce601d9c1f0fa`](https://github.com/gexahedron/unit-vector-flows-lean/commit/23de6fc9dfe111497c9338837d4ce601d9c1f0fa).

The final scoped fresh run completed successfully for all five implementation
modules (`Algebra`, `TwoPatch`, `Uniform`, `Splice`, `Finite`) and both audit
modules. Each root was freshly elaborated with `warningAsError=true` and one
compiler thread. The unchanged common controller recorded stable source and
import hashes, compiler identity, complete commands, output hashes, and log
hashes. The raw controller acceptance fields are preserved: independent
mathematical and evidence review remains distinct from compilation.

The exhaustive audit covers **20 implementation constants**, including **18
exported** and **two private** constants. Its required source-declared public
inventory has **14 theorems and one definition**. All recursive axioms belong
to `propext`, `Classical.choice`, and `Quot.sound`.

## Packet contents

`evidence.tar.gz.b64` encodes one deterministic gzip-compressed tar archive.
It contains 71 files: all 42 owned compiler output files and companions; all
seven exact source modules; the three locked configuration files, contribution
manifest and unchanged three common build controllers; the complete run plan,
summary, strict results and inherited-dependency receipt; all nine raw logs;
the parsed complete audit transcript; and a per-file hash/size inventory.

The archive is **823,659 bytes**, SHA-256
`1a3b0373a369048ad76da32e6fe15515b11dff326bce6bd0525906e96c61d413`.

The packager checked every source against the frozen Git commit and its compiler
receipt, every output and log against the fresh receipt, and all 68 distinct
imported-artifact path/hash pairs against retained bytes. The fresh private
namespace's intentionally removed borrowed paths were resolved through the
unchanged inherited-dependency receipt to their original source artifacts.
Full external compiler/package binaries are not duplicated in this owned packet;
their exact compiler/configuration/import identities are retained.

For convenient direct review, this directory also exposes the complete fresh
summary, strict results, raw exhaustive audit log, and parsed audit transcript.
`packet-manifest.json` binds those same underlying payloads and the encoded
archive. The durable packet retains every full log without truncation.

## Verification and reconstruction

Run the verifier from any working directory:

```sh
python3 reconstruct.py
```

To retain the verified archive and extract its files into a new directory:

```sh
python3 reconstruct.py --output evidence.tar.gz --extract unpacked
```

The verifier checks the base64 file, compressed archive, complete member set,
and every payload hash before optional extraction. It rejects duplicate or
unsafe paths and symbolic/hard links. Existing output files/directories are
not overwritten.

To repeat the compiler check, use a checkout at the exact proof commit and the
pinned Linux Lean 4.36 toolchain/package revisions. Restore a compatible native
cache using the repository's common checkpoint tooling, then run:

```sh
python3 tools/lean/local_ci.py --state .lean-ci-replay plan --base HEAD \
  --contribution ci/lean/contributions/continuation-sliced-inverse-9068.json
python3 tools/lean/local_ci.py --state .lean-ci-replay build \
  --plan .lean-ci-replay/plan.json --fresh --jobs 1
```

## Mathematical scope

This evidence establishes the conditional operator constructions in the five
owned implementation modules. The original continuation action remains open:
its retained native component/cut operators and quantitative geometric estimates
have not yet been instantiated. The explicit reduction and its remaining native
hypotheses are reviewed in `../operator-review.md`. The remote native-dependency
checkpoint recorded in `../remote-checkpoint.json` is available for that later
application and grants no mathematical acceptance by itself.
