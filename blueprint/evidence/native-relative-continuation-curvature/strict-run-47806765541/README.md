# All-neck correction-bound validation evidence

This publication preserves the final compiler receipts and review records for
proof commit `54ce3384e31724ea978b53ad27bb91598b5cc5a6` and helper commit
`f545339008fab2f3711b3b035c27ebec9a0ab3f3`.

- Successful run: <https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47806765541>
- Run attempt: 1; job: `146586581425`.
- Original artifact: `16052889251`, 25,413,765 bytes.
- Original ZIP SHA-256: `87646aa2497284752f54898d2f1c778f4c31fc1e4df742441a9329b854e8070c`.
- Compiler: Lean 4.36.0; binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

## Contents

`receipts/` and `logs/` contain byte-exact copies for all 21 freshly compiled
strict modules: six implementation roots, their audit, and fourteen dependencies.
Empty successful compiler logs are preserved as empty files.

The complete 79-declaration actual-origin inventory is the raw compiler output
in `logs/JainFirst.Pairwise.NativeRelativeContinuationCurvatureAudit.log`.
It includes all 41 private declarations and all 33 required public theorems from
six origins. `audit/summary.json`, `audit/expected-sources.json`, and
`audit/NativeRelativeContinuationCurvatureAudit.lean` preserve the summary,
pinned required-head inventory, and exact Lean audit source.

`consumer/` preserves the independent consumer source, receipt, and compiler
output. Its three axiom reports, full moving theorem types, and uniform sequence
consequence were checked separately by the referee.

`validation-summary.json`, `binding-review.json`,
`referee-final-artifact-review.json`, `primary-provenance.json`, and
`acceptance-candidate.json` preserve the final independent reviews and primary
GitHub provenance. Absolute paths inside these original records are retained
unchanged as historical execution provenance.

`manifest.json` records every supplied file's original path, publication path,
byte count, and SHA-256. Files copied from the original authenticated artifact
also identify their original artifact member. Additional publication documents
can be added separately; the checker reports files outside this manifest.

## Check this compact publication

Run with Python 3 and its standard library:

```sh
python3 verification/verify_publication.py
```

To also compare all 21 fresh module sources and three configuration files with
a checkout, supply its path:

```sh
python3 verification/verify_publication.py --repo /path/to/unit-vector-flows-lean
```

The portable checker verifies the publication hashes, strict receipt and log
bindings, complete audit inventory, consumer source and axiom readback, and
consistency with the preserved successful reviews. It performs no compilation.

The original complete checks additionally examined all six output artifact parts,
all 9,641 actual import-closure source files, exact direct input artifacts, and
23 recomputed recursive source certificates. Those successful reports are
preserved here. Repeating those full checks requires the original artifact,
compiler, pinned dependencies, and proof source checkout; compiled artifacts,
caches, and the large closure files are omitted from this compact publication.
`verification/original/` retains the exact original independent checkers, with
their historical input paths, for reproducing that full environment review.

## Foundation and mathematical scope

All 21 listed modules compiled freshly with warnings treated as errors.
Pinned official external caches and unchanged validated project artifacts form
the inherited foundation. Their source, configuration, import, output, and
producer-receipt checks were retained. No fresh recompilation of that entire
foundation is claimed.

The exhaustive audit and the consumer use only the recursive axioms
`propext`, `Classical.choice`, and `Quot.sound`. The statements retain their
explicit mathematical hypotheses. The original broader paper actions remain
Open, as recorded in `referee-final-artifact-review.json`; their same-family
identification requirement is separate from these checked correction bounds.
