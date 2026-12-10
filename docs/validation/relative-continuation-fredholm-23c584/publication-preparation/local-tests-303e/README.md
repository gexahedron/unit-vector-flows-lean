# New local tests for the disabled blueprint controls

This checkpoint adds new focused tests for the four production controllers at `303e68e776d9b415775c2d0f95c5f4ff29280f11`. It changes no production script, template, Lean source, workflow, blueprint file, or action status. The exact source commit has no dedicated blueprint-control test suite in `tools/lean` or the contribution's publication-preparation directory; this is new coverage, not a rerun of an earlier suite.

## Executed result

All **31 tests passed** under Python 3.12.16. The retained complete log is `test.log`; `test-receipt.json` records the actual command, test names, source and template hashes, timestamp, and result. Four separate real command-line invocations also rejected the committed disabled requests before creating outputs; their complete stderr and source identities are in `disabled-smoke-receipt.json`. All four production scripts passed Python syntax parsing. Production source and template bytes were rechecked after execution and remained unchanged.

Run the focused suite from the repository root with:

```sh
python -B tools/lean/test_relative_parameter_fredholm_blueprint_23c584.py
```

## Coverage and isolation

The tests exercise the exact 43-root admission contract (37 implementation roots and six audits), reject the superseded 42/36 counts, duplicate manifest roots, and incomplete owned inventories. The complete comparison fixture uses three nodes, retained peer contracts, an actual incoming dependency, one derived ready border, complete HTML and SVG, full embedded source rows, and frozen metadata. Both permitted existing source fingerprints are accepted only with their exact before/after hashes; a third source path is rejected. Negative cases alter the target hypothesis, peer contract and audit, frozen position, arrow geometry, complete HTML, generated peer source hash, SVG node inventory, ready-border state, payload boundary, and timestamp. Shared path, symlink, and duplicate-key rejection and disabled no-effects behavior cover all applicable controllers.

All enabled admission data is visibly synthetic and exists only inside fresh temporary directories. The committed request templates remain disabled. Git reads for these fixtures are mocked with exact synthetic object/diff responses; unexpected commands raise. Unit-test subprocess execution is blocked. No actual provider artifact, Git remote, Git mutation, Lean execution, current project blueprint, or publication was used. Materializer, preparer, and native publisher coverage here is limited to their disabled gates and applicable shared parsing/path checks; their enabled transport is not claimed tested. The complete-page tests exercise the production comparator on a small synthetic document, not the live generated page.

These tests support control design review only. They neither establish Fredholmness nor grant proof or publication acceptance. The single running Lean producer and its exact-source independent evidence review remain the acceptance gate.
