# Separate qualified expanded-cache runner

This exact runner passed Python syntax validation and its `--prepare-only` path before the executor went offline. Preparation rehashed 750 original modules and 12,031 original receipt/input/output files for `NativeCoreAudit`. It created only private source/output views in `validation-expanded`; it did not invoke Lean or modify the prior native-core namespace. All actual compilation continues through the unchanged repository `lean_gate.py`, with the same single worker lock as the earlier local lane.

The native-core source cone is 767 modules: 750 qualified inherited modules and 17 fresh modules (12 implementation owners, the canonical audit, and four original prerequisites). The full cache qualification contains 3,047 original modules and is recorded in the sibling `qualification-8eb785` evidence directory. Exact large qualification and metadata files remain on the task-owned disk mount; their hashes and sizes are pinned here.

Preparation command:

```sh
python /workspace/library-files/jain-0b33-runtime-wwot0pf9/validation-expanded/qualified_diagnostic.py --prepare-only JainFirst.Unconditional.ContinuationPhysicalPhase.NativeCoreAudit
```

Remove `--prepare-only` only when actual local compiler ownership and available memory permit. Source snapshots in `validation-expanded/source` are immutable during each run. After an authorized source repair, copy only the exact repaired owned source from the pinned checkout into that view before starting a new check. The runner has a 100-fresh-module bound and will not silently start the full 373-module rebuild.

No new proof result or action acceptance is claimed by this preparation. The executor became unavailable while saving an optional metadata-reproduction helper; no local Lean worker was active. The saved runner was recovered from its exact earlier source and SHA256-checked against the locally prepared bytes before this commit.
