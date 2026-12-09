# Dependency compiler checkpoint 2

This snapshot records local dependency progress for issue #167 / PR #168. It grants no mathematical acceptance and records **zero owned fresh roots accepted**. The private compiler worker continues after this snapshot.

The gzip qualification manifest records the pinned Lean compiler, producer workflow/run/source, all selected source hashes, and the six recorded output hashes for each inherited project/external module. Its underlying producer used stock Lake `--no-build --rehash`; current dependency source identities and retained output bytes were independently checked before this local namespace was installed. Borrowed outputs remain in their original locations and are not included here.

`receipts/` and `logs/` contain completed compiler diagnostics. The original 2500 MiB memory abort for `ActualPositiveWeightContraction` is retained under `history/`; its sequential 3500 MiB retry passed. `logs-in-progress/` and `driver/` capture partial active-worker information and are not completion evidence.

`tooling/` contains the current local source-qualification/driver scripts. Their absolute paths describe this execution environment; moving them to another machine requires explicitly relocating the inputs, without weakening their hash checks. Current script snapshots do not retroactively label earlier diagnostics as scoped fresh proof acceptance.

The main contribution manifest and audit may gain further owned roots after the dependency plan used here. Every source edit requires a refreshed dependency graph/plan before final owned-root checks. The action stays Open.
