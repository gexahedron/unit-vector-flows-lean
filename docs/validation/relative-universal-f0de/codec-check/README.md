# Isolated audit-codec diagnostic

This workflow compiles a byte-exact extraction of the inactive metadata-free DAG V1 helper against only the official pinned Lean 4.36 standard library. Synthetic fixtures check constructor preservation and metadata-specific rejection. It imports no project or Floer module and grants no proof acceptance.

The frozen helper source is `FrozenAuditV1.lean` (SHA256 `5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f`). Only `CodecCheck.lean` is compiled. `source-manifest.json` binds its exact bytes, the copied helper slice, and the ordered successful/rejected fixture lists. The driver validates the full official archive, compiler and shared-library hashes, fresh isolated inputs/outputs, warnings-as-errors, and the exact terminal diagnostic summary.

The proposed diagnostic branch has read-only repository permissions and does not alter the active six-origin Audit, contribution manifest, proof branch, blueprint or common project checker. A successful diagnostic is not a real-kernel-type check. Before any DAG audit is used for proof acceptance, its exact reviewed source must run in the common fresh project plan and every required actual type, origin, recursive axiom and original contract must be independently accepted.
