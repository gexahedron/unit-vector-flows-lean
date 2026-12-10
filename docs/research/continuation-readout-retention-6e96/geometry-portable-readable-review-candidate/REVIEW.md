# Geometry readable verifier: portable run identity specialization

**Source-only verifier revision. Independent delta review pending. No actual portable admission, fresh receipt, audit result, or proof acceptance is inferred.**

This specializes the already reviewed geometry readable verifier with SHA256 `05235aaf51f32abc0d54ecc2ce871942c80c4c601728d375d8c0f512b09af926` for the actual new [run 48543416483, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48543416483).

The exact change is limited to three top-level identity literals:

| Constant | Original | New |
|---|---|---|
| `PRODUCER` | `a4d03e1f50b86201fc95da22fdb811ead7d459dd` | `36bd2e954ea0bb0a99c764d3eac8e4173e05e2f6` |
| `WORKFLOW_SHA` | `37b275d8e6cb60004abeaa3c70e6430f90a474dd8011e60c1bcbc193aa51f3b7` | `d494cc5744e7c351f31d45287abc860eafc58c063394dd0d86ff69be88bbc06c` |
| `RUN` | `48530196100` | `48543416483` |

Reversing these three replacements recovers every original verifier byte. Every verification function, condition, source/control pin, path rule, receipt check, canonicalization rule, owned-root exclusion, import relation and audit-parser invocation is unchanged.

In particular, the mathematical source remains `d80edaa713e4a0dbf202603a4e45513301485960`; all eleven source hashes are unchanged, including audit `3764d98bc551d3dba63a073df44fb0b3c3b02f0e0feabc3602143e22a85dad7a`. The contribution manifest, seven common controls, compiler/ABI, ten-owner audit parser and all fresh owner/audit requirements retain their original pins.

The new workflow text was independently fetched at immutable orchestration commit `36bd2e954ea0bb0a99c764d3eac8e4173e05e2f6` and matched SHA256 `d494cc5744e7c351f31d45287abc860eafc58c063394dd0d86ff69be88bbc06c`. The actual GitHub run API identifies run 48543416483, attempt 1, that same orchestration commit, push event, expected geometry validation branch and expected workflow path. It was queued when these identities were checked.

The specialized source has SHA256 `1c02e854c72dcbecc1e77fc612be924fc2866615710ea11df0bd9ce55af66bbe`, 16001 UTF-8 bytes. Only Python syntax/source-delta checks are intended at this stage. The original small artifact and full fresh audit do not yet exist for this review; the verifier has not been run against fabricated receipts.

The original qualification remains unchanged: copied original text and receipt consistency can be reviewed without claiming independent rehash or replay of the binary compiler/import artifacts. Full rendered mathematical contracts still require separate independent review.

No source or controller activation, compiler execution, workflow edit, cache mutation, or acceptance occurs in this revision.
