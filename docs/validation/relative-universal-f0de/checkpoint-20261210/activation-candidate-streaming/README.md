# Inactive seven-origin streaming Audit candidate

This directory contains a separate preparation artifact. It does not replace the active six-origin Audit, the frozen seven-origin candidate, the contribution manifest, or any implementation source. No Lean process was launched.

## Exact source

Candidate:
`JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean`

SHA256:
`53b7a65e2c204778993f4db1cde0d6a30547d60e28a9f1968fd4febe8ef609e1`

Inputs:

- Frozen seven-origin Audit: `78364013c4252d58ee1ebee6b1ff4db77972d42e2848c60cfae57f3f1fc58e02`.
- Approved active stderr-emission source: `9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31`. An exact snapshot is included as `approved-six-origin-Audit.lean`.

## Exact change

The stderr emitter, its preceding standalone `set_option stderrAsMessages false`, and the four common phase-marker sites are copied byte-for-byte from the approved active source.

Five complete evidence payloads now use that emitter: AXIOMS, ORIGIN, SUPPLEMENTAL_TYPE, DEFINITION_BODY and SUMMARY. Their existing JSON fields, values, order and full raw expression serialization are unchanged.

Two additional small PHASE records identify the supplemental constructor-type and literal definition-body serialization stages. They contain only phase, owner and name. They confer no acceptance.

The candidate retains all seven implementation origins and twenty-four required public heads; actual origin, public visibility and declaration-kind checks; every owned private/generated declaration; recursive axiom checks restricted to propext, Classical.choice and Quot.sound; the mandatory public packet.mk constructor type; the mandatory public sectionMap definition body; and all 7/24/1/1 completeness guards. No type, constructor payload or body is shortened, normalized, omitted or replaced by a digest.

## Source preservation proof

`derive_candidate.py` binds both source hashes, applies only the recorded exact string transformations, and reverses those transformations. The reversed bytes equal the frozen seven-origin source exactly.

It additionally checks that the entire scope/supplemental inventory block and indentation eraser are byte-identical, that all full raw-expression sites remain, and that the original active and frozen files are unchanged after preparation.

- `source-proof.json`: SHA256 `198b97ad5ad14519e1ce67a9c6ad666d5d0fdda0e651a303779ba60d1e4b6f56`.
- `inverse-operations.json`: SHA256 `b31f79ab4900ed8169ceb0c8cf1e97aa5b36cc09146e90c19ecaf6418868c60a`.
- `streaming-delta.patch`: SHA256 `8e19dbd5c113e2961f3aac82a0106569e9ae82df97e92d4aee507e22a236bf77`.
- `derive_candidate.py`: SHA256 `1ddad1e6e7f1101785b0ad1638149c04744521f3854af276bac2a9fce7db09f1`.

No compiler/controller configuration or memory limit changes are included. Independent exact-byte review remains pending. Activation remains with root after core Audit acceptance; the activated seven-origin source still requires fresh elaboration and complete Audit acceptance.
