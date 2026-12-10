# Independent ReferenceAdoption record-label review

## Verdict and scope

The candidate makes exactly one semantics-preserving source correction to `ReferenceAdoption.lean`: the structure field label `planes` is written as `«planes»` under the active local notation named `planes`. The field still denotes the same Lean name; the right-hand expression and every theorem, proof, hypothesis, import, and elaboration limit are unchanged.

This is a source review supported by the exact compiler's parser definitions. It is **not** a direct v9 compiler diagnostic or a successful compilation claim. The queued v9 source remains the review baseline; this review itself changes no proof or helper ref.

## Exact byte comparison

Original commit: [9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b](https://github.com/gexahedron/unit-vector-flows-lean/commit/9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b).

Path: `JainFirst/Unconditional/RelativeIdentityRegularity/ReferenceAdoption.lean`.

| Binding | Original | Candidate |
|---|---|---|
| UTF-8 bytes | 9368 | 9372 |
| SHA256 | `d58444f7e132eaa68e4899920bd03d19ccf2e7bdc7aed0be8d2d718e7c485321` | `44515b887db3fa9f899445a1e995d48fb93c7a725ce245b9078b639d5c8a3ec0` |
| Git blob | `1c8e94ae387242ddd304b6434875b35ed5a2e4e4` | `0bfde8fc7d116c0c03ca1be8e4e862ad6f41688e` |

The reviewer independently fetched the original immutable GitHub source, replaced the sole line `    planes := planes` with `    «planes» := planes`, computed both SHA256 and Git blob hashes, and checked that reversing that sole substitution recovers every original byte. The reconstructed candidate matches the author's frozen candidate hashes. The difference is one label and four UTF-8 bytes. Hash implementations were checked against standard empty/abc test vectors and the original GitHub blob binding.

## Exact parser evidence

All references below are pinned to the toolchain compiler commit [611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).

- [Term/Basic.lean:278–298](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term/Basic.lean#L278-L298): `structInstField` invokes `structInstLVal`; its field-label branch uses `ident`.
- [Term.lean:470–480](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term.lean#L470-L480): structure instances use those structure-field parsers.
- [Term.lean:1010–1046](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term.lean#L1010-L1046): named argument labels also use `ident`, while the projection parser uses `rawIdent`.
- [Basic.lean:1081–1092](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Basic.lean#L1081-L1092) and [1295–1318](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Basic.lean#L1295-L1318): `rawIdent` explicitly permits keywords as identifiers; ordinary `ident` expects the identifier token kind.

Thus the structure label has the same reserved-token conflict as the named labels in the authenticated v8 ReferenceGeometry log (SHA256 `383ed3dd197cfde90f95bc86f4b1ca026ca4d602139e5863f9fdbe39e4adfadb`). This conclusion is an inference from the exact grammar and existing error family. It does not claim that v9 ran or failed.

## Preserved acceptance boundary

The source inventory remains 15 origins, 81 public heads, 11 expanded definitions, and 16 strict roots. The original action and its five prerequisites are unchanged. Fresh strict compilation, the exhaustive Audit output, and exact original-contract evidence review remain required before any status promotion.
