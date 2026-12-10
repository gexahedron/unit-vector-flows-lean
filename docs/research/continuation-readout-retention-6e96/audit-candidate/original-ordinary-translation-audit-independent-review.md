# Independent review of the prospective original ordinary translation audit

**Result: PASS for the bounded source inventory, audit mechanism and record-parser design. UNCOMPILED; no actual audit execution or kernel acceptance is claimed.**

The reviewed research checkpoint is `1b0effaeb8d7e0c4fe68905fb5cdb9247ed3f79f`, under `docs/research/continuation-readout-retention-6e96/original-ordinary-translation-audit-candidate/`.

| Artifact | SHA256 |
| --- | --- |
| Unchanged `NativeOriginalOrdinaryTranslationOrbit.lean` implementation | `6b5fa20261045849dca5a35b0d3aa07d88184f5a0fbe45cd15cefb971df00aaf` |
| `NativeOriginalOrdinaryTranslationAudit.lean`, 22,528 bytes | `eb9081d0b6302bd7f5a72a084afc5cd4c1ae033a3b15b0e218bec1f907b472bc` |
| `verify_original_ordinary_translation_audit_records.py`, 16,274 bytes | `3c9fcaa5a66ce90625e7c8b7fae9ea892311deafe56b069c1c9d57e46d2b84cb` |
| Two-root contribution manifest, 307 bytes | `c893159a3c3224eff1944a2832372e0bd3177353c87824dffd93abcb4092f99d` |

I independently fetched the immutable public files, checked their complete byte hashes, read the entire audit and specialized parser inventory, and compared them with the previously reviewed original-directional template at `46732eceae402a6364cb09c32ba4ed234785f704` (audit SHA256 `019bdd188afd5fcb21d355d5f268d203d49224de4b1bd9885b7f2725ecd84087`).

## Exact contract inventory

The sole implementation owner is `JainFirst.Pairwise.NativeOriginalOrdinaryTranslationOrbit`. Its two required public declarations, both of kind theorem, are:

- `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_originalOrdinary_translation_of_stageWeight`
- `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_originalOrdinary_translation_of_originalPacket`

The sole explicit private contract is the theorem `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.originalOrdinary_translation_of_ambientEndJets`, resolved only within that implementation owner's actual compiler-origin bucket. There are no public or private definition-body contracts and no explicit structure contracts. The implementation's anonymous local Fact instance and every generated declaration remain in the exhaustive actual-origin traversal. The three theorem commands are not an assumed total for compiled declarations.

The manifest selects exactly this implementation and `JainFirst.Pairwise.NativeOriginalOrdinaryTranslationAudit`; it does not include an unrelated previous audit. The implementation copy has the exact previously reviewed corrected source hash and retains both `include hw in` commands.

## Preserved audit mechanism

The owner is a direct public import and a direct import-all. The direct-import allowlist permits only that owner, Lean and Init. Required declarations are checked by their precise compiler module index, name, kind and public/private visibility. Namespaces are not used as an origin substitute.

The complete core from `let kindOf` through the end is byte-identical to the reviewed 019bdd template after reversing only the disclosed record-tag, diagnostic/package-label and helper-comment substitutions. The normalized old-core SHA256 is `fbcea7bdffa0fbd66c8f42ffd2924a11cf8cf1038d0d48c7f4c6bf4fc573cd66`.

Every actual-origin constant, including private and generated constants, is traversed. New axioms, unsafe or partial declarations are rejected. Types, every available stored body and recursor-rule right-hand sides are checked for open terms; definitions, theorems and opaque declarations must have available stored bodies. Recursive axiom collection is restricted to propext, Classical.choice and Quot.sound. Every printed required contract must be present in the exhaustive traversal.

Both public types and the private helper type are rendered in full with proof/binder expansion settings and ellipsis rejection. Fingerprints reconcile those printed contracts with the actual-origin records. Dynamic origin, private/exported, stored-body, rule and axiom totals remain computed from the environment. Zero explicit body/structure contract counts do not disable the exhaustive safety checks.

The checker prints types; it does not semantically infer that a printed type contains the intended retained StageWeight, Hamiltonian, nonstationarity, stage or packet premises. Independent mathematical inspection of those actual emitted types remains a necessary later gate.

## Parser specialization and bounded checks

The parser's `def verify` through EOF is byte-identical to the reviewed ed5aa/534e engine, SHA256 `b66e537d4c14549c58d0a8482baf16d51926b863d35dc5688ba87b4a0e1c72b8`. The specialization changes the exact audit hash, record prefix, description and inventory. It binds one owner, both precise public theorem names, the one private helper at its own origin, and zero explicit body/structure contracts.

Using the exact local copies after matching all four hashes to the immutable public files, I ran Python AST parsing, the parser's source-inventory function, a direct comparison with the implementation's explicit theorem commands, and manifest agreement checks. These passed. An empty log was rejected for absent printed contracts; a changed audit source was rejected by its hash check. No Lean or Lake command was run.

No concrete source/API or inventory blocker was found. This report certifies the prospective design only. It does not certify generated counts, a successful elaboration, a source-bound fresh compiler run, artifact receipt consistency or independent replay of compiled binaries. The overall breaking-sliced-inverse action remains Open.
