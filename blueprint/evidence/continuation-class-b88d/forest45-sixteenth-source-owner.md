# I16 original moving-forest upper-label inference repair

Status: source-only faithful candidate; compiler and fresh-audit acceptance remain pending.

## Actual execution and complete diagnostic

The executed source is `3db4b48add7bb2b522efbe2537edb8dddf0453de` at commit `d47b621b3c44bebfe301535dc15fbe35fa40357e`, run 48862386831, job 150256517426, attempt 1. The complete primary packet is `3106430467a989b1827a2015dd16665e5d07d2c0`. I read the entire owner block at raw lines 2534–2553 and structurally parsed the complete 272,839-character raw expression at line 2540, without truncating its operands. The canonical raw is 683,820 UTF-8 bytes with SHA256 `54ec3be7fcde280bc2f1e6a5ce0c21642da5f1cf53915ff55147aa2727916fb2`.

The actual missing instance is now reported as `HAdd` at source 110:12. Its two operand carriers contain the same underlying ambient type and exactly the same 820-character lower-label expression. Their upper labels have different elaborated forms: the left keeps `BraneData.support (upperBrane ...)`, while the right contains the expanded predicate `fun x => ∃ y, upperBrane.embedding y = x`. Structural comparison verifies the same seven model/instance/brane arguments and the same ambient carrier in that expansion. This is the very support defined in `JainFirst/NativeInterface/V2/Data.lean`, blob `892debbd5d2d239c59f8b0adb28b7dbc04dc31dc`, line 55, as `range b.embedding`.

The pretty-printer's private `termUp` complaint explains why the earlier diagnostic could not print the class, but is not by itself treated as the mathematical cause. The metric-derived and product topology expressions also differ syntactically. I inspected the pinned metric/product/Pi/PiLp constructors: they retain their inherited uniform/topological structures. The patch does not replace any topology. No runtime definitional-equality success is claimed from that static inspection, and no missing additive structure is asserted.

## Sole source change

Candidate: `70f8f655cbe1759c9d83c4085255a0d39d9a1183`.

At the node-class sum in the existing theorem header, replace:

```lean
            ∑ j,X.trees.coefficientNodeClass
```

with:

```lean
            ∑ j,X.trees.coefficientNodeClass (high := Uret)
```

This supplies the existing named upper support before elaborating `fun _ ↦ Subset.rfl`. The defining primary `OriginalFrozenCoefficientLabels.lean`, blob `7b5f474ae593177da8dc81b867f040f594eb62b5`, declares the implicit `high` parameter and returns precisely `PolygonClass (TopCat.of M) (stripLabels low high)`. The actual payload, node index, inclusion proofs, sum, same original maps and chosen forest are unchanged. There is no new premise, map, selection, class representative or mathematical identity.

The entire theorem proof, both local material instances, all imports/options/guards and every other source byte remain exact. The declaration-scoped diagnostic option is retained. This is one 15-byte insertion, with no line-count or position change: 9,836 → 9,851 UTF-8 bytes; 9,641 → 9,656 UTF-16 units; 182 physical lines / 183 split-LF entries.

## Honest contract binding and verification

The complete public header text changes only by that explicit parameter annotation; it is not claimed byte-identical. Old header SHA256:
`9c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d`.
New header SHA256:
`d4d172e247cfe53ac200b9ae4470981dfd823607872de5362213b351963d96a7`.
The theorem remains at line 88. Both full local-instance declarations at lines 73 and 76 are byte-identical.

The exact forward substitution and complete inverse restore the executed source. Candidate SHA256 is `0dfa679520fcbb32eed231380f6d5250ed9ac1cee90b05daf7d7567dcbfbdd80`. The candidate and this machine record were fetched back exactly after saving.

Machine evidence: `1bad5405e7e5a08afaa59aa6b46da6028a6a5ca9`. It records full source/header/control hashes, both unchanged material declarations, exact actual operand hashes and structural comparisons, and the pinned primary source identities. The local reproducible check is `recovery/paper-I16-high-label/check.py`; the full raw remains in the existing canonical log and packet rather than being republished here.

No branch, ref, workflow, active inventory, acceptance status or action status is changed. This candidate must pass the actual normal and fresh compiler run before acceptance.
