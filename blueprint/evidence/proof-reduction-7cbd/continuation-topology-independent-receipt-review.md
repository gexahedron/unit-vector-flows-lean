# Independent PR282 compiler and original-contract review

Status: **PASS — original compiler receipts, exhaustive Audit, complete public types, and full original-contract fit independently accepted on 10 December 2026.** The original `strict-results.json`, `strict-inherited.json`, plan, summary, and both fresh module logs have now been extracted without alteration and checked. No compiler, axiom, or mathematical adapter remains pending for this contribution.

## Exact source and compiler scope

The reviewed source head is `5ec8e231f83b2a0805b6d8531187bd7ed7b39cff`. The actual compiled PR merge is `cbc16c22bf901587c5d80a5a005db05cdb2eaf25`, with first parent `57721fb0fd8483fda57451baae12a994f5db7b20`. Compiler run **48640393013**, attempt **1**, job **149488064670** completed successfully. These identities are distinct from any later integration commit.

The rejected earlier run 48635655996 is not used as acceptance evidence: its stale event base could include unrelated incoming changes. The accepted run uses the validated actual first parent, discovers exactly one contribution manifest, and has exactly two fresh owned roots. The manifest action is the existing `continuation-maps--one-dimensional-compactification`.

| File | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationIndexOneTopology/Openness.lean` | `2088b28e9a27307008297a48d878634ad71c930960c11c901524823f12d9ebaa` |
| `JainFirst/Unconditional/ContinuationIndexOneTopology/Audit.lean` | `6f4b1b1ef86d8b5aba329e96bb876358c0a12a4c0b0a3f684e0cc849de6e5318` |
| `ci/lean/contributions/continuation-index-one-topology-7cbd.json` | `4f61aa2d688091b282959edb66978f691632885162105091b2f736f28209b0ad` |

The implementation and Audit bytes are unchanged from the reviewed two-name-fix revision 53dda25d. The last source-head change only makes the existing validated first-parent scope and topic concurrency rules apply to this branch. Neither `ci.py` nor the compiler gate was changed for this contribution.

## Original receipt provenance and verification

The original successful-run artifact is **16455585011**, 3,671,805,545 bytes, ZIP SHA256 `b7047b363dd3ba9ca273207c33e973f7941700d14203ea67114d0f60a1c63400`. Its original checkpoint tar has SHA256 `172318588cfc0d05051b74fd2e342721f06070dc769160eaa6028728ab4debc9`. Because the connector could not materialize that large ZIP, a separate read-only extractor at commit `725b41d02073f42e2bb48f1de2f329833f3e5567` verified its authenticated API metadata, complete ZIP digest and size, exact two ZIP members, full compressed-tar digest, all 102,691 tar members, and every retained receipt against the original manifest. The extractor source was independently reviewed by another agent. It did not invoke Lean, edit PR282, alter the compiler gate, or regenerate any compiler evidence.

The extraction run is **48645378994**, attempt 1, job **149505912698**. Its small artifact **16455612078** has 5,541,945 bytes and ZIP SHA256 `781b8827884fac1b3a2f5cd5b8bb7d4f5e2037414f6c6e08567bfc8834dc201b`; I downloaded it and independently verified that digest before reading it. The original run directory is `runs/1796935220857394729/`.

The exact original plan uses base and comparison base 57721fb, actual source merge cbc16c22, the single intended contribution manifest, the two intended roots, and `whole_project = false`. Its summary reports `strict-roots-passed-review-required`, exit code zero, with the same plan and compiler/configuration identity as the original checkpoint. Both strict records pass with stable inputs and exact source hashes. All **13,650** borrowed dependency artifacts are stable, and neither owned implementation nor owned Audit was borrowed. Each fresh output hash matches the original packed output inventory. The Audit imports both the freshly produced `Openness.olean` and `Openness.olean.private`, with hashes equal to the corresponding implementation outputs.

The actual compiler is Lean **4.36.0**, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; compiler SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`. Both root records and the checkpoint identity agree. The original toolchain, Lake configuration and dependency lock hashes match the reviewed repository files. The fresh Audit log's full public-type and actual-origin records match the independently fetched original job log exactly.

| Original receipt or review | SHA256 |
| --- | --- |
| `strict-results.json` | `362352a0d5e3d8db0279ee1930280fd9bab8f9287541af9f21a199a23540b7f0` |
| `strict-inherited.json` | `8e5951b8b9ebffc4f06848bb963a403f2845ccc2b80115dfc6ec354ebf1e7e79` |
| `plan.json` | `96c272e4d37443255ac8a43af52e6a587a87d0a284d4773e34a031be611d62e2` |
| `summary.json` | `55a74dfdfa0e46155d1359eae0ec8ac13e0c5b150db1f53a747e7ca85955b571` |
| Fresh `Audit.log` | `7529138e839e68a8d29d4b44eeaea9a7313ebdaf9219a5e5f6d4c04f363b0e50` |
| Fresh `Openness.log` (empty successful output) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `extraction-receipt.json` | `d131a023d5fb7494e4fd967d8ff46122b19fdb9f6986e32a5f89d83b67fff3cb` |
| Independent `fresh-audit-review.json` | `78577b32a0ba5eb624ae3c861cfc2db198ea2344c2ad13a2884a0ee8ac3b2fbe` |

The executable independent verifier is retained as `audit_fresh_receipt.py`. Its successful output is `fresh-audit-review.json`. The complete public types and all originating declarations are retained separately; their full text was read, not only their summaries or fingerprints.

## Complete public types and exhaustive axiom inventory

I independently fetched the complete original job log, SHA256 `58ee1b543600dd2664a4faf76046ca0c88fbf814d30b058e69fa55be58914741`. I parsed only the records after the direct fresh Audit compiler invocation at 20:40:59 UTC, using private outputs under `runs/1796935220857394729/strict/`. The earlier incremental output is not counted twice. Both fresh compiler commands use `-DwarningAsError=true`.

I read all three complete elaborated theorem types, including the full middle type in a separate untruncated read. They preserve the original family, parameter, positive-weight chart interface, boundary tracks and branes, and complete continuous chord paths. The index-one fibre is the original subtype of the full compactified-square native-map space. The additional second-countability instance in the third theorem holds for each original finite-dimensional target.

| Public theorem | Complete type length | SHA256 of printed type |
| --- | ---: | --- |
| `isOpen_hasRetainedIndexOneMap` | 9864 | `b61b0d1668264ccf6a9f90fa1486f04f1498364c318b29b6d656e87e4c5c6979` |
| `indexOneFibre_locallyReal` | 19640 | `e7f891b845b831ad05c920bd9fdca42623af52b5d89fa485ac6659149bc7282f` |
| `indexOneFibre_secondCountable` | 10120 | `c07231333d7fac98d2101cfbfb398ded79215df8996e23d3435baa26731a78e9` |

The Audit imports the implementation both publicly and with `import all`, enumerates declarations by actual module origin, checks exported heads and closed full types, and recursively collects axioms for every originating declaration. The fresh inventory has **9 declarations**, including **5 private or generated private declarations**, the three required public theorems, and one generated public `Fact` instance. The five private definitions have empty recursive axiom lists. The four theorem declarations use only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, additional axiom, hidden theorem origin, incomplete type rendering, or open elaborated type is present.

## Original-contract fit

The old compactification action concerns every original fixed-K index-one fibre, without quotient by translation, with precisely the two allowed ordinary/continuation breaking types. Its full original record is preserved in `original-compactification-record.json`. Its existing direct supplier is `continuation-maps--breaking-coverage`; the entire ancestry of that supplier must remain.

The omitted adapter in the earlier review was real: a chart on a full native carrier need not restrict to an open real chart on an arbitrary indexed subtype. The new proof addresses the **existing retained index predicate**, not an arbitrary supplied integer function. It keeps the original chart `C` at the witness, uses smoothness of its same fixed-parameter section to obtain continuity of the actual derivative, and applies openness of Fredholmness, its index, and surjectivity. The original fixed-parameter zero homeomorphism carries that neighborhood to an open neighborhood in the original native carrier. At each nearby zero, `C.core_of_native` recovers the original core membership; local index equality is then composed with the original equality to this same chart's centre index. Thus the original retained index-one predicate is open. The previously accepted real coordinate restricts through that open subtype. No chart, datum, chord, weight, brane, or native map is reselected.

The result supplies the one missing interior-topology input to the accepted `FaceCollars.exists_compactification`. The full application remains on the original carrier `I ⊕ F`:

| Collar theorem input | Exact retained supplier |
| --- | --- |
| `I` and its topology | Existing `IndexOneFibre`, `NativeFibre`, and `nativeStripMapHomeomorph`/subfibre homeomorphism, with the original full compactified-square topology. |
| Local real charts | New `indexOneFibre_locallyReal`, for that exact original retained-index subtype. |
| Lindelöf property | New `indexOneFibre_secondCountable` and the standard implication; the original finite-dimensional targets are second countable. |
| Finite full face carrier `F` | Existing full breaking-carrier finiteness deduction and its retained index-zero compactness, autonomous-orbit, complete-middle-chord and isolation suppliers. The finite carrier includes all original faces, including empty and self-fibre cases. |
| Original collars | Existing same-map recovery/open-embedding construction and retained proper-ray cofinal-tail presentation. Reciprocal ray coordinates change coordinates only, preserving exact physical images and tails. |
| Interior convergence | The original `.inl` native convergence relation already is whole-square map convergence; use the exact native-strip/map homeomorphism. |
| Boundary convergence | Still-Open `continuation-maps--breaking-coverage`, with every old physical-tail quantifier and both breaking signs preserved. The cofinal-tail identities retain the original closed-strip jets, native levels and total energy. |
| Unique limits | Accepted `ContinuationLimitUniqueness.Native.native_limit_unique` and `Paper.admissibleFamily_native_limit_unique`, covering all nine ordered interior/negative/positive cases. |
| A convergent subsequence of every sequence | The original energy, ordered-level/bubble extraction, class/index conservation, index-one level control, broken convergence and certified unbroken-limit deduction. Their existing Open analytic producers remain charged. |

Consequently, once these unchanged suppliers hold, the accepted collar theorem constructs the requested compact Hausdorff first-countable one-manifold, with its original interior open and dense, boundary exactly the full two-type face carrier, and precisely the original sequential convergence relation. Weight extension and count identities remain separate actions.

This supports retirement of the redundant compactification assembly action, after compiler acceptance, by replacing its consumer edge with its identical original breaking-coverage supplier. It does **not** make the still-Open analytic suppliers proved or unconditionally formalize the whole geometric compactification today. No new action, extra analytic hypothesis, independent witness, restricted face set, or stronger unproved convergence interface is introduced.

## Integration boundary

The compiler evidence covers the tested merge and exact source hashes above. Later main `80916e15` contains a peer's newly added homotopy end-breaking preglue modules and metadata. The separate authenticated main-advance comparison reports no changes to any existing Lean source, compiler controls, lockfile, toolchain, or imported topology dependency. That dependency-drift check must be retained separately; the earlier compiler run must not be relabelled as a run on the later integration commit.
