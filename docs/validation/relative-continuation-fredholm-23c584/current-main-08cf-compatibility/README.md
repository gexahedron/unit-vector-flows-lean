# Current-main compatibility: 08cf8847

**The original Fredholm action and its manuscript correspondence remain compatible. Proof acceptance is still pending; the last b048 build failed and its narrow repairs are reviewed separately.**

This review is pinned to main `08cf884729a8d1e4b99545643f33a60d35bae685`, tree `bfaa0ed86f994eb67746e5b452c241949c1e6d1f`, observed through the direct branch reference. It compares that source with `26720ddbff1c713fca17d8acbcf3a3062cc92008`.

## Exact change scope

The complete comparison has five commits and 213 paths. Its seven project Lean files are additions for ordinary-splice recovery and coefficient estimates. No existing project Lean file, import, compiler/dependency configuration, build controller, AGENTS instruction, renderer, template or geometry implementation changed. There is no overlap with the 62 contribution paths or 50 guarded proof inputs. The changed manuscript and milestones are the two affected context files.

The previous complete 43-root import graph had no missing internal module. Since all its imports remain unchanged, newly added module names do not enter that closure. This is a source-identity argument, not a claim of a new build.

## Original action and manuscript

The entire `continuation-analysis--parameter-fredholm` object is unchanged and **Open**, including assumptions, witnesses, dependencies and evidence text. Its canonical SHA256 remains `331d0f7e6150f5c4ad565a79922117ab629b7706b2b25e209be6f103b4512096`.

Both complete manuscript files were independently rehashed against their immutable Git blobs. The new manuscript blob is `5914ee71509bf392a22b4234b8f89041d7514719`, SHA256 `09072db9bb56b7d658881c006594a5cbea6320af546684db512a675683bb7ee7`.

The full original relative-family/Fredholm discussion at lines 1650–1785 is **byte-identical**: 7,032 bytes, SHA256 `26350b4135e4277d10331f2d81e9044428b34dc6bdcd82d9a76231491abcf72a`. It retains the same Hamiltonian H_(T,c), both selected b parameters, original endpoint equations and weight, and the distinction between the fixed-parameter state derivative and the derivative including the real neck parameter.

The substantive manuscript addition occurs later, at the weight argument. It explains local constancy using radial contraction of a small state in the same reference tube followed by a relative planar-shear homotopy, preserving the original full chord faces and coefficient labels, including zero neck. This adds no hypothesis or altered family to the Fredholm action. Later changes clean up coordinate terminology without changing the formulas.

The existing nine-case source review therefore remains applicable. This compatibility review does not claim that the new weight argument, weighted boundary identity, or all remaining global proof obligations have been accepted by Lean.

## Preserve the current pruning and frozen baseline

The upstream simplification removes nine nodes, of which two were Open and seven Conditional, and revises dependencies/evidence of four surviving Open nodes. The Fredholm target is neither removed nor changed. Current totals are 605 Proved, 79 Open and four Conditional, on 688 active nodes with 1,697 arrows.

The current frozen objects and pruned layout-area membership must become the exact future baseline. Removed historical actions must not be reintroduced. The target's own 21-member panel still has six other non-proved members after target promotion, so its completion flag remains false.

The six-output controls at `520450cb8dec0c6d78e8f9d9758d938ad993b385` were reread and fully rehashed. They derive node and arrow inventories from the exact baseline; they do not hardcode the older 697-node or 1,742-arrow values. Their layout-audit helper preserves every non-file-hash field and changes only the three derived input hashes.

Consequently this advance needs new exact current-main seed/preimage bindings and a later full materialization comparison. It needs no widened output allowance or new control algorithm. The current recorded geometry audit is preserved as upstream evidence; no full renderer or geometry replay was performed in this review.

No source, controller, rule, blueprint status or workflow was changed or triggered.
