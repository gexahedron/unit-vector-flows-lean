# Independent exact original-root clock normalization repair

Result: PASS for the exact source delta below. Compiler acceptance is pending the retry.

## Observed root owner

OriginalAllRootExteriorJunction.lean:
ce98229ca114852b9e623e24f43083287182cc1f → 7fd6550873878554ca45f1c1b2da50ca63ab080d.

I fetched both complete sources and independently read the full diagnostic block in packet 20d14a9a24f9d06dac1fd18fc71757c169ceda54, from head e75cfae1dfb6ad0851e8c223217de4e360bc8653, run 48693140614 / job 149673418820, attempt 1. The packet records two primary proof mismatches at159/170 and the dependent axiom-guard cascades. Full raw storage is bound separately by manifest eecec2ad4349e84eef4ed4fa4391025fd30f0f81 and execution receipt ea2d20e522963310b63ac03b7124b1fa96f69901.

The new file is exactly the old file after both occurrences of
`simpa only [hLabel,Function.comp_apply] using`
become
`simpa only [hLabel,sel,Function.comp_def] using`.

The local sel is literally initial ∘ extra. The first error retains an entire function composition in hAt.comp and the alias sel in the expected target; Function.comp_def normalizes the former and sel normalizes the latter. The second error is the same original clock spelled initial(extra(...)) versus sel(...). No source sequence, strict selector, root label or filled target changes. All public headers, imports and guards are byte-identical. The existing nearest-root primary bcbb646981110325685055c1d4368ba375abd626 uses the same composition normalization.

## Grounded compact propagation

CompactOriginalAllRootExteriorJunction.lean:
ad7875b282a2995a96eccd84ab69e4f83e263f4f → bc0e4eec8403c89df40db9a2056602b05cd412ae.

The exact same two complete-file substitutions were checked independently. This is a preventive correction of the identical copied representation sites, not an observed compact compiler failure. Every public header, guard and other byte remains unchanged. The mathematical/source review 87a421b7a83380626524ca6aff5ca5da718d91fd therefore carries to the final compact blob without changing its scope: same original X/W/A, all original sites, ALL-root nearest comparison, arbitrary initial and later strict clocks, and the exact RootExteriorJunctions certificate.

Owner receipt for both changes: 796cb71b5f5b254bd87cb797a1d09a49dc70da35. No branch or control mutation was performed by this reviewer.
