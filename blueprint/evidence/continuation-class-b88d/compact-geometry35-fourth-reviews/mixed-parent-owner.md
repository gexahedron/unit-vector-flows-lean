# Compact mixed-parent junction: exact a3fb compiler repair

Status: source-only candidate; independent review and actual re-execution remain required.

Module: `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedParentJunction`.

Executed source `4f6d0ac539b38bead755b4863788573a1fa3114d` is replaced by candidate `0ce7dc874db0c8e27d62a4dc9d99ef5a599d00af`. The candidate was fetched back and matches the authored text exactly. Source SHA256 values are `045a6f1f68159a7eda2d7cdda0c3044a998f7ceb063bdd29a9385258e906fa56` and `6aa37a243d256c2d9f37778044a41e492836ff95951aea6ae1ce132190e81d68`.

## Exact diagnostic binding

The complete packet `bef461104d08b46b2823b25d91f816f6114dbb58` binds source `a3fb77fa74f8debf7c4d2b6d035d280539d351a2`, run **48782896665**, job **149975689697**, and raw SHA256 `5db7cecbdb22754cf30211acf5624693a6e375415ee140b0f71bc5de0c618fee`. I read the full mixed-parent owner block at canonical raw lines 2568–2600. The only primary errors in this owner are source lines 136 and 155; the later guard failure is their generated `sorryAx` cascade. No strict driver ran.

## Two bounded proof changes

1. At the signed-membership bridge, the compiler retains an applied embedding with map `pivot + compactBoundaryPhysicalOffset top z`, while the existing target writes the addends in reverse order. The repair copies `hSigned z` into `hz`, explicitly changes its type to that same applied map, and uses `add_comm`. The original `top`, `z`, `Zsigned`, `Zphys`, and nonzero pivot are unchanged.

   The exact defining primary is `JainFirst/Unconditional/ContinuationBubbles/CompactBubbleBoundaryRootMixedCleanBranches.lean`, blob `69af2af6216881181da22e9a2f8f74ddf3508251`, declaration `compactMixedBoundaryOffsetEmbedding` at line 49. I fetched this path at the executed source and separately read the blob.

2. In the signed parent-scale limit, the compiler's target retains `|distance n|`, whereas the existing endpoint-ratio theorem supplies the literal `dist`. The repair adds only `distance` to the existing `simp only` list. Unfolding its local definition lets the existing `abs_of_nonneg dist_nonneg` remove the absolute value. The original parent denominator, composed selector, endpoint-ratio theorem, and limit are unchanged.

## Preservation

Both replacements are unique. Applying their exact inverses reproduces the entire executed source byte for byte. The complete theorem header is unchanged, with SHA256 `473a599fbf789ff5412eee8b9afa518ad91f19f3f453f5873fd47aae00946459` (from the theorem keyword to immediately before ` := by`). The whole enclosing module prefix through the proof introduction is also unchanged.

There is one public theorem and no material definitions in this module. All imports, section variables, options, guard text, namespaces, and every other proof byte are preserved. No hypothesis, finite set, original map, payload, clock, or class target is changed. No new declaration, admitted proof, guard weakening, local build, or ref mutation is introduced.

Machine evidence: `1bbab239c95b890ae4eba27f487fe33b9b279ccd`.
