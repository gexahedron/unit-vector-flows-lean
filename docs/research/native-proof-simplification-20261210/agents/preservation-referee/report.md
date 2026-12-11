# Independent preservation referee report

**Verdict: PASS for the original eight-cut snapshot.**

Reviewer: `/root/build_basis`. Date: 2026-12-10. Baseline: `b8a70fa9593ce6608692b0c32701b776537c02a9`.
This is an independent structural, geometry and source-preservation audit. I wrote and ran my own read-only Python checks against baseline Git objects and the current files. I did not import or invoke the author migration, layout engine or blueprint builder, compile Lean, consult models or spawn agents.

The snapshot has 771 actions: 615 Formalized, 147 Open and 9 Conditional, with 2,122 arrows. The baseline had 779 actions: 615 Formalized, 155 Open and 9 Conditional, with 2,207 arrows. Exactly eight Open records were removed; no actions were added and no surviving status changed. Twelve surviving records changed and 759 remained equal as complete JSON records.

The eight retired IDs are:

- `collar-coverage--disc-nonstationarity`.
- `continuation-analysis--parameter-index`.
- `continuation-homotopies--end-breaking-recovered-index`.
- `continuation-homotopies--parameter-gluing`.
- `joint--base-zero`.
- `pair-square`.
- `pair-square--local-height-zero`.
- `vertex-model`.

## Independent checks

- **Graph and prerequisites:** independent recursive ancestry computation detects no cycles or dangling prerequisites. Both baseline and result consist exactly of the target and its prerequisites. For every one of the 771 surviving actions, every prior surviving ancestor remains a prerequisite transitively. Additional ancestor relations were recorded separately; none were lost.
- **Original records:** all eight retired current-baseline records are preserved exactly in `blueprint/atomic/catalogue.json`. The before-history file preserves exactly the 20 affected original records (eight retired plus twelve changed), and their original decisions, mathematical references and active source reviews match baseline Git bytes parsed as JSON. Its full original alias map equals baseline `milestones.meta.aliases`. No older catalogue ID was lost; every overwritten catalogue version is also preserved in the before-history records.
- **Frozen layout:** every surviving node's complete frozen SVG JSON subtree is identical to baseline, not just its centre. Every one of the 2,105 shared old edge subtrees is identical. Seventeen new rewiring edges were added and 102 old edges removed. Viewport attributes and the graph transform are unchanged. Panel metadata differs only by removing the eight retired IDs from memberships.
- **Actual rendering:** independent XML parsing confirms that both `blueprint/dependency_graph.svg` and the SVG embedded in the actual `blueprint/index.html` have exactly 771 nodes and 2,122 prescribed arrows. All surviving numeric node geometry and shared old edge paths/arrowheads match the baseline rendered SVG exactly. Embedded and standalone geometry agree for every current node and edge, including the 17 new edges. No preview directory was used.
- **Frozen metadata:** all frozen-lock file hashes match the actual files; lock counts are 771/2,122. The frozen mathematical structure matches the active records. Mathematical references and active source reviews cover exactly the current nodes, and all 771 active review node hashes independently recompute correctly.
- **Production source preservation:** I independently read baseline Git tree entries and recomputed Git blob IDs from the current file bytes for 11,166 protected files, including all 11,065 tracked Lean sources, production Lean controllers/workflows, paper sources, configurations, blueprint builders and templates. Every protected file is unchanged. No new production Lean/controller/paper source was found. The SHA256 of the sorted protected path/mode/type/blob-ID inventory is `7c2fe9f808ec29c239d38d27dd7b510c92de638b68fc6956cb03964f26f99f8f`.
- **Conditional cancellation guard:** `vertex-zero` remains Conditional, and its sole direct conditional guard is now the same `pair-square--local-height-curvature` that was already its baseline ancestor; that curvature action remains Open. The metadata still explicitly retains `hSquare` for the identical selected finite matrix and compatible coefficients. `NativeHeightFiniteVertex.lean` is byte-identical to baseline and retains all six literal `hSquare` occurrences. `TrineKleinHilbertHeightConstructedFiniteVertex.lean` is byte-identical too: its baseline and current theorem both contain the explicit `nativeHeightFiniteMatrix ... * nativeHeightFiniteMatrix ... = 0` antecedent. That wrapper has zero camelcase `hSquare` occurrences in both versions; it has not lost a premise.

## Snapshot fingerprints

- `blueprint/milestones.json`: `1c0036789f997954a2351b6860b8fa23bdc22ed84f363a761701446dc65e34af`.
- `blueprint/frozen_layout.json`: `43e61e7e15f355db6ed07e0a55bf520556fb398254c44423574230edd297a2c0`.
- `blueprint/dependency_graph.svg`: `e7b85b4b5fe74aa5368637725b08f5e3b70308fdf1d938f76859ea4c67482cb4`.
- `blueprint/index.html`: `62a71fb64b0e921fd45ad3fff4460913939278cd3eed3b2d6ca363c5b9f68321`.
- `blueprint/atomic/history/native-proof-simplification-20261210-before.json`: `0c57a34f13e811ea0bbfea7a3f59b867c711b5e54caf808134108e3c7a31e932`.

## Limits and peer-integration boundary

This verdict establishes preservation and structural accounting, not an independent proof of the eight mathematical substitution implications; those require the separate native/algebra/original-contract reviews. No theorem, source cache, compiler receipt or mathematical acceptance was created by this audit.
This report covers the pre-PR199 snapshot against `b8a70fa9`: 615/147/9. Root reported that main advanced to `84fe85a96c4bd38ac53fa432f9518a33a140c968` with peer PR199. Those peer changes are intentionally not incorporated into this verdict. A separate integration-ready check is required for their exact node/audit/source preservation and the expected combined 615/146/10 status counts.

Raw verification: [verification.json](verification.json). Additional ancestry was introduced at five existing downstream nodes (no prior ancestor was lost); the exact added relations are retained in the raw record. This does not add actions, and the mathematical justification of those replacement dependencies belongs to the separate substitution reviews.
