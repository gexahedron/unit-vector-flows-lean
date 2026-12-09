# Independent review: three additional prerequisite edges

Reviewer: `/root/paper_audit`  
Date: 2026-12-09  
Action: `ordinary-low-dimensional-compactification--limit-uniqueness`  
Proposal: `/tmp/jain-ba51/integration-plan/edge-proposal.json`  
Proposal SHA-256: `b02bf3d4086e29604b042f73913bf30abe9251caf8d93f0a39dd3505803fa1b3`  
Integration base: `2aa025536fa72dcfb520f676bd63e180e673e5e2`

## Read-only checks performed

The reviewer independently read the complete proposal and the immutable base Git objects. A small Python verification checked the original layout subtrees, every proposed edge title/identifier/path/arrowhead, node geometry, panel membership and prerequisite graph. It exited 0. No repository file or ref was changed and no Lean process was launched.

The current base's four locked layout/structure files are byte-identical to the earlier independently reviewed main `84f63ef1a3a47a45b55c679a1ae34cc17c07bddf`:

| File | Current SHA-256 |
|---|---|
| blueprint/frozen_layout.json | `73e6127b2acb8c6d62c1acbd4e76156e695f7317323fd3ec042b250e09ad7ff6` |
| blueprint/frozen.json | `b6bad774f065386994ce2b5cefc4a86b24284cecfcbce7f4aff33ea67f053a13` |
| blueprint/frozen.lock.json | `90ac88daf4eb48fd55c73d185883f7fd982ee5f10c12216cb9d719993aede31d` |
| blueprint/layout_areas.json | `3335c4f8db7bdbb01fd60f3d2630a7a0b3ffa872005ee337baac9c58ca12b43a` |

The original layout contains 791 node subtrees and 2337 edge subtrees. The proposal contains exactly three additional edge subtrees and no replacement of an existing node or route.

## Mathematical prerequisites

The three proposed sources are exactly:

- `collar-coverage--disc-native-convergence`;
- `collar-coverage--stage-slice-closeness`;
- `collar-coverage--trine-slice-closeness`.

Their current base-graph closures contain respectively 250, 134 and 48 nodes including themselves. Every reachable node exists and is proved; none reaches the target action. Each source is absent from the target's existing two prerequisites, so these are three actual additions.

The exact-source mathematical rationale remains the corrected prerequisite review, immutable Git blob [ff70eb4838a74015f0b25d7494f6a2bc23cadd94](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs/ff70eb4838a74015f0b25d7494f6a2bc23cadd94). Native-strip convergence is already an immediate ancestor of disc-native convergence. The full boundary-interior topology iff is not a premise; only its generic one-level body/energy reader and literal building identity support lemmas are used. The two slice action arrows record the accepted compact-mass theorem sources, without adding retained packet, weight, phase or whole-strip slice hypotheses to the uniqueness statements.

## Geometric anchors and preservation

Every edge title has the exact source-to-target orientation, and all three edge IDs are fresh. The unchanged target ellipse has centre `(3025.90, -3705.19)` and radii `(101.89, 27.32)`.

| Source | Source anchor | Target tip | Tip clearance from target ellipse |
|---|---|---|---:|
| Disc-native convergence | `(1559.77, -5053.13)` | `(3001.90, -3732.24)` | approximately 0.498712 px |
| Ordinary slice closeness | `(2037.21, -5789.44)` | `(3025.90, -3733.01)` | 0.5 px |
| Trine slice closeness | `(2082.21, -6663.89)` | `(3049.90, -3732.24)` | approximately 0.498712 px |

Each start is exactly the bottom of its original source ellipse to the stored coordinate precision. The arrowheads point down toward three separated top positions of the target, with a six-pixel length and a deliberate half-pixel clearance from its border. The Bézier control levels lie strictly between the endpoint levels, so the curves have no vertical reversal. Their controls remain between the endpoint horizontal coordinates and introduce no extension beyond the original viewport.

All three edges cross panels: the disc-face or nonlinear panel to the ordinary-limits panel. No node needs to move to satisfy the renderer's same-panel top-to-bottom rule.

## Result and remaining integration gate

No issue was found in the mathematical choice, source/target orientation, anchor geometry or preservation scope of this exact proposal.

This review concerns the three proposed subtrees before application. It does not claim that a final candidate metadata tree has already passed preservation checks or rendering. The actual candidate must still compare all 791 original node subtrees and all 2337 original edge subtrees byte-for-byte, permit only these three added routes, preserve the viewport/areas/header, and run the existing `python3 blueprint/build.py` without `--freeze` or `--relayout`. The usual action/source-audit, frozen lock, graph, references and rendered-output checks must pass on that exact candidate.
