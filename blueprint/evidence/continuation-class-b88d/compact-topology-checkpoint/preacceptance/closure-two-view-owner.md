# Held closure worker — current dual-view renderer compatibility

**Prepared source-only adaptation. No blueprint action, status, layout, branch or workflow was changed. No build or rehearsal was run.**

The original one-action closure worker `e9fcfb7e0f894250c75f33f2790f50368da1b000` was reviewed against main `a88794d87db6301991840def3ad15b0447ce6d82`, exact tree `56159ad51ef81816fced6e245e625daf2dcefa61`. The current renderer is `blueprint/build.py` blob `6abecfc97b95d5ebc8bc51d49217ae35834ae9d7`, replacing `1bc256b7d383668c855748a0b674c34716f8972c`.

The Git commit/root/blueprint-tree binding was fetched directly. Only the bounded relevant renderer/asset entries are recorded; no expanded repository input manifest was published.

- Candidate worker: `e80ab03516cf9115de4a9bff9232b2af18219dcc`.
- Candidate SHA256: `e9bcb66e40eb9c023e9efa1bc26f129105cde5fafaf06ae69b67250048ca72d3`.
- Exact four-region delta, protected-function hashes, source bindings and syntax result: `53ff1d402098e3d50c151d941604b9b99689f221`.
- Carried prior independent worker review: `0dc6fff186108ea0eee744ec0b2e6130baee62da`.

## Concrete compatibility issue

The current unchanged renderer always writes both its original grouped view and the new dependency-tree view. In addition to the five previously declared outputs, it writes:

- `blueprint/dependency-tree.html`;
- `blueprint/dependency_tree.svg`;
- `blueprint/tree-layout-audit.json`.

It also requires `dependency_tree.lock.json` and `dependency_tree_layout.json`. The old worker would reject a correct fresh build because those three outputs were not permitted, and its independent render checks covered only the grouped SVG/page.

I read every changed renderer hunk and the relevant current geometry interface, locked-layout rendering, page generation and dependency generator. Current `geometry.py` is `309f9f006aede24bac49bd7e4c0e5d3058376d96`; its ungrouped path checks the complete graph without panel/area frames. The shared template is `710acf5d62e72cf88c684c9c1e080a5f2ed48f25`. The new generator `global_tree.py` is `b095913bede82d260491f360dbe6f1a8c2de9d6b`; it runs only for explicit layout generation. The worker continues to invoke exactly `python blueprint/build.py`, without any freeze, relayout or tree-refresh flag.

The current grouped lock retains the compact panel layout; the tree lock retains its separate complete ungrouped layout. The preparation edits neither one.

## Exact bounded adaptation

Only four source regions change:

1. Declare the three additional outputs, protect the two additional frozen layout files, and name the two existing view/output mappings.
2. Authenticate both existing layout locks when copying the fresh bound inputs.
3. Apply the existing geometry, node/status/border, embedded SVG/payload/count and audit checks independently to both views. Check each current view selector, require both pages' complete mathematical payloads to agree, and bind the exact current layout-audit file maps.
4. Capture both existing SVG geometry signatures before the unchanged build command.

The permitted renderer output set is exactly eight files. Both layouts must remain byte-identical and both SVG geometries must remain identical modulo the same original paint/status attributes. Archived and bundled history outputs must still be byte-identical. All other copied assets remain protected by the unchanged exact snapshot/file-set checks and output whitelist.

Complete inverse replacement recovers the old worker. Python AST parsing passes. The only changed functions are `copy_bound_inputs`, `check_render` and the two-view capture inside `main`; only existing constants `OUTPUTS` and `FROZEN` change, with `VIEWS` added.

## Acceptance and one-action boundary are unchanged

The complete `proof_gate`, `verify_proof_sources`, `mutate_one_action`, `geometry_signature`, `load_builder` and `snapshot` functions are byte-identical to the prior independently reviewed worker.

The worker still requires fresh exact input hashes, the same original action contract, full accepted proof-stage evidence and an independently reviewed acceptance seal before output creation in assembly mode. All five stage entries remain required, including the three stages still awaiting acceptance. It still changes only the intended node's status/files/evidence and corresponding digest/count bookkeeping in an unpublished output copy. It performs no Git or publication operations.

The historical 5540 rehearsal request is not rebound or activated. Eventual use requires a fresh final-main request and local input binding, exact accepted source/compiled semantic evidence, and the separate assembly seal. The current conservation action remains Open. This preparation establishes source compatibility only; it does not claim a successful current-renderer build.
