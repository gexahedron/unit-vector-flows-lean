# Current-main provenance supplement — 9 December 2026

## Pin and scope

This supplements [the 130a4866 preservation/rules review](https://github.com/gexahedron/unit-vector-flows-lean/blob/7ad787f14afccd0ab572fd12bd09072dfd4e33f8/blueprint/evidence/continuation-physical-phase-20261209-0b33/reviews/current-main-130a4866-rules-20261209.md).

Both `GET git/ref/heads/main` and `GET branches/main` identify current main as **`14389c1bebb71335e2ad8bbecb51409c475c9fc8`**, tree `2485c85248f8089af0787d2c4d8b496e04ac1b06`. Its parents are reviewed main `130a48663209262d4d44dec1590ba1e3719b1b23` and peer head `09144c50795b54a06f5c00096341b9c42d0e8110`.

This is the merge of PR #157, confirmed by its pull-request metadata: merged at 2026-12-09 19:44 UTC, merge commit exactly `14389c1b…`. PR #143's normalized response still supplies historical base `55b78eca9aec5798d00bb2602a1e9c0c935358f0`; that is **not** the current main ref and does not indicate a rollback. The review uses the actual ref and immutable commit trees.

Only this supplementary review is added on the private review helper. No peer, proof, main, primary, integration, claim or settings edit is made; no compiler/workflow or artifact publication is initiated.

## Complete change boundary from 130a4866

Eleven changed shallow Merkle subtree pairs were inspected, pruning identical subtrees and retaining newly added evidence trees by exact hash. The Git compare agrees on **268 paths: 263 added, 5 modified, 0 deleted**.

- **No pre-existing Lean file changed.**
- **No workflow, common gate, tooling, manuscript, AGENTS or lake configuration file changed.**
- `.github`, `tools`, `paper`, `archive`, `AGENTS.md`, `JainFirst.lean`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` remain byte-identical.
- Twenty-five Lean files are added under the wholly new `JainFirst/Unconditional/ContinuationJets/` tree, Git tree `b546139714fcf47cd60414df17156bcfa5ee274a`. They comprise 23 implementation modules and two audits.
- Two contribution manifests are added: `continuation-physical-jets-115850.json` (`a6c5ae7f735ab16dffcc8a2aa9b67ae927f33a01`) and `continuation-physical-jets-application-a822.json` (`7c4bb1f544a7c42853efc4b7e9a52be289f20e3b`).
- Added evidence trees: `docs/validation/continuation-physical-jets-115850` at `2a843db116b03c7ad2a336ce5022d398eb4f0022`, and `docs/validation/continuation-physical-jets-application-a822` at `43cb2a18c8b25d76b4e552592f41a6d3333ab2c1`.

The only five modified pre-existing paths are:

- `blueprint/dependency_graph.svg`: `0d4f2ec01a69564c6fc976d3e6b8a7deabf8e334` → `b23e0968ac30c263787bbf4bbdb51dc4ece38447`.
- `blueprint/index.html`: `c6a200fe1cc8a6f0bae9acaf4a86c5c71b10939c` → `012c6da3237ef46ebd0a21e6e506fa80cdf13492`.
- `blueprint/milestones.json`: `78aa3c4e202bfae9575947dbda59ee667d95d7bc` → `8dfa07ac9eb1ebf5c0a50c52a814f7e455f6c58c`.
- `blueprint/atomic/catalogue.json`: `d89b138f7ec6aab8b005bc60864d078801bb2605` → `357a5864d369a981a88839c9e0b838ea2711d889`.
- `blueprint/evidence/complete-source-audit.json`: `08537df5533702b401de7e698375199e49675881` → `46b3163c44fe94936ce0e80fd891d88b74a578b1`.

[Exact source comparison](https://github.com/gexahedron/unit-vector-flows-lean/compare/130a48663209262d4d44dec1590ba1e3719b1b23...14389c1bebb71335e2ad8bbecb51409c475c9fc8).

## Peer action and ownership changes

All 1,293 catalogue records were compared. Exactly one record changes: `continuation-maps--breaking-physical-jets` moves from **Open to Conditional**, retaining the identical statement, assumptions and four prerequisites:

- `continuation-maps--breaking-coherent-corrections`
- `continuation-maps--breaking-smooth-recovery`
- `continuation-maps--breaking-physical-equation`
- `continuation-maps--breaking-finite-energy`

This records the peer publication state; this reviewer has not independently reaccepted its mathematical proof or full artifact packet. Claim #152 is now closed as completed, with title identifying the Conditional result. Preserve this peer publication in any later phase candidate.

The entire phase action record remains identical and **Open**. `blueprint/coordination.md` remains exactly blob `3d4ef8aa00b2b4b2012c00144f80f034b8192fe8`, including sole active phase ownership by 0b33 and the released prior investigation.

New open claim #170 reserves `continuation-analysis--parameter-sections`; new claim #171 reserves `capped-weights--continuation-coherent-class-addition`. Their issue bodies explicitly exclude phase #143 and other continuation lanes. No phase ownership collision was found in this bounded refresh.

## Producer and predecessor provenance

At the read, Actions run **48385637495**, attempt 1, is `in_progress` with no conclusion. Its exact head remains `36152f9966cc77f7e13be7c58d9f74af4312dcac`, branch `codex/continuation-phase-equation-integration-0b33`, push workflow `.github/workflows/continuation-equation-phase-integration-check-0b33.yml`. This observation is not a passing compiler or artifact result and is not evidence that new main `14389c1b` was checked.

PR #134 remains open, draft and unmerged at unchanged head `ce64be11f681e2d7f4a14d503af8c8fc723df174`. Its latest read had mergeability recomputing (`null/unknown`); no claim is made from stale base metadata. Its original blocked raw-archive publication remains untouched. No blocked artifact was downloaded or published by this review.

Readable main branch metadata again reports `protected: false`, protection disabled and required-check contexts/checks empty. No new administrative settings audit was attempted; the prior review's access limits remain explicit.

## Remaining compatibility condition

This new merge changes no pre-existing Lean dependency source. It does **not** resolve the older, explicitly pending import-membership question for `DiscCollarPreglueCloseness.RadialFromCapture` and `DiscCollarPreglueCloseness.Shell`, whose imports changed between pinned integration main `0909d32d` and reviewed main `130a4866`.

The complete producer source graph still awaits original-artifact verification/static reconstruction. No membership is inferred from a partial plan, inherited artifacts, remaining-build list, or the newly added modules. Preserve all new peer sources/evidence and Conditional metadata when composing a future main-based candidate, and keep the running producer's exact identity distinct.

This is a source/provenance supplement. The reviewer authored some phase support modules and earlier integration tooling; this is not a non-author mathematical or full-artifact acceptance review.
