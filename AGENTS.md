## Google Drive

- Always access Google Drive through the browser, including Docs, Sheets and Slides.
- Never use Google Drive skills or connector tools.

## Lean build cache and handoffs

- Use the common build/checkpoint tooling described in docs/build-cache.md in an isolated checkout. Check for a compatible Linux checkpoint before starting a large dependency rebuild.
- For local builds/checkpoints, use `tools/lean/local_ci.py`; it selects one artifact cache for related Git worktrees while keeping plans, logs and strict outputs private. Keep pinned `ci.py` and `lean_gate.py` unchanged unless a separately reviewed controller update requires it.
- Seed a fresh Mac worktree only through `tools/lean/provision.py` after coordinating an idle producer. Never use an ad hoc full `.lake` byte copy or share a mutable `.lake/build` directory. Project seeds are unqualified diagnostic progress, not proof acceptance.
- A packages-only seed contains no project outputs. A new shared cache does not recover old manual native progress: identify a compatible project artifact baseline before building, or stop and report it rather than starting an accidental large cold rebuild.
- Before cache cleanup, inspect APFS private/shared allocation. `du` totals include shared clone blocks and do not establish recoverable disk space.
- Keep independent contributions in separate PRs, with one action and explicit implementation/audit roots in a uniquely named ci/lean/contributions JSON manifest.
- Preserve the source commit, CI run/attempt, checkpoint URL and remaining failing root in handoffs. Successful dependency progress from a failed run may be reused after input verification.
- Cache hits and compiler receipts do not grant mathematical acceptance. Keep the existing fresh owned-root checks, exhaustive axiom audits and independent original-contract/evidence review.

## Blueprint header

- Keep the main blueprint header limited to the project title, status legend, proof-area navigation and zoom/fit controls.
- Do not display a revision subtitle or operational verification, producer, platform, replay or integration-status prose in that header.
- Do not display “Archived routes” or another archive-navigation link in the main header. Preserve the archive files and historical formalizations.
- Keep verification details in the evidence metadata and documentation. Future revision updates must preserve this header policy.
- Rebuild the actual `blueprint/index.html`; do not deliver updates in a separate preview directory.

## Blueprint nodes and pruning

- Each active node represents exactly one self-contained mathematical statement or action. Split independent conclusions and obligations into separate nodes; do not bundle them in `Formalized`/`Remaining` lists, a scope paragraph, or a record-construction title.
- Give each action its own honest status and precise hypotheses. A narrower proved implication does not close an unmet geometric construction.
- Keep only the prerequisites of the chosen full proof in the active graph. Prune unnecessary tasks whether completed or unfinished, including obsolete alternatives, duplicate conclusions, verification chores and proof-development history.
- Preserve pruned Lean formalizations, source references and original node records outside the active blueprint. Never reintroduce a task merely because an older revision included it.
- When splitting properties of selected data, keep the same selected witnesses throughout the proof.

## Blueprint layout

- Keep the visual areas and smaller panels in `blueprint/layout_areas.json` separate from the mathematical node records.
- Ordinary status and evidence updates must reuse the frozen node positions. Do not regenerate the layout as part of those updates.
- Show a bold border on an Open node exactly when all its inputs are Formalized; keep its Open status unchanged and recalculate the border on every rebuild.
- Keep those borders visible at Fit zoom with a restrained adaptive width; do not use either a thick fixed-width ring or an outline that disappears in the overview.
- Use softly tinted pill buttons for the header's proof-area navigation.
- Inside every visual panel, place prerequisites above their results. Do not switch individual panels to a left-to-right layout for compactness.
- Every dependency arrow must exit below its source node and enter its target node from above, including links between panels.
- Use one shared snark-atlas quadratic bend geometry for every arrow, with the same SVG path consumed by Canvas; do not mix Graphviz splines with sharp orthogonal links.
- Keep opposing arrow travel in separate routing lanes; shared segments may bundle arrows only when they travel in the same direction. For arrow-only changes, use `--relayout ... --routes-only` to preserve every node, panel and area position.
- Use `blueprint/build.py --relayout` for an explicitly requested visual reorganization; it must reject changes to the mathematical structure.
