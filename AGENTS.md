## Google Drive

- Always access Google Drive through the browser, including Docs, Sheets and Slides.
- Never use Google Drive skills or connector tools.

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
- Use `blueprint/build.py --relayout` for an explicitly requested visual reorganization; it must reject changes to the mathematical structure.
