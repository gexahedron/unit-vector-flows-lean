# Frozen proof blueprint

[Open the interactive diagram](index.html) or [the generated SVG](dependency_graph.svg):
**289 milestones and 562 arrows** for the
[remaining formalization plan](../leftover_plan.md). Every node is shown.
Drag to pan, scroll or use +/− to zoom, and use Fit to see the whole graph.
Click a node for its statement, status, prerequisites, mathematical references
and included Lean sources. Historical bookmarks for combined nodes resolve to
their individual replacements.

Each popup gives the source title/edition, section or theorem, page and a phrase
to find in the text. Literature links use public publisher pages or matching
versioned PDFs; the manuscript is an unlinked citation. The local-PDF collection
and historical reports are not part of this publication. Project-specific
constructions are identified explicitly; a background citation does not claim
that the source proves the exact implementation statement.

Green means formalized in the stated scope, blue partial, white open, and purple
a conditional implication. These are recorded scopes, not a fresh whole-project
verification. The unconditional target remains open. No numerical
proof-completion percentage is implied.

## What is frozen

`frozen.json` fixes node IDs, titles, groups and prerequisites.
`frozen_layout.json` stores the fixed positions, labels, arrows and vector shapes.
`frozen.lock.json` records the hashes and the explicit request authorizing the freeze.
Every build verifies the lock and recreates `dependency_graph.svg` with current
status colours. That same SVG is embedded in `index.html`. It is the only standalone
SVG; the frozen layout is internal JSON data. Ordinary builds preserve the layout
and do not run Graphviz. Status, explanations and evidence may change; helper
lemmas belong in milestone details. A structural revision requires an explicit
request and a separate refreeze.

## Rebuild and preview

From the repository root, with Python 3.9 or newer:

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

The server listens on `127.0.0.1:8765`. The generated HTML is self-contained;
linked Lean files are served from the repository. A normal build needs neither
Pandoc nor Graphviz and does not generate separate plan HTML files. The single
plan is [leftover_plan.md](../leftover_plan.md).

The builder checks the published source paths, dependency acyclicity, complete
reference coverage, public HTTPS source URLs, recorded page ranges, manuscript
labels/fingerprints and the frozen structure/layout. It does not run Lean.
Some verification milestones have no implementation file yet; their reading
references and stated obligations remain visible.

## Reference catalogue

`math-references.json` maps every node to checked reading locations. Its page
numbers and SHA-256 fingerprints identify the editions checked when the catalogue
was prepared. External PDFs are not bundled or needed for a normal build.
`referenceFile` gives their relative filename in a separately supplied local
collection. To recheck those PDF fingerprints as well:

```sh
python3 blueprint/build.py --reference-dir /path/to/reference-pdfs
```

The included manuscript is always checked. When it or an external edition
changes, recheck reading locations before updating its recorded fingerprints.
Local filenames/fingerprints are omitted from the popup citation payload.

Only after explicit authorization to revise the structure, use
`python3 blueprint/build.py --freeze 'the authorizing request'`. This replaces
the lock and layout and requires Graphviz; it is not part of ordinary updates.
