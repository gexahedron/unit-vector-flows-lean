# Prepared bounded blueprint correction

This saved plan changes no actual blueprint file or proof status. It preserves
the original statement and assumptions and replaces only the overly broad
moving-label prerequisite by the accepted regularity prerequisite used by the
fixed-K proof. Apply only after actual Lean and independent artifact acceptance.

The reviewed candidate moves only the local-constancy node to
`(7570.00, -3862.07)` and reroutes only its five incident edge groups. It keeps
all other 790 node subtrees and 2,327 edge subtrees unchanged, with the same
viewport, panels and areas. Its 26.57 pt and 34.41 pt gaps avoid neighboring
node boxes. Three preserved arrows pass behind the opaque ellipse, equal to
the count at its original location; no unrelated arrow is changed or hidden.
All five new paths avoid other nodes with 2 pt padding and run downward.

`report.json` and `exact-changes.json` record the exact preservation, geometric,
DAG and unchanged-renderer checks. Root separately inspected the rendered local
candidate. `candidate.patch` is a review snapshot against the recorded source,
not an instruction to overwrite a newer blueprint. The complete source-audit
and actual `index.html` rebuild remain integration steps after proof acceptance.

Before integration, update the isolated checkout with current main and run:

```bash
python3 blueprint/evidence/continuation-class-constancy-577a/layout/prepare_candidate.py \
  --repo /path/to/reviewed-checkout --out /path/to/task-owned/fresh-candidate
python3 blueprint/evidence/continuation-class-constancy-577a/layout/apply_candidate.py \
  --repo /path/to/reviewed-checkout --prepared /path/to/task-owned/fresh-candidate \
  --expect-head FULL_REVIEWED_HEAD
```

The second command is read-only unless explicitly given `--apply`. Both scripts
check exact source/candidate hashes; neither supplies proof acceptance, changes
the source-audit receipt, runs Git, or publishes. After applying an accepted
change, update only this action's evidence/status/source-audit record and run
ordinary `python3 blueprint/build.py` with every existing guard intact.
