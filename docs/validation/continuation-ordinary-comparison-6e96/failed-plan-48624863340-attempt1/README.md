# Ordinary comparison — original planner failure

This historical packet preserves the terminal failure of [run 48624863340](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48624863340) (attempt 1, job 149432717793). It is a documentation-only addition directly over proof commit `57b8b77c4ef45a41c9b9940d1ea61232f92e506a`.

The job passed steps 1–7 and failed at step 8, **Plan this contribution**, with the exact diagnostic `lean-ci: 'action'`. Steps 9–19 were skipped; the terminal artifacts API contains zero artifacts. No contribution build, scoped fresh replay, or audit executed, and no portable checkpoint was published.

The unchanged planner in `original-ci.py` requires the singular `action` string. The unchanged `original-manifest.json` has only the plural `actions` list. This packet diagnoses that metadata mismatch; it does not apply a repair. The manifest's names, roots and audits, the proof source, and every controller remain unchanged.

## Original records

- The three `*-api-terminal.json` files are exact decoded terminal API contents.
- `proof-commit-api.json` binds the original proof parent and tree.
- `original-manifest.json`, `original-workflow.yml`, and `original-ci.py` reuse their verified immutable Git blobs.
- `job-log/part-*.log` are consecutive literal pieces of the complete original decoded job log, split only at original LF boundaries. Their concatenation is 39332 bytes with SHA256 `70f097330f70651d3e1ae76c102f99ca1b956d3fbec4d2e6d6b7271e7f4a9d2a`.

## Derived transport and analysis

`job-log-manifest.json`, `planner-binding.json`, `PUBLICATION.json`, this README, and the helper are derived records, not new CI receipts. Run `python3 reconstruct-job-log.py` to verify the complete original without writing. Add `--output job-original.log` only to materialize the verified concatenation.

Build-infrastructure self-tests in the original job include temporary fixture archives. Those fixtures are not a contribution cache or acceptance record. This early failure provides no evidence for any mathematical theorem, and the continuation sliced-inverse action remains open.
