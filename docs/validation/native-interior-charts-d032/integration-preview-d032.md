# Read-only integration check for the native interior-stratum lane

The requested integration is clean. The isolated Git merge of published d032
head `918bc39ef01b72315e72b6cdc28bf2a54acd83f4` with latest main
`f8779befa0c7cc301fd3b7066b2db58af613dbd9` produced tree
`97e7d4fea22f0297b382acab876f5763fec7c0f2` with no conflicts. Main was refreshed
through the GitHub connector before the check and again afterward; its head
remained unchanged. The merge base is
`b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd`.

The parent concurrently performed local merge
`a911d398cc288a101f3c994faf9d67cf36476d05`. Its exact two parents are the
commits above, and its tree is identical to the isolated preview. The check
therefore also confirms the actual local integration tree. Publication of
that merge is a separate parent-owned step; this review made no GitHub
mutation and claims no new compiler or proof acceptance.

## Proof-source preservation

The checked contribution contains eighteen implementation roots and
`AuditD032`. Recomputing their import closure from the exact published source
bytes gives 3,446 project modules. This is exactly the source set in the
immutable qualification snapshot with SHA256
`00a3c63cbf1214b18772705fd6f386a8df453e11f45b4079bd197436cfa5ae83`.

All 3,446 file SHA256s match that snapshot. For every one of those files, its
Git blob identity and file mode are identical in the d032 tree and the merged
tree. The source closure was recomputed from all nineteen manifest roots;
this comparison does not merely check a short list of edited owned files.
`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` also have identical
blobs in the merge base, d032 head, main head, and merged tree.

Main adds these three modules, all outside that proof closure:

- `JainFirst.Native.NativeDiscFacePreglueCutoffClass`
- `JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualMarkedDiscHalfTarget`
- `JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOldStripBackwardAmbientVariation`

Their merged blobs equal main exactly. There are no other incoming main
changes apart from `blueprint/coordination.md`.

## Coordination preservation

Git automatically merges the coordination file. The result is byte-for-byte
equal to the complete latest-main file with the exact existing d032 claim
paragraph inserted once after the unchanged heading. Main's updated physical
phase and equation continuity progress notes are both retained verbatim; all
other main coordination bytes are retained as well. The d032 claim is neither
rewritten nor duplicated. No manual conflict resolution is needed.

The merged coordination blob is
`479fa2b08c011ae162cd4649a3284af82c8895b2`; its file SHA256 is
`a12ddb125d6102a9e3524914730a1893668aed9625b8771043d4697acaa7f45a`.

## Scope and artifacts

The preview used a private Git object directory and index path. It did not
update the shared branch, shared index, or proof files. The report records the
parent's concurrent branch/index advance separately instead of mistaking it
for a preview mutation.

`integration-preview-d032.json` records the commits, tree and blob identities,
incoming paths, exact closure/configuration checks, coordination preservation,
and the observed actual merge. The concrete merged coordination file,
main-to-merged patch, recomputed source identity list, and reproducible
read-only checker are retained in the isolated integration-preview workspace.
This verifies source composition only. Fresh owned-root and exhaustive audit
results, original-contract review, and final evidence acceptance remain
separate gates.

## Remote publication confirmation

The parent published the integration as
[`fb547913eb7f8b75fc9e951e6452f61b3eb66e3f`](https://github.com/gexahedron/unit-vector-flows-lean/commit/fb547913eb7f8b75fc9e951e6452f61b3eb66e3f).
An independent GitHub connector readback confirms that commit is available.
Its Git object has the exact parents `918bc39ef01b72315e72b6cdc28bf2a54acd83f4`
and `f8779befa0c7cc301fd3b7066b2db58af613dbd9`, and tree
`97e7d4fea22f0297b382acab876f5763fec7c0f2`. Thus the published tree is identical
to both the isolated preview and the earlier local `a911d398` merge. The
commit identity differs because publication metadata differs; no source or
mathematical conclusion changes. All proof-closure and coordination
preservation results above therefore apply to the actual published merge.
