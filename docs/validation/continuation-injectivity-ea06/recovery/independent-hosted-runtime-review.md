# Independent hosted runtime and evidence-boundary source review

**Disposition:** source clearance for the exact hosted helper and workflow below. Actual hosted execution, final artifact reconciliation, exhaustive Audit output, and mathematical acceptance remain pending.

## Exact reviewed files

- Proof commit: `464dd537240853d278e3bb76c383ebbff0ecc14e`.
- `tools/lean/continuation_injectivity_ea06_hosted.py`: SHA256 `61281c98fe162e45b83f6851d911f28994a76acff3501f7bc2af39c66a427810`.
- `.github/workflows/continuation-injectivity-ea06.yml`: SHA256 `1239ecdfadbe6a74aceb1c271eea007901e370b5850189ee95bf1ad9b9405392`.

The reviewer read the complete relevant helper and workflow source and independently retrieved the pinned common `ci.py` from GitHub. Its SHA256 is `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`. The copied environment block matches exactly: 1,454 bytes, SHA256 `3b98891100952ae397665c7b33f4d2bdb017d40868a99c998454a17f7d937c20`. The helper repeats this equality check at execution. The final alternative-`lakefile.lean` rejection was separately inspected, including dangling links. Function hashes are recorded in the companion JSON.

## Runtime authentication

The reviewer independently retrieved the [official Lean 4.36.0 release metadata](https://api.github.com/repos/leanprover/lean4/releases/tags/v4.36.0). Asset `755416458`, `lean-4.36.0-linux.tar.zst`, has exactly 607,649,028 bytes and SHA256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. The compact API observation is saved in `official-runtime-availability.json`; this observation did not download the archive.

The workflow verifies that pinned archive before extraction. The helper independently checks size and digest, compares every installed regular file with its authenticated archive member, checks its mode, verifies symbolic-link targets and authenticated hardlinks, and rejects an unexpected installed file or link inventory. The compiler binary has its own pinned SHA256.

The runtime qualification snapshot is checksum-bound across workflow stages. Later checks reject changed inventory, file bytes, modes, or links. Both the pre-check controls and post-strict controls verify the runtime. The executed Lean and Lake paths must resolve to this authenticated installation. Before and after strict checking, the private common sysroot overlay must have exactly the official runtime's inventories and link destinations, with the sole Lean executable substitution bound to the unchanged common gate.

## Related evidence boundaries

Live donor run and artifact metadata were independently verified in `donor-availability.json`. The helper pins the exact successful run, attempt, source, artifact identity, ZIP size/digest, inner archive size/digest, and checkpoint producer. It restores through unchanged common code. Native hydration uses `--no-build --rehash`, and only the seven named missing prerequisites may compile before the thirteen owned implementation/audit roots enter unchanged common strict checking.

The closed project source graph and exact counts limit scope. Post-strict checks revalidate source and common-control pins, complete external package library inventory, locked package revisions and cleanliness, inherited project artifacts, helper/workflow bytes, the official runtime, and its private overlay. The raw packer preserves failures, excludes borrowed baseline bodies, inventories selected source/control/output files, and checks their bytes during serialization. Its output label does not itself grant acceptance.

## Remaining obligation

No runtime archive was downloaded by this reviewer, and no local Lean worker or cold rebuild was launched on the replacement host. The forthcoming run must still supply actual runtime qualification, authenticated donor restoration, complete native hydration, seven prerequisite receipts, all thirteen fresh root receipts, exhaustive Audit output, and a reconciled raw packet. An independent consumer must check exact source/recipe/log/output bindings and the original mathematical contract before accepting the action.
