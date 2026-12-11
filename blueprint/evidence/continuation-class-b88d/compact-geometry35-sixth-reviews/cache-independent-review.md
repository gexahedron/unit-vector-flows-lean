# Independent review — sixth compact geometry progress launcher

**PASS for the isolated eight-pin update. This review authorizes neither a launch nor proof acceptance.**

Reviewed old launcher `afcd2090030b59460096cf1ce66bdab4d9fdb4e8` and candidate `2c299f78885d698be7e955a948022c3fa65b662e`, proposal `f6327f0a3a0546c43a209735b415a6c0efaba4d7`, complete producer receipt `52b41af7ad063b9c6f730a6fb2c8c3c7477273d7`, and raw manifest `46294a49fc2a933da98f4fea5f5c9d1109462fa6`.

Independent machine comparison: `a921254e0350b3b17ebafb24cbac4164c1ae6182`.

## Exact edit

The candidate contains exactly eight reversible literal changes: the native restore key and seven failed-producer/archive pins. Each old/new pin occurs exactly once. Applying the eight substitutions reproduces the complete candidate; their inverse reproduces the original. Every other launcher byte is identical.

The old source was fetched directly at producer commit `58d9dd9983e7d26b893c20f12d30f7d631b7780e` and matches its expected Git blob. The candidate SHA256 is `538ecb13dfaeea07f38e12a6deab13631801222a733ba9a37218e5ba131713f5`.

## Actual producer and artifact binding

Fresh API reads confirm run **48792396839**, attempt **1**, job **150008623248**, exact source `58d9dd9983e7d26b893c20f12d30f7d631b7780e`, owned geometry branch/workflow and push event. The run completed with failure; its save, pack and upload steps succeeded.

Artifact **16525769302** is the unexpired `lean-checkpoint-1` from that exact run, source and repository identity. Its API metadata reports **3,352,564,906 bytes**, outer SHA256 `7cab791ec7735309e51cb6f5ba297991f84223f14c028c7a956d2ee03ea03d3c`.

I fetched the canonical job log directly and independently verified its SHA256 `9e5efe69e6fffe32741f2e99c0153fcbfbccb282e8bcfdc9c41a7ed828efd394`, 379,840 UTF-8 bytes, 379,750 UTF-16 code units, 2,817 split lines and initial BOM against the manifest. Actual line 2348 records the new exact native key ending in `58d9dd9983e7d26b893c20f12d30f7d631b7780e-1`. Actual line 2365 records the inner checkpoint: **3,352,564,548 bytes**, **94,708 files**, SHA256 `8ce7c82c7306505e98781f9e0eee324ebddc8047041857d8fa502668753d1f35`.

These authenticate the proposed pins through actual API and production-log records. I did not download or independently rehash archive bytes.

## Preserved safeguards and execution obligations

The native restore key remains exact, with no generic restore prefix. The fallback remains guarded by native-cache absence and the exact owned branch, event, contribution and nonempty plan. Producer identity, artifact origin/expiry/size/digest, authenticated ZIP inventory and member restrictions, inner checksum and size checks all remain byte-identical.

The actual common restorer remains `tools/lean/ci.py` blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`. I read its unchanged restore implementation: it authenticates the archive and complete safe inventory, enforces toolchain/platform/configuration identity, verifies member hashes, rejects symlinks and conflicting existing files, and installs only authenticated missing destinations. No overlay-on-prefix strategy is introduced.

All permissions, planner/source-stability checks, normal and scoped fresh compiler/audit gates, and execution budgets remain unchanged. The complete save/pack/upload tail is identical and still uses the current commit and run attempt for saving progress.

No optional fixtures, archive downloads, workflow/ref edits or launch actions were performed. This is failed-build progress reuse; the next actual source set, audit and strict fresh phase must still pass. The current normal-build audit parsing failure is not accepted proof.
