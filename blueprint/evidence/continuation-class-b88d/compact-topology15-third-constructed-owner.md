# Compact constructed conservation: explicit root-certificate owner

Status: bounded source-derived readiness candidate. This is not an emitted compact2 error and does not claim compilation acceptance.

Path: JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalConstructedForestConservation.lean.
Before:75e3024ca1d9654f0cc7f36a2218fbf3c34e938d.
After:8a2ed3b331152e34b629151d57af33d3ef351e62.
Machine record:d3fbd45b33b705fbad1c6d2ed0b9ffbbff85f18e.

I read the complete source and the literal direct callee in CompactOriginalCompleteFilledLevels6a5c6bb0d908676063aec93271aad76e048e3dae. Its section explicitly declares X at55 and then RootExteriorJunctions.refine at93; the resulting application takes X before the certificate proof h and the two selector arguments. The current caller at66 uses proof-field notation hRoot.refine final hFinal, omitting the explicit extraction owner.

The candidate replaces only that returned tuple line with the same tuple, applying RootExteriorJunctions.refine X hRoot final hFinal explicitly. The original X, certificate hRoot, final selector, strictness proof and completed state hState are retained. The certificate's clock is (commonClock∘extra)∘final, definitionally equal to the returned commonClock∘(extra∘final).

The concrete precedent is the actual compact1 ParentExteriorJunctions.refine error at FiniteForest131 in complete packet3489d825a722ccf6a7fe3af0ea428104834ef70d: the selector was supplied where the explicit original packing was expected. I independently read that full block and both defining certificate declarations. The repaired finite consumerda2983ff780ec965e86942fcdf33f4bce7410b87 names the packing explicitly and was normally Built in compact2 at raw2549. The root-certificate change follows that same explicit-owner interface, with the full direct-callee declaration preserved in the machine record.

Whole-file forward reconstruction and inverse restoration are exact. Both complete public headers are unchanged, with SHA256e10d12f40c2b5166de971e73bb6bb79b2500ec81c0a0af7f631d04c22d5c20e0 and4798c66efcc4e03592f2203d5cf1d91c96147f74de1d1f0bc044b41a3d530aef. The first stays at48; the second moves77→78. There are no private or material declarations here. All imports/options/heartbeats, all other proof bytes, full class conclusions, same original forest/levels and guard/print text are unchanged.

The source changes6,516→6,545 UTF-8 bytes,121→122 physical lines; new SHA25612d0011dfb61296c69774b6be0b9571cd010159b9fbcb17539704d1b089ad410. Candidate and machine were saved/read back exactly. No ref, live inventory, workflow, activation or action status was changed.
