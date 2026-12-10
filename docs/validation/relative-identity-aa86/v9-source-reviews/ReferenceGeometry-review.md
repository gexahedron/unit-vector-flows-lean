# ReferenceGeometry: authenticated V9 unused-instance repair

This separate candidate is based on published cbc481b33a981efcb8211eae61c99ce6c23ccf57. ReferenceGeometry is byte-identical to diagnostic source 9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b.

The authenticated V9 log reports exactly two unusedSectionVars warnings: certifiedReference_ends at 150:0 and certifiedReference_sides at 163:0. Each names precisely FiniteDimensional R B0/B1, I0/I1.Boundaryless and IsManifold I0/I1 on N0/N1. The module elaboration reaches these warnings, but the required --wfail gate rejects the build. This is not an accepted strict result.

The candidate adds that exact six-instance scoped omission immediately before each theorem's existing documentation comment. Both theorem statements, bodies, comments, all eleven escaped named labels, imports and resource limits remain unchanged. Deleting only the two newly inserted blocks recovers every original byte. No active proof, helper, inventory or status file is modified. This candidate has not been compiled.

Original SHA256: ae579c53b9f105892c4b111d7541924e5e0f6869729c17714626046191c04818
Candidate SHA256: df070144f25e00c76fe44654888dc9d6936df6b9b4d71dc8c1200cde6a24c52c
Candidate Git blob: 31bc3a74d94db072ec162867db757e19ebec7859
Patch SHA256: b0356788210351994411b3e764d7cae2f7daadfe9e099ed386a89cd6451d2442
Authenticated compiler log SHA256: 120e4ec1b2fee091577a0d4d020ff4c8fbc384680c60256ee3337c19614b5ba1

The exact instance names and all source/log bindings are in manifest.json. The omit-before-comment order follows the pinned Lean compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 Command.lean grammar already independently reviewed.
