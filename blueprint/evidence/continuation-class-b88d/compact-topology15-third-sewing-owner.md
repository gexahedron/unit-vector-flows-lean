# Compact sewing: bounded source-derived readiness correction

Status: source-derived candidate grounded in actual earlier diagnostics. Neither this module nor these regions are reported as failed owners of compact2. Compiler acceptance is pending.

Path: JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalForestClassSewing.lean.
Before: abef30596e5cd58c7b019beb3146935ca83a7f7f.
After: 248bc77f937d744159d778626a7bbeb421242048.
Machine record: 205898ce0c8707f01e663722cbc7a3db0d573981.
Source baseline: cdd2c1a5e4fac25cbba7b12740566a7185c1bacd, effective topology9c61e77648a075a35b3c55ac36175e060244c426ac173558d0167b040d50331e.

The parent's bounded downstream review authorized three exact proof replacements in this source. All three full-source forward/inverse replacements were checked; every byte outside them is unchanged.

## Physical-coordinate whole-function readback

The old line159 is literally the restricted simp expression that failed in moving OriginalCylindricalForestClassConservation at I13 line153. I read the complete actual e7b0fbbe5e4c3d6ae0b6182ab54dbd48b2fa29f9 owner block2392–2423: the residual expression is the continuous physical map evaluated at x+(centre,0), while the required expression is stripMap at (x.1+centre,x.2). The printer also reports that Real.instAdd was not exposed.

Here the supplied complete-state theorem6a5c6bb0d908676063aec93271aad76e048e3dae returns exactly the same physical map at that translated coordinate. The direct generic sewing interface358a4062e5cb094cced2d3a3e81cfec58e29587d requires the explicit two-coordinate map. The candidate replaces that one simp line by the same hRead function equality used in moving8001, with W in place of the moving level packet. After funext, it changes only the underlying continuous-map coercion, applies congrArg to stripMap, and proves the coordinate equality by Prod.ext, Prod.fst_add, Prod.snd_add and add_zero. It then rewrites h by this equality.

Pinned SignedStripPhysicalMiddle blob a81887e6499b7b37b9b1e0f01a3eefe34daa5795 lines38–40 has literal underlying function stripMap. Pinned Mathlib/Algebra/Notation/Prod.lean at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, computed blob1aec94e029d2b38acc80d0938b320254627355f1, supplies the exact additive projection equalities. Both sources were read. The same hRead error was absent from the later complete moving I14 packet8c3ccb2d9e5e2eb22dc625b2f44c9a009cd19097; its separate unidentified type-class error remains pending.

This changes no shifted sequence, level map, clock, limit or analytic premise.

## Two original brane range readbacks

The private helper's two former proofs used change to identify range of the bundled SmoothEmbedding with the corresponding BraneData.support. Those are exact copies of the actual compact1 FiniteForest failures88/91, recorded in full packet3489d825a722ccf6a7fe3af0ea428104834ef70d at raw2563–2592.

For j₀ and j₁ respectively, the candidate now uses simpa only with the local embedding definition, SmoothEmbedding.coe_ofIsSmoothEmbedding and BraneData.support, applied to the existing hrL/hrU. This is the same repair in da2983ff780ec965e86942fcdf33f4bce7410b87, which was normally Built in compact2 at raw2549. It retains the identical original embeddings and range equalities.

I read BraneData.support in892debbd5d2d239c59f8b0adb28b7dbc04dc31dc, CompactRemovalBraneAt in9a0a9c5968ac70e50780f1cefd688540162fffd2, and the pinned TauCeti SmoothEmbedding construction/coercion theorem at aa3cfad1274c06cff25f2b58848498b3c3f68d0f (computed blob04571d35cba8bc9f993177653ebe555aba0345e6). The two local j₀/j₁ definitions have the same construction as the normally built FiniteForest counterpart.

## Exact contract preservation and honest private-body rebind

The sole complete public header is unchanged at110, SHA2561d29a07ba921edd75bc9edb96a74b12d7c8c1cc37a6c659be90033f668bd15db. The private helper's complete header and position55 are unchanged, but its proof body changes in the two brane-range regions. Its full-declaration SHA256 changes from ad9a0b39d03c0266c7f35a2f29a3f0f07ce51bae917abffa586ac9b9704c6621 to e70c8255ba7c8745d5bb04c3d3e3973d85219a0df3f0a097654f8085e06a4f81. Both full private declarations are retained in the machine record. This owner has no material definition bodies.

The source changes8,920→9,538 UTF-8 bytes and181→194 physical lines; new SHA2567ffdf08cc14364f331ddff7835f9c73eab336d2c3dcd6b0c08f57fa54f620fcf. Imports, options, heartbeats, all variables, public quantifiers/conclusion, original full chords, literal forest class and axiom-print text remain unchanged. No ref, inventory, workflow, activation or action status was changed. Source and machine blobs were fetched back exactly.
