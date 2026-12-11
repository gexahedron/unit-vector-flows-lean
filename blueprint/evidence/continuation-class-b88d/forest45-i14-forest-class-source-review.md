# I13 actual forest-class consumer: bounded owner repair

Status: source candidate only. The actual I13 run failed in the normal compiler phase; it reached no strict driver or exhaustive audit. The replacement has not yet been compiled. No branch, workflow, proof-control option, or action status is changed by this receipt.

## Exact source and execution

- Module: JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalForestClassConservation
- Executed source: 51c241eb79cf3938e570eb190689355200d625f1; SHA256 643f462c938b05d7d7c39a7bbe3059c79ba846608a2e13415c7cdf3ece6c8773; 9222 UTF-8 bytes.
- Candidate: 8001d375786703fac5669136c99ba84dc9aa134a; SHA256 cc0834866a07dd1edc592660aa5fb90f505411947464b12e9baeca2d5355ff6c; 9803 UTF-8 bytes. The candidate was fetched back and compared exactly.
- Actual source commit 433ed432389a3c7903c5d7037dca007e15ad916e, tree c0bde324b8b28753b964c3b78ba09d0a903a8f86; run 48848373688, job 150206849120, attempt 1.
- Complete primary packet e7b0fbbe5e4c3d6ae0b6182ab54dbd48b2fa29f9, raw SHA256 c0b25391a4f710eccf48ca667fb8bc515f0682ca72ae41e6caa59ce0befa51c5. The full owner block 2392–2423 was read, including both primary errors and the unchanged guard cascade.
- Exact machine report: 8677f09086e605865372a4974586e46bbd2c70f1.

The log reports a failed typeclass synthesis at source109:12 but does not print its expression. This receipt does not identify a particular failed instance. The second primary error at153:4 prints the original translated physical map as a ContinuousMap application at z+(t,0), while the requested sewing input is stripMap at (z.1+t,z.2). The old simplification leaves those presentations apart and mentions the unexposed Real.instAdd definition. All remaining reported errors are the axiom-guard cascade.

## Two exact changes

1. The first existing finite sum receives the explicit result type `PolygonClass (TopCat.of Target) (stripLabels Low Uret)`. SignedSquareClassCore 43292e6ac7e14d8fe3b0ed7792334f6ad85f42df, lines55–57, states exactly this return type. RelativeEvaluationCore bd0bb2257d6534ed9ae069edb0be5d0c8f4d26ef, lines48–50, defines that same integral ModuleCat object. The pinned ModuleCat primary bda6e4028c193c5394d80d1181a65f6fe1c251de, lines59–75, supplies its existing additive group and carrier coercion. This is an explicit original-codomain annotation to constrain elaboration, not a new instance assumption or a replacement class. Claims independently read those same primaries and agreed with this bounded inference repair. The actual compiler remains the acceptance test.

2. The failed broad TLU simplification is replaced by a whole-function equality hRead. After funext n z, the proof exposes only the underlying stripMap application, applies congrArg for that same map, and proves the coordinate equality with the pinned Prod.fst_add and Prod.snd_add equations and add_zero. It then rewrites h using hRead and returns h. This retains the same completed square S.square n and the identical ordered centre A.ordered.centre j (X.chosen.τ (X.chosen.retains.select (σ n))). SignedStripPhysicalMiddle a81887e6499b7b37b9b1e0f01a3eefe34daa5795, lines38–40, gives the literal stripMap underlying the physical ContinuousMap; pinned product source 1aec94e029d2b38acc80d0938b320254627355f1, lines68–75, supplies the two additive projection equations. There is no new convergence, endpoint, neck, or image hypothesis.

## Complete contract and source preservation

There is one public theorem. Its raw complete header changes only by the explicit annotation described above: old header SHA256 eaf03c4db909f12a13bef34b3523587f8a68aa9d40d97b818181609f528d1dea, new 9c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d. The machine report contains both full headers, excluding the trailing ` := by`, and verifies that removing exactly that annotation restores the entire old header. All parameters, hypotheses, existential witnesses, full payload HEq, strict original/composed clocks, original sequence, matched level maps, full labels, same frozen node classes and eventual integral equality remain the same.

Both existing local material instance declarations are byte-identical: ChartedSpace at73 (23eaee479d422c4d83007a4a2f4630255bc8486cc3a70bac34f220f985bc53ec) and IsManifold at76 (be55b2ed65efbdf426ff180f99d114a9f44c95fa9875a397cce229d95c20141d). There are no private declarations or new public/material declarations. Imports, options, enclosing variables/notations, and the standard axiom guard/print are exact. Heartbeats are unchanged.

The complete source is reconstructed by exactly the two unique replacements recorded in the machine report; reversing them restores the full executed source byte-for-byte. The source grows by581 UTF-8 bytes and14 physical lines (167→181; split-LF168→182). The public theorem remains at87 and the two material declarations remain at73/76. This is an honest header-annotation binding, not a claim that all raw public-header bytes were unchanged.

The already observed normal Built results for FilledLevel5a0 and NearestExtraction do not constitute fresh acceptance. This candidate must still pass the unchanged normal/fresh compiler and complete original-contract audit before the forest stage can be accepted.
