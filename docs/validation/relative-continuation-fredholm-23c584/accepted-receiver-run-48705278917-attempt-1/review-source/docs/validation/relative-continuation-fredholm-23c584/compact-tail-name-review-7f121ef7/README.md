# Compact coefficient-tail namespace repair

The exact source `7f121ef7ea962b0e8a63b0c498664529b13270fe`, sole child of `3407bd78eb57402ce7494bef59ce6c4c443e9353`, is **accepted at source-review level**. Actual compiler acceptance remains pending.

The commit changes one file and one identifier at the existing smooth-readout application. It replaces the unqualified helper by `JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_smoothReadout_eq_near_compact`. Reversing that single substitution restores every byte of the parent source. Both complete old/new contents were independently Git-blob and SHA256 verified; the new blob is `8df1458106dcdf73fa3ca20496997b25d550cb08`, SHA256 `d8a24dd6383b9ea06ca0af5930377bc9594051bfcc8f93c37af4e8efb4c35bfa`.

The helper is publicly declared in that exact namespace in `NativeSelectedContinuationFredholmFullChordJet.lean`, immutable parent blob `03f2150c37e287c34f036b5a8a6d0a39d6375104`. Its already imported theorem extends a smooth finite readout near a compact range while retaining its germ there. The generic `NativeSelectedContinuationFredholmCoefficientTail.lean`, blob `f3a5871e9ee24e891e97ee7049ed0e04f7ae96ed`, uses the same theorem with the same compact/open/subset/readout/smoothness argument order.

The already decoded b048 diagnostic packet reports the exact unknown identifier at line 168. Its accompanying rcases error is downstream of the unresolved term. This review read that bounded packet without claiming a complete-log replay or duplicating artifact transport.

No argument, public theorem statement, other proof term, import, option, budget, linter setting, rate, coefficient, background, weight or retained reference changes. No new declaration, hypothesis or witness is introduced. The existing CompactAudit already exhausts this actual module origin and recursively checks Std3; its scope and bytes remain unchanged.

The original nine-case construction and actual fixed-Hilbert-coordinate state-plus-neck derivative contract are unchanged. No test, Lean execution, workflow trigger or action-status change was performed by this review.
