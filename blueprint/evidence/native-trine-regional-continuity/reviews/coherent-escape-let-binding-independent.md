# Independent review of the coherent-escape local instance declaration

Date: 6 December 2026. Reviewer: `frontier_review`, independently of the source author `trine_class_design`.

**PASS for the exact one-token source correction, pending strict compilation.** No source edit, compiler invocation, helper execution, publication, metadata change or artifact acceptance was performed in this review.

## Exact delta

The file is `JainFirst/Pairwise/NativeTrineCoherentEscape.lean`. Its immutable predecessor at proof `d010a74756087defeed24f3642741535cae8a0d6` has SHA256 `181b8787509de7abb4e762fb6c15576872b57d9a95c1c2cf447611c75735071e`. The corrected file has SHA256 `ebd0c3b8e877d4003f8a4348dee75e7ff9058912ac749eb4a4e41e0d36f77337`.

I independently compared every byte with that Git blob. The complete delta is `letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=` becoming `let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=` at line 59. The original right-hand side `finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket` is unchanged. Every public signature, all other proof bytes and every option are unchanged.

## Pinned linter and instance semantics

The project pins `leanprover/lean4:v4.36.0` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. I read `Mathlib/Tactic/Linter/HaveILetI.lean` from that exact Git object and verified that it equals the local source, SHA256 `151caff7222c1094995bdf387590b054553b20874238fe2336d9c26dd9eaf73c`.

That pinned source explicitly explains the relevant Lean 4 behavior: ordinary `have` and `let` register local instances themselves; the extra behavior of `haveI` and `letI` is value inlining. Its `runLetI` implementation checks whether the main target is a proposition and, when it is, emits the specific `linter.style.haveILetI` recommendation to use `let`, explaining proof irrelevance.

The current theorem's target is an existential proposition asserting a common neck and nonstationarity. The local value still supplies the exact same `Finite` instance for the complete original broken-configuration carrier. The concluding call to `(C.toRegionalFamily hrate).exists_nonstationaryNeck hδ` can use that local instance under the documented Lean 4 behavior. Replacing the binder changes no finiteness assumption and selects no new data. The distinction between an inlined proof value and a local proof binder cannot change this proposition's mathematical conclusion.

The original selected packet, carrier, datum, weight, rate, source gauges, corrections, recovered strips and uniform neck statement remain identical. The escape theorem and its supplied threshold/nonstationarity witnesses are untouched. No linter is disabled and no strict flag is weakened.

## Inventory and evidence boundary

A narrow scan of all seven owned roots finds no remaining `letI` or `haveI` occurrence. No source-level declaration is added or removed; the same seven targets, six implementation origins and 24 required public heads remain appropriate. The actual generated/private declaration inventory is still to be measured by the executed origin audit.

The author's separate delta record is `reviews/coherent-escape-let-binding-fix.md`, SHA256 `e1d91d69338d19bef35082438f40160819d525cd6bac5432502518f725a6c405`. This review is independent of that author record. The reported v5 linter failure remains a failed run, and the proposed progress cache does not constitute acceptance. A new immutable proof pin, fresh strict compilation of all seven owned roots, complete recursive receipt/source checks and independent final archive review are still required.
