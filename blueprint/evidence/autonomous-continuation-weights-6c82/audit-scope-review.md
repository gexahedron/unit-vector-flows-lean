# Independent audit-scope review

Reviewed by the `gap_scout` subagent of session `6c82d078fe7b`, 9 December
2026, against the source checkpoint
`3f924377866a9811ab9d4de8891e681ade14f1e9` (PR #127).

This document reviews the audit and contribution manifest as source. It
does not assert that compilation, runtime axiom enumeration, artifact
verification, or mathematical acceptance has completed. Those checks must
be reported from the actual fresh build evidence.

## Inventory and scope

The manifest `ci/lean/contributions/autonomous-continuation-weights-6c82.json`
names exactly the seven implementation origins audited by
`JainFirst.Unconditional.AutonomousContinuationWeights.Audit`. The five
preexisting mathematical modules remain in scope; auditing only the two
new consumer modules would have been insufficient.

| Actual implementation origin | Required public heads |
| --- | ---: |
| `CylindricalAutonomousContinuationWeights.UpperTransport` | 4 |
| `CylindricalAutonomousContinuationWeights.View` | 3 |
| `CylindricalAutonomousContinuationWeights.Class` | 1 |
| `CylindricalAutonomousContinuationWeights.Evaluation` | 3 |
| `CylindricalAutonomousContinuationWeights.Retained` | 2 |
| `AutonomousContinuationWeights.Matrix` | 6 |
| `AutonomousContinuationWeights.Consumer` | 2 |
| **Total** | **21** |

All origin names have prefix `JainFirst.Unconditional.`. The 21 names
comprise six definitions and fifteen theorems. They match the source heads,
including the representative readback theorem in `Matrix.lean`. The audit
requires each origin as both a direct public import and a direct
`import all`, rejects repeated origins or required heads, verifies each
required head's actual module ownership and declaration kind, and checks
public visibility. The manifest also designates the audit module itself as
the sole audit root.

The exhaustive declaration loop is separate from the 21-head acceptance
list. It scans the full environment's constants by their actual originating
module index. It does not filter out private names, local-instance
declarations, generated helpers, or declarations unused by the designated
heads. In particular, the private signed-square transport helper in
`Class.lean` remains within the audited inventory. Runtime output must
supply the total and private declaration counts; this source review does
not invent those counts.

## Recursive axiom and type recording

For every originating declaration, the audit invokes Lean's
`collectAxioms`, rejects every result outside `propext`,
`Classical.choice`, and `Quot.sound`, and emits the individual declaration
row plus the origin and overall summaries. A declaration may use a subset
of those axioms. The check applies to all originating declarations, not
only to the exported theorem statements.

Lean 4.36's implementation in `Lean/Util/CollectAxioms.lean` was inspected.
`collectAxioms` itself switches to the private environment. It uses saved
recursive axiom entries for imported declarations where available and
otherwise follows declaration types and bodies in the checked kernel
environment. Thus invoking it from this audit's command environment does
not omit imported private helper dependencies. The source enumeration also
requires declaration information to exist before requesting its axioms.

For each required public head, `required_type` records
`reprStr info.type`: the elaborated `Expr` constructor representation,
including the binders and their types. Lean's `Expr` derives `Repr`, and
`reprStr` renders that representation at a fixed display width; it does not
apply pretty-printer implicit-argument suppression or an ellipsis limit.
Every required head receives this field. Non-required helper rows receive
`null` deliberately while still undergoing the recursive axiom check.

## Original-contract edge cases

The new named weight attachment retains the existing selected member
`retainedData hQ W p s b`, its original height seed and time-one homotopy,
the common lower-label inclusion, the exact upper-support transport, and
the same edge units. The incoming and outgoing statements use the literal
profiles of `NativeCylindricalAdmissible.bufferedWindow W`.

The strip-level statements allow every native strip and every complete
ordered chord pair; they do not require nonstationarity, isolation,
index one, finite counts, or an assumed class/weight equality. They cover
all stages and hence every proper stage in the original action. The
independent consumers explicitly retain `u.toContinuation.map` and the
complete endpoint paths, with output at `chordStart` and input at
`chordFinish`.

The quotient construction uses the original `stripTranslation` relation
and proves descent from actual representative weights using the existing
polygon-class invariance theorem. Its nonstationary carrier is exactly the
preexisting native `StripModuli` carrier, not an extra restriction on the
strip-level result. Equality at every native quotient supplies the named
coefficient on every isolated or index-one subcarrier used by the original
matrix. No finite-sum or new count theorem is asserted by this action.

## Conclusion

The source audit inventory and manifest are complete for the seven owned
implementation roots and the 21 designated public heads. No audit-source
correction or original-contract narrowing was found. This review does not
authorize blueprint promotion without successful fresh strict compilation,
the actual exhaustive audit output, and independent final evidence review.
