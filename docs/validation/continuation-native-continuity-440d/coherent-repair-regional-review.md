# RegionalContinuity joint-composition repair

Status: source-level mathematical/API review PASS; fresh Lean validation pending.

## Exact source

Original path:
`JainFirst/Unconditional/ContinuationCoherentCorrections/RegionalContinuity.lean`.

Original Git blob:
`a455a9cd67d422776e7fdf132c936819572a075b`,
from peer #193 source `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.

Proposed replacement Git blob:
`a6855d7dec344de4173ef8fcc90b229ccf9d398d`.
Bytes: 8157.
SHA-256: `b1d75960ba2cccd9626d075ce17859212b645c684cd9401bb787ecdf9edcb2f3`.

Only the proof-local composition invocation changes:

```diff
-  have hComposite := hModel.comp hParam.continuousAt
+  have hComposite := ContinuousAt.comp
+    (f := fun q : Q × B ↦ (p q.1, q.2)) (x := (q₀, x₀))
+    hModel hParam.continuousAt
```

No declaration statement, hypothesis, import, model, state, region,
parameter family, threshold, gauge, proof option or resource limit changes.

## Actual diagnostic and cause

The completed producer48466934332 log, immutable blob
`9b1999d0fe9471eb24309ee24c55f0a6fc572c95`, reports at line88 that
hParam.continuousAt has continuity of the joint map
q |-> (p q.1, q.2), but the application of ContinuousAt.comp expected
continuity of Prod.mk (p q₀) at x₀.

The original joint theorem is already correct. The actual
`JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.contDiffOn_restoredBanachEquation`
declaration in NativeOrdinaryTwistedEquationBanach.lean, blob
`0232d11db4719e260b7d984afabac43ab453ae19`, states smoothness on the full
RestoredBanachParameter B Jet E x B domain. The accepted #134
EquationContinuity proof uses that same joint theorem and only later
composes with a constant-parameter map when it intentionally derives a
state-fibre conclusion.

In the failed untyped composition, the elaborator can infer the inner
function from hModel's known pair base point before checking hParam,
choosing the partial constructor Prod.mk (p q₀). The line101 eventual-equality
mismatch then follows from that erroneously inferred fibre composition.

The repair pins the intended inner function and its base point explicitly.
The actual locked mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Mathlib/Topology/Continuous.lean, declares:

```lean
nonrec theorem ContinuousAt.comp {g : Y → Z} (hg : ContinuousAt g (f x))
    (hf : ContinuousAt f x) : ContinuousAt (g ∘ f) x
```

The named implicit arguments f and x are therefore the exact ones needed.
There is no replacement by separate continuity or a fixed-parameter theorem.

## Preserved mathematical argument

The original hModel gives joint continuity at (p q₀, x₀) because this point
belongs to the open restored parameter domain. The original hParam is the
continuous map from Q x B to the complete model-parameter/state product.
Its value at (q₀, x₀) is definitionally (p q₀, x₀).

The repaired composition thus has continuity of the full varying-parameter,
varying-state Banach equation at (q₀, x₀). The original regional-membership
neighbourhood and the original same-section identity then apply at exactly
that product point. The final eventual-equality congruence retains the
original full joint conclusion and original tube region.

This is an elaboration repair of the existing joint argument. It adds no
analytic premise and indicates no manuscript mismatch.

## Publication and validation boundary

This review creates immutable candidate/review blobs only. It does not
modify peer #193, main, any workflow or any branch ref. Root coordinates
the three observed prerequisite repairs on its isolated validation branch.
The peer source pin and exact override must remain explicit in the next
validation inputs; the unmodified fad1 source must not be credited with
compiling the repaired bytes.

No Lean invocation was executed for this candidate. The next unchanged
fresh gate and complete dependent audit must establish actual acceptance.
