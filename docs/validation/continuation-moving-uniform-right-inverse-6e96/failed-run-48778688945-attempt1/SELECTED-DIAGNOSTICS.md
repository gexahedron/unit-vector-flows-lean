# Uniform inverse repair3 — selected original compiler diagnostics

Producer run 48778688945, attempt 1, job 149961112141. Proof source `45d4b139efee7ea073596c27a1597043762893b4`; controller `c365470c5edd2d4291b0de31c5a435307756f2a1`.

The actual failed step is **14 — Incremental build and scoped fresh checks**. Readable collection and upload succeeded separately. This is a failed compiler run, with 1 source errors and 0 source warnings; no receipt verifier was invoked and no proof acceptance is claimed.

The single exact source diagnostic, including the expected/actual functions and non-exposed-definition note, is selected. The original build command and whole incremental/job/index remain internal.

## Selected context 1

Original decoded-job lines 978–987; incremental lines 4–13. Only the original timestamp prefix was removed.

```text
error: JainFirst/Native/StripAnalysis/StripDirectionalUniformRightInverse.lean:55:4: Type mismatch: After simplification, term
  Continuous.comp₂ hAdd hBase (Continuous.comp hNeg hSlope)
 has type
  Continuous fun w => stripJetOperator 0 P p A + ((fun Q => -Q) ∘ fun α => α • stripGrowingValueL 0 P p) w
but is expected to have type
  Continuous fun α => stripJetOperator 0 P p A - α • stripGrowingValueL 0 P p

Note: The following definitions were not unfolded because their definition is not exposed:
  Lp.operatorMultiplication ↦ 38
  stripGrowingValueL ↦ 59
```

The complete original job, incremental, index, archives and all unselected records remain internal. The accompanying binding records their exact size and hash, the original terminal identities and immutable source pins. Action #213 remains Open.
