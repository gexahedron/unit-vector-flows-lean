# Independent source-trial review: canonical consumer instances at 0ef1a49f

**Verdict: no concrete source-level blocker; the exact candidate is suitable for the next fresh compilation trial. This is not seven-origin proof acceptance.**

## Exact source delta

I independently fetched commit `0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b`, tree `c2c3dc0e8c9d8262238ee057734985556ccba90e`, and its complete comparison with sole parent `457d5cad07b9cf75bdcd61bd582238320556c81a`. Exactly one file changes: `JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean`, to Git blob `560f94aff1934b7a15a787fbcb0a27992783fcfa`.

The actual candidate is 14,774 UTF-8 bytes, SHA-256 `d09be32edf3fd382e61c58fbd6b7b0e7a02b2dad415037602320e1ff30838705`. I independently hashed the file and its Git blob representation. An exact inverse recovers the entire previous 14,397-byte consumer at SHA-256 `79725d02f3615b75f01009901cdacd80d90ec81cc8a018477df2fc490f83c377`.

Only three implementation choices change:

1. Direct `import all JainFirst.Analysis.RelativeJetSection` exposes the existing section definition for conversion.
2. The two existing private canonical jet and jet-with-fibre instances move after the edge variables and specialize their generic index to the already retained `RemainingDart edge`. The old generic registrations are removed rather than left as competing instances.
3. A private full coefficient-domain instance uses `Prod.normedSpace` for `Parameter × (ReferenceJet (RemainingDart edge) × Fibre)`.

The complete source tail from the trace-atlas declarations through every packet field, public theorem and proof is byte-identical to the preceding candidate. The other six implementations, expanded Audit, contribution manifest, compiler/checker/controller, workflows and blueprint are unchanged by this commit.

## Canonical structure and same-witness check

I compared the jet instance body directly with the accepted `NativeRelativeContinuationSectionMovingAttachment` supplier. It is the same body under exactly the substitution `index := RemainingDart edge`: the same finite-feature normed-space synthesis, `smulCommClass_self`, `ContinuousLinearMap.module`, `ContinuousLinearMap.toNormedSpace`, and outer `Prod.normedSpace`. The jet-with-fibre and complete coefficient-domain bindings likewise use the existing product constructor.

The source introduces no new primitive norm, arbitrary class parameter, mathematical hypothesis, smaller state carrier or changed target. In particular, it does not assume a normed-space instance from the caller to bypass the failed synthesis. The retained reference C, principal/zeroth coefficient tuple, literal sectionMap body, native readbacks, original spectral-rate certificates, full chord carriers, state-plus-real-neck Fredholm premise and full derivative conclusion are unchanged.

This is a source-level coherence check of the actual constructors and operands. It is not an independent Lean proof that every implicit dictionary projection converts. The raw goal shows the densely-normed real-field projection in the coefficient product and `Real.normedField` in the jet goal; their successful elaboration at these use sites remains a fresh compiler gate. The final expanded Audit must still expose the actual public types, constructor type and definition body.

## Authenticated failure motivating the bounded trial

I independently rehashed the original failed457 ZIP against fresh provider metadata: artifact `16399286597`, run `48528519706`, attempt 1, source `457d5cad07b9cf75bdcd61bd582238320556c81a`, 30,071,968 bytes, SHA-256 `36ddb6cafff5b8bb2f57c538ad7fe325cb2dff0c3ee183d7bf286dc24cf20afb`. The embedded TAR hashes to `873049fa7826f0215f2c384d306ae2df7740dd5a85324784f7a190f492bd8081`.

Inside that original archive, the consumer source is exactly 79725d02. Its complete failed log is 6,153,952 bytes, SHA-256 `d568dc79cfa2908cdcef6f8d43ce6d3d9c38028a2138183d36b6686608220284`, and matches the strict receipt. The source inputs were stable, no consumer outputs were produced, and the records show 43 passes, one consumer failure, and Audit `blocked-by-failed-owned-import`. No Audit.log exists.

I independently hashed all three indexed raw goal slices and parsed their top-level application spines without relying on the abbreviated pretty printer. Lines 153 and 155 have byte-identical 2,059,954-byte `NormedSpace` goals for the full coefficient product (slice SHA-256 `1f3ea4c01aebf8bec3335abf9795ea85d4a6d8bf8e4d0bb60742c343e2e58529`). Line 177 has a 2,028,127-byte `NormedSpace` goal for the retained reference jet (slice SHA-256 `4cd1cc4fc2b78915c003382d976bdfa0cf4a7b8d79309e1959651861944565f1`). These observed targets support the narrow placement/specialization trial. The private-notation pretty-print failure is not treated as a reason to publish notation or weaken a theorem.

The later recovered-declaration and dependent argument-conversion errors do not establish a separate mathematical defect or successful repair. Source contains no added sorry/admit/axiom. Fresh elaboration must determine whether the new bindings resolve the actual failure.

## Review records and remaining gate

The source/inverse/supplier/complete-log/goal checks are recorded in `independent-source-and-goal-readback.json`, SHA-256 `18b0f26733591f59ae73c9c6141bd65a68049956fb24dedcebf6b640028b9003`. The independently authenticated original failure boundary is `independent-failure-boundary.json`, SHA-256 `f064a36e6612f4095857edd2c1056b31104ae91d59c06669e16b00727f63bb29`. The latter intentionally does not claim a new rehash of every borrowed/compiler/output binary.

Root received the source-trial approval before publication. The reported new run is `48534724998`, job `149110949368`, at the exact0ef source. All seven implementation modules plus expanded Audit must pass afresh, followed by the full 24+1+1 actual expression/origin/recursive-axiom and original-contract review. The earlier accepted six-origin result remains separate.
