# Gauge transport: first actual compiler repair

Status: **source repair candidate, not compiler acceptance**.
Action: continuation-maps--breaking-sliced-inverse (#213). Author: witness_geometry.
The original failed source and run remain immutable.

## Original failure

- Proof 149b44b22a8c193e6ac89172ef0ad721695f3cbd, tree d7c07cbdf1bd6581a2d46212ef8df11b117115d7.
- GaugeTransport.lean: 9,508B, SHA256 5dcd1368c9c342c6c821bd5047d325f41c2f9552a0fbbc3e39f3ad6c2e4a8cdd.
- Controller 80ef6e787c4f13f70af95a9ac8253f65403867e6; run 48688912782/attempt1; job 149658905875.
- Original full job log: 141,941B, SHA256 fa41f371db35c6d18349834f64bbe549eb5a1f61fcd57ae8efd190a7d25bd14d.
- Original incremental log: 3,145B, SHA256 8f9c0af81d82409d39f2a3a6f1b40d96135f3d4f5b6fc97a7e1e9a108df828e8.

I independently retrieved the full job text and matched its complete hash. Removing only the original timestamp prefixes from the contiguous compiler output (original lines 838–855), retaining its final newline, reproduces the complete incremental file byte-for-byte. The original printed readable index independently contains exactly that byte count/hash. Only this small original diagnostic record is included here; no archive, inherited payload or full job export is made.

The actual errors are two partition proof mismatches (source 76/82) between direct equivalence application and application through its continuous-linear-map coercion, followed by kernel excessive memory consumption reported at the native gauge norm theorem declaration (source 116:8). The run has no fresh audit acceptance.

## Coercion repair

The two original partition simpa lists gain only `ContinuousLinearEquiv.coe_coe`.
Pinned Mathlib fc4f59e defines exactly:

    ⇑(e : M₁ →SL[σ₁₂] M₂) = e

This normalizes the original goal's continuous-linear-map coercions to the direct equivalence applications in the already constructed pointwise proof. The partition mathematics and all summation/inverse steps are unchanged.

## Bounded inverse-gauge normalization

The norm theorem no longer asks a definitional `change` to identify the inverse gauge with the reversed-weight gauge underneath its operator norm. It first proves two literal CLM equalities:

- source: (stripWeightGauge δ 0 P p).symm.toContinuousLinearMap =
  (stripWeightGauge 0 δ P p).toContinuousLinearMap;
- target: (stripWeightTargetGauge δ p).symm.toContinuousLinearMap =
  (stripWeightTargetGauge (-δ) p).toContinuousLinearMap.

Both follow from the actual production gauge definitions and the pinned public Mathlib lemmas `symm_equivOfInverse` and `toContinuousLinearMap_equivOfInverse`. The private raw gauge operators remain opaque; the proof uses the explicit finite equivalence constructor rewrite instead of repeatedly comparing their full inverse structures definitionally.

The original public forward norm bounds are then reused after rewriting by those equalities, with the original scalar simplifications. All four exact factors remain unchanged: source/inverse source exp|δ|*(1+|δ|), target/inverse target exp|δ|.

The actual diagnostic identifies excessive memory at the whole theorem, not an independently isolated failing subexpression. This revision removes the observed heavy definitional comparison pattern; only a new controlled compiler run can establish that it resolves the kernel failure.

## Exact preservation checks

Revised source: 10075B/204LF, SHA256 22c709019ead6447c8f8338f3932cffe67804ecdb08c694838d371a2a04097b3, Git blob b735b9f79d40b63d85d2f26815caaec1d36cec27.

SOURCE-DELTA.json records the two exact substitution groups. Reversing them recovers every original 5dcd byte. All three complete public theorem headers, all imports/options and the entire final native transport application are unchanged. No new private declaration, hypothesis, source/target/component operator, trace plane, Q, weight, norm, partition or defect premise is introduced. No heartbeat, memory, warning or compiler-control budget is raised.

The source remains in isolated research docs. Root owns independent review, production source promotion, controller repinning and the fresh retry. No Lean/Lake/compiler, source checkout, cache operation or workflow mutation was performed here.
