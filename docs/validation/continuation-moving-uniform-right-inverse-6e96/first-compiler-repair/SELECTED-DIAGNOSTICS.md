# Selected original uniform right-inverse failure

Producer run `48753954830/1`, job `149876459203`, finished with the owned incremental build failing. This is a bounded selection from the original completed job, not a fresh acceptance record.

## Exact selected compiler context

Original job lines 939–949, inclusive, after removing only the service timestamp prefix. The selected compiler bytes are 608 bytes, SHA256 `fbd17bf66011a00223f63a439e73c5c206a11fd7991bd2ab31654a898b32241f`.

```text
error: JainFirst/Native/StripAnalysis/StripDirectionalUniformRightInverse.lean:36:4: Type mismatch
  Continuous.sub continuous_const (Continuous.smul continuous_id continuous_const)
has type
  Continuous[?m.98, ?m.99] ((fun x => ?m.75) - id • fun x => ?m.100)
but is expected to have type
  Continuous fun α => stripJetOperator 0 P p A - α • stripGrowingValueL 0 P p

Note: The following definitions were not unfolded because their definition is not exposed:
  Lp.operatorMultiplication ↦ 10
Some required targets logged failures:
- JainFirst.Native.StripAnalysis.StripDirectionalUniformRightInverse
```

The separately indexed 2,905-byte incremental original is retained internally and was recovered uniquely from original job lines 936–950 with exact SHA256 `6e95c64553b6f273020d0405b6829d0f2ae9cec4833afa3ea8026396d687ea0b`. The complete job, complete index and archive are not included here. The prior generic CompactRightInverseBound owner built successfully; there are no fresh/audit files in this failed consumer index. A repair requires source/API review and a new genuine build.
