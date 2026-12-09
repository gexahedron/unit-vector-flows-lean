# Analytic-loop restricted normed-space aliases

Author: `/root/paper_gap_review`, applied with the parent's assignment after the cache owner confirmed neither loop was running and preserved the prior source/receipt/log. This is an author change record, not independent acceptance.

Each loop now has a private local instance that returns the existing restricted normed-space structure directly:

```lean
NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
    (StripW1p weight boundaryPlanes 4)
```

This follows the maintained `NativeRelativeContinuationSectionMoving.movingStateNormedSpace` pattern. Its purpose is to avoid repeatedly expanding the concrete weighted-state subtype during instance search. No norm, topology, vector-space action, completion, original operator or proof assumption is changed. Both theorem statements and their complete proof bodies, from the theorem keyword onward, were checked byte-for-byte unchanged relative to the immediately preceding annotated sources.

The preceding finite-H attempt ended with external signal -9 and an empty Lean log after heavy artifact paging. This edit does not diagnose that signal as a proof-elaboration failure and does not claim to remedy it. No heartbeat, memory or trust setting was increased. A resumed strict diagnostic and independent instance-identity review remain necessary.

## Source binding

| Source | Before SHA-256 | After SHA-256 |
| --- | --- | --- |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHAnalyticLoop.lean` | `bdb094f78a5c0846847bafe0ccd83cfe407ecac979dfbfcd148577673456af6b` | `cec617823a8a4b4918eaccdb2ae812d61c476c920ccf19f01b2a1f420eee2533` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedKAnalyticLoop.lean` | `12addb785c38d62a9cd7d94eae3d02136f71ed9bf3df4ea1d6a24bdbe3bc30fd` | `b48be0cc3fb6b47cefc09db52a02845dba5fa12c8a457df9b960966ae41f8bb3` |
