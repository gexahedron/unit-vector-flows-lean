# Selected original HALF15 compiler diagnostics

These are bounded, selected excerpts from the original completed job149772461023 for run48722618162/1. They are not the complete incremental log. Only the original timestamp prefixes were removed. Internal runner traces, the command/environment block, recovered pretty-printed goal context and repetitive errors are omitted. No raw audit records are included. The full original remains internal; it has178,999bytes/SHA256 `2faff8fa44f83ca25d8bbc790fcdf81dba871fa9a8a5fdba2926b034aab3662e`. The index-bound incremental has12,831bytes/SHA256 `b9b7b993791d7aef42ce498a30c9d7f50ec45ed4bc5cccde043cadcccb9ffb02`.

## Original zero-based console lines 876–881

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryResidualCovariance.lean:100:0: automatically included section variable(s) unused in theorem `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientVertical_eq_readout`:
  [DecidableEq E]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq E] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
```

## Original zero-based console lines 884–885

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:77:29: Unknown identifier `P`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:70:79: unsolved goals
```

## Original zero-based console lines 905–918

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:108:5: failed to synthesize instance of type class
  failed to pretty print expression (use 'set_option pp.rawOnError true' for raw representation)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:116:64: Application type mismatch: The argument
  axes
has type
  failed to pretty print expression (use 'set_option pp.rawOnError true' for raw representation)
but is expected to have type
  Dart ?m.76
in the application
  (ordinaryCommonMetricReader ?m.78) ?m.81 axes
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:57:24: Unknown constant `E✝`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:177:31: Unknown constant `E✝`
```

## Original zero-based console lines 965–968

```text
Some required targets logged failures:
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
error: build failed
```

The warning is fatal under the original `--wfail` invocation. This failed source has no fresh receipt acceptance; its checker was not invoked.
