# Moving4 selected original warning diagnostics

This is a deliberately partial exact selection from the actual failed run `48734268675/1`, job `149810734224`, at source `452f059f6283c8fec70faecf4714772e4d1256f3` and controller `081ff560ff47f2b7a620b686e62d0d6a9eb545d4`. The original compiler runs with `--wfail`: these unused-section warnings caused real target failure, not acceptance.

The full original job is 245,961 bytes / SHA256 `3fa27d6819af5527aeac5fd2d8c8f4bd031da660bb1ef9fcffe9905a672c03af`. The exact indexed incremental record is 102,725 bytes / SHA256 `cf83dfb7428972840d9c5aababd58bb71b2753afe29baa71f1b7208979818e7b`, uniquely recovered from original full-job lines 864–987 after removing only timestamp prefixes. Both complete originals remain internal, including the incremental audit output.

## Original full-job lines 866–867

```text
warning: JainFirst/Pairwise/NativeSelectedMovingEndpointBranes.lean:77:0: automatically included section variable(s) unused in theorem `JainFirst.Pairwise.NativeSelectedMovingEndpointBranes.movingLowerBrane_start_eq`:
  [Fact (R < 1 / 8)]
```

## Original full-job lines 872–873

```text
warning: JainFirst/Pairwise/NativeSelectedMovingEndpointBranes.lean:105:0: automatically included section variable(s) unused in theorem `JainFirst.Pairwise.NativeSelectedMovingEndpointBranes.movingLowerBrane_finish_eq`:
  [Fact (R < 1 / 8)]
```

## Original full-job lines 880–881

```text
warning: JainFirst/Pairwise/NativeSelectedMovingEndpointDirectional.lean:128:0: automatically included section variable(s) unused in theorem `JainFirst.Pairwise.NativeSelectedMovingEndpointDirectional.movingEndpoint_track_eq`:
  [Fintype V]
```

## Original full-job lines 984–987

```text
Some required targets logged failures:
- JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
- JainFirst.Pairwise.NativeSelectedMovingEndpointDirectional
error: build failed
```

All runner traces, linter-disable suggestions, complete audit/type/origin payloads and other original lines are omitted. The diagnostic-preserving repair and new full three-root fresh validation remain separate requirements. No failed-run acceptance checker was invoked.
