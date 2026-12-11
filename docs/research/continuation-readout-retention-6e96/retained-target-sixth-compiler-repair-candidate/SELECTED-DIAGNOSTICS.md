# Retained5 original terminal failure — bounded selected compiler contexts

Status: genuine source-build failure. The exact compiler evidence is preserved here for a source investigation; no fresh package acceptance is claimed.

- Proof `d30fec34c32fa4f1f4ddb71af5c0d26e2d5046de`; producer `5d63697bb598dc390ec7999f61fd77b3b966f340`.
- Run `48792589501`, attempt `1`, job `150009304487`.
- Complete original job: 194987 bytes / SHA256 `2e8ccae03eab805b28f64ee3eae1ebab0a74af2d7d0c01442cef6c77ec710c6f`.
- Exact indexed incremental: 2985 bytes / SHA256 `1c129f08584526d5585632a5a09a0338424864ede6853cce2fa59a150090500d`, original job lines 1000–1011.
- Recovery removes only the original Actions timestamp prefixes, with all remaining bytes and the final newline retained; the entire internal incremental matches its original printed index.

## Observed radius-restriction build progress

Original job lines 1000–1000; 98 bytes / SHA256 `71f40914f110a6d80dd2c92d7a294d379d379e98ad94cc00aae85ed9be59eeef`.

```text
✔ [22707/22715] Built JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction (7.4s)
```

## Original private-realization timeout at the unchanged limit

Original job lines 1003–1007; 339 bytes / SHA256 `734ea55c67bf8bed38cd8abd29960a0ea6075915b43cf9ba14f361b4ae7f9346`.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:149:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (12000000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

## Later kernel reference to the unavailable private realization

Original job lines 1008–1008; 272 bytes / SHA256 `4a9947dbd5e82f109e388dd03f5343e11be7087c7114e0d7e67f1e93d603252b`.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:318:8: (kernel) unknown constant '_private.JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm.0.JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_restrictedAutonomousRealization'
```

These are the only two source-error headers. The two equality-goal diagnostics from Retained4 are absent. The later kernel reference names the same private realization that failed earlier, but this handoff does not substitute an inferred cause for the displayed evidence. The exact unchanged source at line149 and its later caller remain available at the pinned proof.

The compiler's generic heartbeat-setting note is retained as an original diagnostic, not recommended as a repair. The existing 12,000,000 limit, all other budgets, all public contracts and the current 21-public/10-private/9-body audit requirements remain fixed. The displayed upstream build is incremental progress only. All ten original copied source/configuration/manifest/parser records match the fourteen freshly read immutable current inputs.

Build/fresh step14 failed. Readable collection/upload and checkpoint preservation/package/upload15–19 succeeded. The long runner command, process/build footer and complete original records remain internal. No other source diagnostic is omitted and no failed receipt checker was invoked.
