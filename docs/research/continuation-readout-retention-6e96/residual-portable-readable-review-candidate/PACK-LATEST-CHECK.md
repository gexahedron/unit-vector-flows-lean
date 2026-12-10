# Portable donor run-record scope

**No workflow correction is indicated. This conclusion binds the unchanged source logic to original consumer run IDs; actual archive admission remains a runtime check.**

Both original donor workflows restored the earlier standard b3 checkpoint through unchanged `ci.py fetch`. Their successful post-restore checks required all inherited run plans to name `b3c2fb08af0ea3f07de0d14779a44e7555f9b8d2`. Each donor then invoked one build, whose unchanged implementation creates `runs/<time.time_ns()>`.

The exact original readable indexes identify the new donor records:

| Donor | New original run directory | Plan source |
|---|---|---|
| Geometry 48519516565/1 | `.lean-ci/runs/1796897038139604158` | `2eef71941f43a71bb70310dc7609e95ff9e8cac7` |
| Residual 48524213011/1 | `.lean-ci/runs/1796898542630810079` | `2a7ff96c61da7a23836c93b6dba507154f5fedbf` |

The geometry index SHA256 is `0e9e94491f9a7982498a1d36aa143b4a090abac23749eaa18af6ad7ee04184b8`; the residual index SHA256 is `fce3697a6dea69de649ba94883af68a15f7d9ffac2d86dae22b0343cb1b66cb3`.

The unchanged packer, SHA256 `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`, selects:

```python
latest = sorted(p for p in runs.iterdir() if p.is_dir())[-1:] if runs.exists() else []
```

It archives the ABI cache and that latest run directory only. It does not re-export every inherited run directory. Thus inherited b3 cache artifacts can remain useful progress while the older b3 run records are excluded from the newer donor packet. `fetch` itself downloads and restores; it does not create an additional consumer build record.

The new geometry d494 and residual 61ef workflows restore only their immediate portable donors. Neither overlays the older b3 seed or invokes the old fetch path. The assertions that all restored plan sources equal the immediate donor therefore remain appropriate. They should stay fail-closed; allowing b3 run plans would unnecessarily relax this provenance check.

This is not a claim that an unseen tar inventory was inspected. The actual downloaded archive and post-restore plan-source checks must still pass. No archive download, compiler execution, workflow edit or cache mutation was performed for this source check.
