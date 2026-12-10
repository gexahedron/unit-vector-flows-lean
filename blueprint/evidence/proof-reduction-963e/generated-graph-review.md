# Independent review of the generated graph

The generated graph at commit `8c2913c496a95abbabfc58af6ac13c4ab665f192` was compared with the independently simulated reduction from baseline `74df9e63a064544001f77276fa7ed9d31d4d10c4`.

| Status | Baseline | Reduced |
|---|---:|---:|
| Open | 96 | 83 |
| Conditional | 12 | 10 |
| Proved | 614 | 604 |
| All nodes | 722 | 697 |

The reduction removes 13 Open and 2 Conditional actions. Ten already-Proved ancestors become unnecessary; these are not counted as unfinished work removed. The generated graph has 1,739 arrows. All retained node statuses, selected witnesses, conditional hypotheses, target statement, node positions and sizes, panel frames and viewport are preserved. No new action or status promotion is used.

The source review independently checked the original contracts, surviving consumers and recursive dependency replacement. In particular, `local-index-gluing--disc-face-index` remains required. The equation for a retract is written with the correct composition: `id = p i + d h + h d`.

The unchanged blueprint builder passed in hosted run [48593239436](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48593239436). The migration report and hosted receipt record the actual counts, source hashes and validator results. This is a review of a proof-plan reduction using existing accepted declarations, not a new Lean build or an assertion that the retained geometric producers have been formalized.
