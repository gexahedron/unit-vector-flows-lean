# Original residual gate failure log

This directory preserves the complete, unchanged original log of job **149074551824**, [run 48524213011, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48524213011), as bounded literal UTF-8 text parts.

The original log is **167,924 bytes**, SHA256 **`6f304327b4c90b105737c2bd4d10b70a45b1cff8e55f19279012fc7438d35e52`**. Concatenating the listed part bytes in manifest order recovers it exactly, including every original timestamp, diagnostic, control sequence, and newline. The parts are not summaries or re-rendered audit records.

Verify without writing a reconstructed copy:

```bash
python reconstruct.py
```

To create a new exact copy, use `python reconstruct.py --output job-149074551824.log`. The output path must not already exist.

## Outcome and limits

The immutable proof source was `2a7ff96c61da7a23836c93b6dba507154f5fedbf`; the orchestration source was `3571ea2d62fa0b1fb2a0f9850890101c785cc851`. Incremental build step 12 failed in `NativeContinuationPreglueReadoutResidualBound` because the intermediate `le_max_right _ _` bound left its first operand unresolved. The log also contains the concrete unused-section-variable warning handled by the separately reviewed narrow source repair.

The original small readable artifact is **16403178440**, 23,875 bytes, SHA256 `c31a03b3f53bbc634211febffaf4755ee389980023410b411d5735a13919c442`. Its original failure summary reports acceptance `none`. No strict fresh gate or actual audit was reached.

Cache preservation, checkpoint packaging, and artifact upload succeeded. The exact successful branch-local save key appears in the original log at **2026-12-10T11:52:07.4896231Z** and is recorded in the manifest. This failed run supplies reusable incremental progress only.

The portable checkpoint is artifact **16403294242**, size 3,252,091,911 bytes, digest `8796e7f110f0ac0cab138a59fa3820b61a8c2d77aba7016d0a9cc300650e8109`. Only its original metadata was inspected; that large archive was not downloaded here. Its existence does not supply compiler acceptance, and it does not relax the pinned checkpoint-admission rules.

These files change no proof source, controller, workflow, manifest, production ref, or build cache. The reconstruction script performs byte/hash checks only.
