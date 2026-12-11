# Core-only Expr DAG smoke evidence

The diagnostic check passed using the exact Lean 4.36.0 compiler binary with SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`. This is serializer and cross-module execution evidence; it is not acceptance of the repository's mathematical contribution. The full 43-root fresh gate remains required.

## Exact source

The successful helper is the unchanged block between `-- BEGIN RELATIVE_FREDHOLM_EXPR_DAG` and `-- END RELATIVE_FREDHOLM_EXPR_DAG`, including the marker lines and final newline, from RawSectionAudit at commit `6c20996708265c473e87f681769547e7438fa613`. Its source blob is `fed0ec45122b248247fd4b6069ad4a511d8f4a84`, and the complete source SHA256 is `e447b407f4294528e8f89436c1302202a52c9071193a900c866ee0403916bf53`. The 29,400-byte extracted block has SHA256 `eadf4dd26d9614cbfe5eba0d78cb0f876bbc0bf76440382684228bf6242155b2`.

The extracted module adds only `module\npublic import Lean\n\n`. The separate consumer uses `meta import all ExprDagCodec`, invokes the public unsafe codec only from run_cmd, and checks actual native constructor payloads. The successful runtime binding originally recorded a local uncommitted candidate; this directory separately binds those identical bytes to the subsequently saved source commit. Historical receipts have not been rewritten.

## Results and bounds

The exact helper compiled in 1.57 seconds with an empty log. The separate consumer completed in 7.09 seconds. Both used `-DwarningAsError=true -j1 -M4096` and a 180-second wall bound. The codec's shared 1,000,000-work limit was unchanged.

The complete output contains 27 native roundtrip records covering all 37 allowed closed constructor tags, 86 independent wire fixtures with 54 accepted and 32 rejected, and two work-budget rejection checks. Native checks include distinct source positions, complete raw substring carriers, ordered duplicate metadata entries, binder annotations, large numeric payloads, numeric versus string Name segments, let nonDep flags, a 10,000-level shared expression and a deep application spine. The independent wire cases also exercise a 10,000-level shared DAG. No unexpected output lines were present.

The full 531,794-byte `smoke-local3.log` is retained; its SHA256 is `2d14ae904dbb3ff71181a26a6d118d0e3dcffff94f20a779b60dd97e3f38e73f`. Inputs, original command/exit/elapsed-time receipts, and the two earlier failed parser checks are included. Those failed checks exposed record syntax, reserved constructor spelling, and public import visibility; they did not compile project proofs.

## Reproduction

Copy the two successful `.lean.txt` inputs to `ExprDagCodec.lean` and `ExprDagSmoke.lean` in a fresh directory containing `independent-fixtures.json`. With the verified compiler and that directory as LEAN_PATH, run these commands serially:

```sh
lean -DwarningAsError=true -j1 -M4096 -o ExprDagCodec.olean -i ExprDagCodec.ilean ExprDagCodec.lean
lean -DwarningAsError=true -j1 -M4096 ExprDagSmoke.lean
```

No Mathlib, project compiled cache, source proof build, or mathematical acceptance publication is involved. The supplied runner records complete log hashes and keeps every run's acceptance field false.
