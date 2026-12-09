# Accepted fresh compiler evidence

This directory preserves the successful evidence for the original
`collar-coverage--disc-slice-coordinates` action. Mathematical acceptance also
requires the complementary source, original-contract, and exhaustive-audit
reviews in the parent directory. Final blueprint publication is recorded by
the parent `acceptance.json` and `preservation.json` when those gates pass.

## Exact producer

- Repository: `gexahedron/unit-vector-flows-lean`, PR #121.
- Source head: `cc8ec0f35701915c9795da2633935cfa0233fdfa`.
- Tested integration: `a4c2a140b8aa08f1e39e5627c024edc0bf956570`.
- Actual integration parents, in order:
  `413e8e2bd5767d0e1021e160785c47700836b884`,
  `cc8ec0f35701915c9795da2633935cfa0233fdfa`.
- [Workflow run 48162644482](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48162644482),
  attempt 1; job `147818992848`; both conclusions `success`.
- Artifact `16219351020`; provider ZIP SHA256
  `92d4907b801bd48c8af8139bf6ecbd17415d47f601bc37fa29a07092a9253398`.

The provider's event `BASE_SHA` is not substituted for the actual checked
integration parent. The source head and tested integration are distinct and
are explicitly bound in the API, transport, compiler, and review receipts.

## Complete preserved archive

`evidence.tar.gz` is the exact archive from the successful Actions artifact,
not a reconstruction. Its SHA256 is
`da06f32cd52e96fdd34ed92ef6d4381f3301ee908d0fefd85701ec3cbe6e56d4`.
It contains all 78 inventoried files, 26,856,763 uncompressed bytes: the exact
sources and build configuration, strict compiler receipts, complete logs,
48 fresh output files, and the complete recorded borrowed-input inventory.
`manifest.json` binds every member by byte count and SHA256.

To inspect an independently checked extraction from this directory:

```sh
sha256sum --check evidence.sha256
mkdir extracted
tar -xzf evidence.tar.gz -C extracted
```

The archive's exact file hashes were verified before acceptance. The readable
copies of the strict receipts, build plan, summary, logs, and parsed audit
are included beside it. `published-inventory.json` hashes those copied files.
The publication-compatibility review is produced separately against the
exact merge/publication base and is not part of the CI producer archive.

## Results and limits

All eight owned roots passed fresh compilation with
`-DwarningAsError=true -j1 -M10000`, exit code zero, and stable inputs.
The pinned compiler is Lean 4.36.0, SHA256
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
Each root has six fresh output parts. No owned import resolves to the
borrowed output namespace.

The exhaustive actual-origin audit has 67 declarations in seven
implementation modules: 43 private declarations and 15 required exported
theorem heads. All 40 definitions are axiom-free; the 27 theorems use only
`propext`, `Classical.choice`, and `Quot.sound`. The audit includes generated
declarations outside the implementation namespace. Every transcript row
and count is reconciled in the independent review.

The small archive deliberately omits borrowed dependency bytes. It retains
the complete 37,895-file borrowed namespace inventory with producer-side
stability checks, and 405 per-root direct-input records (327 distinct
artifacts). Exact input roles and the resulting limits of transport review
are documented in `independent-artifact-acceptance.json`. Cache reuse itself
does not grant mathematical acceptance.
