# Hosted compiler evidence: run 48456081570, attempt 1

This directory preserves the exact normal artifact from the successful scoped
GitHub Actions producer for `continuation-maps--breaking-value-uniqueness`.
The provider ZIP is stored losslessly as sequential 256 KiB binary parts.
`transport-manifest.json` records every part's size, SHA256 and Git blob identity,
the complete ZIP and inner archive hashes, and the actual producer and source
identities. The final official provider records are retained alongside it.

Run the reconstruction script with an explicit destination:

```sh
python3 reconstruct.py --output /tmp/continuation-breaking-value-uniqueness-48456081570.zip
```

The script authenticates every part, the reconstructed provider ZIP, the original
inner checksum, the inner archive, and the native producer identity. It does not
execute Lean and does not overwrite a different existing output. The original
ZIP contains `evidence.tar.gz`, `evidence.sha256`, and `manifest.json`; its inner
archive retains the exact native logs, common receipts, all owned fresh output
facets, source/control snapshots and borrowed-dependency inventory. Inherited
dependency binaries are not included.

These are transport and native compiler records. Mathematical acceptance requires
the separate independent original-contract, complete axiom/definition/type, DAG,
and common-receipt reviews; reconstructing the ZIP alone does not grant it.

Producer: [scoped run 48456081570](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48456081570).
The preserved artifact is 16359503427; the exact head is
`fb50f55a85b2e6f4a461f217dbe16df5e664679b`, and the tested integration is
`28ee962b4a0c28c12904d72dd20276d4ec85a9a6` over base
`57f24704ded209067fedc2274e8fd002353759b1`.
