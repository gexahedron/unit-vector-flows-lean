# Exact V9 identity regularity compiler feedback

This packet preserves diagnostic evidence for proof source `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`, helper `c5749c6cb565e6c0c1a39fd72fc51c468b651efb`, [run 48487997383](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48487997383), attempt 1, job `148951588485`. The run completed with failure. It does not validate later source changes.

## Actual result

All sixty-four allowed dependency targets and all eleven guarded dependency stages passed. The complete non-owned import boundary passed. Nine owned incremental checks passed, two failed, and four descendants were blocked. Inputs remained stable. Full fresh compilation, exhaustive Audit and the runtime verifier did not run; the action remains Open.

CertifiedIdentity reported four parser errors where `omit` followed a declaration documentation comment, plus a line 159 type mismatch whose displayed equality types are visually identical. ReferenceGeometry reported unused-section-variable warnings for `certifiedReference_ends` and `certifiedReference_sides`; the unchanged `--wfail` build rejected them. Exact complete logs are in `raw/proof-evidence/logs/`, including their corresponding common-controller receipts. This packet contains no source repair.

## Transport and checks

Both complete small ZIPs were downloaded and authenticated against independently queried GitHub artifact metadata. Every ZIP member was completely read with CRC and SHA256 checks, after path/type/size validation. All eighty immutable source blob and SHA256 bindings matched the guarded source. All 159 guard-listed proof bodies and receipts were present and hash-checked. The diagnostic and status guards are byte-identical.

| Artifact | ZIP bytes | SHA256 |
| --- | ---: | --- |
| Diagnostic `16375746122` | 4,969,791 | `c2efe6f4ea26cb667b7aa4641f679bb67842beb0697094bc7357d892f8fd5d07` |
| Status `16375572837` | 16,437 | `ace9d824b27093683719434a0c824fed0d309c7072916c90a8409a0453110184` |

The packet retains all 163 small diagnostic text members and all three status members exactly. The only omitted diagnostic body is the large native donor map `donor-checkpoint.json`; its full original hash/size and entry-count summary are preserved. No native binaries, toolchains or signed download URLs are included. `packet-manifest.json` hashes every retained packet file.

The complete producer job log is preserved separately. A reviewed read-only receiver at `e361e861d9d3ef1dbf3fe5c927b14a1b5c46c801` was queued while the local executor was offline; its source and pinned control are included as transport provenance. This packet's authentication uses the direct recovered executor and does not claim that the queued receiver has run.

## Native progress is separate

GitHub reports native artifact `16376380162`, 3,637,418,638 bytes, SHA256 `10b580d82bd38187be5546edb519a135998e0397e26a85d0051436299a918c27`. The authenticated status records inner `checkpoint.tar.gz`, 3,637,418,280 bytes, SHA256 `34d928b0f5330c40e556864582f0fa4b98911b9547ef1b33abc4d853e4cde280`, containing 102,086 files. No native archive was downloaded locally. Any later reuse must verify complete outer/inner bytes, producer/source/marker identity and compiler/configuration compatibility before unchanged common admission.

Source review, native cache admission, current compilation, exhaustive audit reconciliation and mathematical contract acceptance remain separate.
