# Independent acceptance review of the original native-limit evidence

Date: 2026-12-09  
Reviewer: independent claims/strip agent, ba51  
Action: ordinary-low-dimensional-compactification--limit-uniqueness

## Result and scope

The unchanged, previously reviewed final-evidence checker passed the authenticated original primary artifact. This review independently fetched the GitHub producer and artifact metadata, checked the exact provider ZIP size and SHA256, compared all 252 extracted file entries against that ZIP with no extra extracted files, authenticated the checker bytes, and executed that checker again. Its output is byte-for-byte identical to the separate hosted evidence reader's output.

This is verification of the full fresh compiler receipts, exhaustive origin/axiom audit, and their source/provenance binding. The independent mathematical contract and paper-alignment reviews remain separate evidence. This review does not itself run Lean again, prove the whole Jain conjecture, or authorize a different source tree.

## Authenticated immutable pins

| Item | Exact value |
|---|---|
| Proof commit | 48d2cf79ff4e0394e1ade73797eb36e80d83b733 |
| Proof tree | 7b4ba263b3477a6b1f098ba7d4bd63df01865c9e |
| Primary controller commit | 2a78f33cd8390049050510e39cf2f87b0e08fb75 |
| Primary run / attempt | 48268937741 / 1 |
| Primary job | 148181437046, scoped-verification |
| Provider artifact | 16267725597, native-limit-verification-ba51-48268937741-1 |
| Original provider ZIP bytes | 9,149,602 |
| Original provider ZIP SHA256 | 54c7799ef6e0c1cafc9e3de2f7f5e24c9bf4f577741c41f22d226fda3c245b64 |
| Exact checker Git blob | 79717635a650a9ec9347be5f6e57d5c3c415975e |
| Exact checker bytes | 11,304 |
| Exact checker SHA256 | 1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524 |
| Independent hosted reader controller | 6cdbd3dd6992dd21b217d78896778398346c7d36 |
| Independent hosted reader run / attempt | 48271042840 / 1 |
| Independent hosted reader job | 148188701184, verify-original-evidence |

I fetched these current provider observations directly through the GitHub connector, using the repository's run, run-jobs, and run-artifacts endpoints. The primary run and job both report completed/success at the exact primary controller SHA and verification branch. The source-binding step, entire fresh contribution build, unchanged-input check, and diagnostic upload all report success. The provider artifact is unexpired, belongs to that run and controller, and its provider-supplied digest and size equal the exact local original ZIP.

The hosted reader run and job separately report completed/success at its exact controller SHA. Its checker-authentication, exact-proof checkout, original producer/ZIP authentication, exhaustive fresh-output verification, and accepted-result/upload steps all report success.

Provider references:

- https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48268937741
- https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48268937741/job/148181437046
- https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/runs/48268937741/artifacts
- https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48271042840
- https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48271042840/job/148188701184

## Independent execution

The local checker was required to have the exact 11,304-byte reviewed SHA256 above. The original ZIP was required to have the provider-supplied size and SHA256. Every non-directory ZIP entry was checked for an absolute/escaping/backslash path or duplicate name; its extracted file had to exist inside the extraction root, be a regular non-symlink file, and have bytes equal to the ZIP member. The extracted file set had to equal the ZIP's 252 file entries exactly.

The unchanged checker was invoked with:

```text
python3 verify_native_limit_evidence_ba51.py artifact \
  --proof-sha 48d2cf79ff4e0394e1ade73797eb36e80d83b733 \
  --proof-tree 7b4ba263b3477a6b1f098ba7d4bd63df01865c9e \
  --controller-sha 2a78f33cd8390049050510e39cf2f87b0e08fb75 \
  --run 48268937741 --attempt 1
```

It exited 0 with empty stderr. The exact JSON stdout is 3,064 bytes, SHA256:

`1325b13f7cfc2cc3379f824ba77578fdb4fc58ebb26109d74b62f2e061955f8e`.

That stdout equals the hosted reader artifact's `independent-primary-contribution-check.json` byte-for-byte. The root-restored original ZIP and the hosted reader's untouched original ZIP also have the same provider-authenticated digest and size.

## Checked results

| Check | Result |
|---|---:|
| Fresh strict records | 29 |
| Implementation origins | 28 |
| Required public heads | 114 |
| All declarations attributed to those origins | 183 |
| Private declarations included | 61 |
| Standard allowed recursive axioms | Quot.sound, Classical.choice, propext |

The fixed scope contains the 28 implementation modules and one exhaustive audit module. The checker verifies that each accepted owned root was freshly elaborated with strict warning-as-error settings and stable exact source bytes. Every required output facet is present and bound by its recorded digest. Every direct import from another owned module must use that earlier fresh owned output, with all six facets; inherited borrowed artifacts cannot supply any owned basename or suffix. The audit includes actual-origin private/generated declarations, checks all 114 required public heads and their nonempty types, and checks recursive axiom rows against the fixed three-standard-axiom set.

The primary result binds:

- Compiler SHA256: db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00.
- Source-binding SHA256: 5d13a4e5cc1e088b57ef7206611bf0dc2176a7380b07fd996ff5859ad41f6531.
- Strict-results SHA256: 8a265634b57521596d4c28d8c91c182163561443f0a8dfa2de71a25731ed9028.
- Exhaustive audit-log SHA256: ea13a181aaa5ac84941a69784a8fc14167e0b569b0436bf06b9ee56630ed19c8.

The separately authenticated hosted reader reports a conservative inventory of 2,519 compiled project/configuration source paths, SHA256 `6f186aa557e30e57b4ff59fdec5425ab9e3dd077fc85d8f72220c7f514d2733c`. Integration into a later main must preserve every listed source digest, in addition to the owned roots. The guarded renderer template enforces that requirement when bound to the exact accepted inventory digest and a reviewed integration commit/tree.

## Relationship to earlier diagnostics

The same unchanged checker had already rejected real incomplete/failed artifacts: run 48255963264 lacked one complete fresh contribution, and run 48249383041 had the wrong primary scope. Those historical failures were never promoted to acceptance. This original run supplies the positive case for the exact checker without weakening a gate or adding an owned-cache exception.

No repository ref was changed by this review. Exact source, contract, current-main compatibility, and publication guards still apply to the root's integration work.
