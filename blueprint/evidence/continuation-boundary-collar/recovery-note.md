# Recovery of the independently accepted collar evidence

The original executable acceptance concerns run `47818700065`, job
`146627349076`, source union `9ef05c01a9d3dcfee0b09093d1a284352b430094`, and helper
`41e9b2fc0b6a7339448fcd939b7125e19c31d931`. Its provider artifact is
`16060845262`, containing 22,627,574 bytes with SHA256
`96a66799fae6f2fa83ff3b06aab5be6e653b28031c4dc65c109e29857d69fe63`.

An executor replacement interrupted publication and removed the local working
files and function-state backups. The accepted report was recovered byte for
byte, with its original SHA256
`040f1bc17fa9aa8e71f73d27c43d8c9af4c80374c7c32ca46e3ca0a4ea4359d9`.
It records the earlier independent acceptance; its recovery is not a new
compiler run or a new acceptance assertion.

Fifteen of the seventeen original publication files were recovered byte for
byte. This includes the original publication manifest, SHA256
`a2bf2726e8a49eb2be796daf878d2bec82dda5a95bcc945d0bde4b14a714d25d`, which binds
the identities of all original files. The two missing original payloads are:

- `review_collar.py`, 26,975 bytes, SHA256
  `5df6f48e434de40e78ec4eb44b62e6ef414651603f10c1e6b67b7331c21980aa`;
- `integration-review.json`, 968 bytes, SHA256
  `c5ec0a3ec01f20d9710659ecea281a603d84021220fc4bc92e4ad06b50a1bfe0`, the
  superseded integration check for commit `ce450dcd6706a4b7eff9248a0e5ad65c8e7ed3d2`.

Their recorded hashes are preserved. No replacement file is represented as
either missing original, and the historical manifest does not assert that its
complete original directory has been restored.

## Separately identified recovered checker

`review_collar_recovered_v2.py` reconstructs the independent verification logic
under a new source identity. The surviving original source/import/recipe/output,
recursive replay and exhaustive declaration checks were retained. The lost
prefix was reconstructed with explicit provider, ZIP, manifest, duplicate-JSON,
checkpoint-adoption and restoration-marker checks. The restored checkout is
used only when each consumed source matches both its immutable Git blob and
the compiler parser's SHA256.

This checker must reproduce every observed count, strict root receipt and
checkpoint foundation recorded in the byte-identical historical report. Its
source and input hashes are checked again before it writes a successful report.
It runs no Lean compiler and performs no binary cache adoption. The original
failed R6 checkpoint producer remains explicitly recorded as a failed whole run;
its identified foundation is separate from the ten owned roots compiled freshly
in the successful R9 run.

The recovered checker was independently reviewed in full before execution.
That review also refetched the complete immutable source and helper Git trees,
confirming all 1,122 required source/configuration blob mappings and all 18
helper mappings. The source-review record has SHA256
`456b7b316c41401defe147311824640939e2ba261445dcd891e89c08ba865049`.

The separately identified checker has SHA256
`c5a5906bb14013b36215043357fd08a02119c86608908655ba35f3f10667efe4`; its input
packet has SHA256
`b890c9c406e8f91aee914d77fbe0e1ee3b9e8931659b57895cd63f626c73a019`.
Its artifact-only execution completed successfully and reproduced every
historical observed field, all ten strict root receipts, and the checkpoint
foundation. The new report has SHA256
`b27c6b44383f831b4a7f040ec766ac87643c85ff7aca09567a9cf7664513049b`.

This rerun verified 7,447 artifact entries; 1,107 project source/receipt bindings
over 9,218 closure modules; all 25 affected descendants; all ten freshly
compiled strict roots and 60 actual output parts; and 145 actual-origin
declarations, including nine private declarations and the exact 84 required
public heads (69 theorems and 15 definitions). The recursive axioms remain
`Classical.choice`, `Quot.sound`, and `propext` only.

The fresh publication manifest covers only files actually present. The
byte-identical original manifest is retained as
`historical-publication-manifest.json`; it describes the historical package,
including the two missing original payloads. The copy
`collar-executable-review.json` is byte-identical to
`independent-executable-review.json` and supplies the historical report under
the filename expected by the recovered checker.

To reproduce this evidence check, provide the identified evidence ZIP and an
exact source checkout, then run `python3 review_collar_recovered_v2.py INPUT`.
The input packet records the recovery workspace paths. Only its `evidence_zip`
and `source_directory` paths need adaptation on another machine; the checker
records the resulting input hash while all immutable artifact/source/helper
pins and verification gates remain fixed. This command runs no Lean compiler.

## Mathematical and action-status boundary

The accepted construction retains the actual selected continuation data,
original endpoints and full compact factors. Its bounds concern finite-cut
signed symplectic area. It does not assert whole-strip energy, endpoint-cap
construction, class/Maslov attachment, regularity, or count identities.

The upstream source, evidence and paper publication has since completed. The
original finite-K-face mathematical contract remains Open: the implemented
family has identity at finite neck zero and the same selected maps at the
broken infinite-neck limit. The collar action's Open status therefore reflects
that mathematical contract boundary, rather than a pending archival approval.
Neither evidence recovery nor an artifact-only rerun promotes an action.
