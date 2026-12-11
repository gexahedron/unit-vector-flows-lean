# Repairs after the c608 compiler check

Scoped [run 48460936345, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48460936345)
failed on proof head `c60881c1952118f82ba7c7045a9da42a61778871`.
The checked merge was `98c92c1b772fb5dbd195484cbd28286dcbf003e1`,
with parents `57f24704ded209067fedc2274e8fd002353759b1` and the proof head.
The event's older base remains separately recorded in the receipt.

## Compiler result and exact repairs

CoefficientCompact and PreglueBound are the two new clean owned Lake builds.
The eleven reused modules are not counted as fresh checks. EnergyComparison
has one hard error in its final symmetry application. PreglueEnergy has no hard
elaboration error, but twenty warning headers identify ten redundant tactic
sequencing sites, rejected by the unchanged warning gate. Strict fresh-root
checks and the exhaustive Audit were not reached.

| File | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| EnergyComparison.lean | `ae896b76e1145cc65a0cea6bf2cc0ca25b7117b16383b5f118cf92f187d4067b` | `e926fa4a6aff636d74ce2424aa7b1b92f5634aecf79a1dfde03235eeb07d6dc2` |
| PreglueEnergy.lean | `105b2ae271f97c85506e5df05e6a6c06d7a32c68afc7265fbb2d41af32d3f695` | `ae721fa0961b7a73c67b92f3d041e80fc5ed7989025f47926a7a5839f9a8649c` |

EnergyComparison changes only `heq.symm` to
`Filter.EventuallyEq.symm heq` in the final `ht.congr'` application.
This is the locked Mathlib symmetry lemma for the same eventual equality,
with the original orientation and theorem statement preserved.

PreglueEnergy replaces exactly ten diagnosed `<;>` tokens with `;`,
as the compiler recommends. All eight public/private theorem headers and all
other bytes are unchanged. Both patches have independent cross-review against
the authentic diagnostics; neither adds a premise nor suppresses a linter.

The producer helper changes only these two source pins. Its SHA256 is
`c791058b982a19bcb264ab963ce6e1b3cd183dc50b05b060fb7d9450e4ed20a6`.
Its executable logic, both workflows, shared controls, compiler configuration,
manifest and Audit remain unchanged. The repaired successor is compiler-pending.

## Complete original failure evidence

The nineteen files under `hosted-c608/` preserve the original archives, full
journal, readable projections, provider records and source-tree qualification.
Artifact `16361453630` has the following original identities:

| Item | Bytes | SHA256 |
|---|---:|---|
| Original ZIP | 82,982 | `53d1e3096f945a1b659f3d8b99c4377bf24d0466b862a6a613ff80e4e9d90136` |
| Inner tar | 72,587 | `c276ff5f16db929020f4c04dcdc3f27f3cb1ab740633a5069c126a3153060235` |
| Full journal | 152,951 | `1cbd6be11041eb504acb906c8626fb41a6b6d6fbf268d3f647a818ae80bebad6` |
| Failure receipt | 12,550 | `46ae7a104a18c3602210d9a7f0213191325bbe190158c30fb83414eb3a276849` |

Independent review verified both archive layers, the exact thirty-three
payloads plus one manifest, every payload hash, and the complete journal
against a fresh authenticated retrieval. All thirty captured source/control
files match both proof tree `612d16d63eb1dc34ac4b61a16c8086458b44ee9d`
and checked-merge tree `64af6a958cea5aab63cb31e03d5acc7f01ed6026`.
The saved Git tree hashes and parent-child links were independently reconstructed.

The journal and manifest authenticate restoration of the f440 checked-merge
cache key, with 3,074,027,358 bytes. The donor fallback was skipped. The run saved
3,074,791,228 bytes under its own checked-merge key. This is diagnostic cache
progress, not fresh-root or mathematical acceptance.

## Unchanged acceptance boundary

All twenty implementation roots plus Audit, ninety-one public heads and
eighteen complete definition bodies still require the existing fresh checks
and recursive standard-three-axiom audit. The original selected family,
correction states, weight, phase, frames, endpoints, boundary tracks and full
real neck tail are unchanged. The action remains Open with its original
statement, assumptions and five prerequisites. No blueprint, frozen geometry,
manuscript text or peer source is changed.
