# Repairs after the 46ff hosted compiler check

The action remains **Open**. This is a source-repair and diagnostic checkpoint,
not a compiler, axiom-audit or mathematical acceptance.

## Actual checked source and outcome

Run [48445203296](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48445203296),
attempt 1, job 148807019127, checked the genuine PR integration
`eaf8d28512fe7c14037e96d444a7a0818b29e6ca`: proof head
`46ff71cfee10baf1591749286c8bd873a9008572` over actual checked base
`30dfdad5fc88cc08436c3f1e4a98f24134aad287`. The event's older base
`a288d3696904c763b280d842895a7d1d955650ad` is recorded separately.

The source-check step ran from 01:20:45 to 01:25:17 UTC on 10 December 2026.
Lake built EnergyQuadratic and SpliceIntegral cleanly. It reported six error
headers across CompactImage, Preglue, CoefficientCompact and VelocityL2.
Readout produced a style warning, which the unchanged warning policy rejected.
The strict fresh-root and exhaustive Audit stages were not reached.
No later consumer theorem is claimed to have compiled.

The complete connector-returned log and exact provenance are tracked in
`hosted-46ff/job.log` and `hosted-46ff/receipt.json`.
The failed hosted artifact is 16355249061, with its original ZIP and inner
archive identities preserved in the receipt. The archived log is durable in
Git; an independently accepted binary evidence archive is still outstanding.

The compatible owned cache restored 3,069,540,124 bytes from the earlier cb8
checked-merge key. After publishing failed diagnostics, the job saved progress
under its own eaf8d285 checked-merge key and completed at 01:26:10 UTC.
That cache remains progress only; every declared root still needs fresh checks.

## Reviewed repairs

| Module | Exact source repair | Review |
| --- | --- | --- |
| CompactImage | Expand `Function.comp_def` in the final dense-image simplification, matching the compiler's explicit composition goal. | Root authored; coordination independently reviewed. |
| Readout | Replace `letI : CompleteSpace F` by `let : CompleteSpace F`, exactly as the Prop-instance style warning recommends. | Root authored; coordination independently reviewed. |
| VelocityL2 | Prove the real-valued velocity-error square is nonnegative, then use that typed proof in `abs_of_nonneg`. | Root authored; target reviewer independently reviewed. |
| Preglue | Put the ambient derivative in explicit composition form; give the compact bilinear coefficient bound its exact codomain and function. | Target reviewer authored; root independently reviewed. |
| CoefficientCompact | Give the compact bilinear bound its exact codomain/function, and the adjacent uniform-continuity invocation the same explicit function. | Coordination authored; root independently reviewed. |
| PreglueBound | Rewrite through an explicitly typed ambient longitudinal derivative equality, as in the previously compiler-motivated EnergyQuadratic fix. | Coordination authored; target reviewer and root independently reviewed. |

PreglueBound was **blocked by CoefficientCompact**, rather than diagnosed as a
failing root in this run. Its narrow adapter was identified in a separate
read-only pass as the identical derivative-wrapper pattern that had failed
in the earlier EnergyQuadratic compiler log.

The pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
`IsCompact.exists_bound_of_continuousOn` interface provides the named `E`
and `f` arguments used by the two coefficient-bound repairs.
The derivatives, coefficient functions, original norms and physical maps are
unchanged. No assumption, theorem head, selected family, endpoint, phase,
weight, state or neck-tail quantifier is changed.

The evidence helper changes exactly the six corresponding source hashes.
The 20 implementation roots plus Audit, 91 required public heads, 18 complete
contract-body dumps, actual-origin/private/generated recursive axiom audit,
compiler locks and common build gates remain unchanged. No linter is disabled.

## Paper and parallel work

Latest-main manuscript blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`
is identical to the already reviewed paper. No manuscript correction is
asserted. The physical-equation action remains with its existing owner.

The independent publication-tool checkpoint
`0a1338eb08f713c6e60bf75d4097c70a2077fca4` is on the separate
`codex/continuation-energy-tooling-check-20261210-5b52` branch. It has
no enabled receiver request and makes no Lean acceptance claim. It does not
move this proof branch or apply blueprint metadata.

All peer work and the active blueprint are preserved. Only after complete
compiler evidence, an independent original-contract acceptance and durable
original evidence may the reviewed target-only Conditional reduction be applied.
