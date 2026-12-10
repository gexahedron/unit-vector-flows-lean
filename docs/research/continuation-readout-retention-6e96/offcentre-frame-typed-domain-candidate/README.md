# Off-centre readout: explicit domain elaboration revision

Status: **UNCOMPILED source candidate; independent delta review pending.**

This separate candidate retains the mathematics and every public theorem statement of the frozen [off-centre package at 3a5e9a2918f6a3e843395e18f7a206e8e9f8328b](https://github.com/gexahedron/unit-vector-flows-lean/tree/3a5e9a2918f6a3e843395e18f7a206e8e9f8328b/docs/research/continuation-readout-retention-6e96/offcentre-frame-candidate). The original source and author records remain unchanged.

## Bounded reason for the revision

Independent reviewer evidence_review identified an elaboration-risk pattern in the two proofs of local smoothness, hΦ₀ and hΦ₁: inline MapsTo lambdas projected components of a domain hypothesis inside a ContDiffOn.comp call that was itself an argument of clm_comp. A structurally identical pattern produced an actual unresolved-domain projection error in the earlier RegionalReadoutJets hosted run. That historical diagnostic is a reason to avoid the pattern here; **no compiler was run on this off-centre source and no failure of this source is claimed to have been reproduced**.

The revision names four facts with explicit domains:

- hPreOn and hOrdOn state ContDiffOn on the original Ω.
- hPreRange maps the first projection from Ω into the original U₀.
- hOrdRange maps the original ordinary feature/fibre projection from Ω into the original coefficient domain, using the existing hProduct.

The two compositions use these named facts. Their mathematical proofs are unchanged: membership in Ω supplies the same two product projections, and the same hProduct supplies the ordinary domain.

## Exact change boundary

Only one local proof block in NativeContinuationPreglueOrdinaryOffCentreReadout.lean changes. The replacement adds twelve lines. The rest of that file is byte-identical; the entire NativeContinuationPreglueOrdinaryOffCentreActual.lean companion is byte-identical. The full five public theorem headers are byte-identical, both public definition bodies are unchanged, and no import, section parameter, hypothesis, compact carrier, radius, bound, decay rate, selected witness or frame changes.

The original same-Q recovery and original C.tube.radius conclusions are retained. This revision proves no additional residual-aware covariance, Hamiltonian identification, global trace statement, weighted translation isometry or completed inverse. All mathematical scope qualifications and dependency identities in the original REVIEW.md and PROVENANCE.json still apply.

## Source identities

- NativeContinuationPreglueOrdinaryOffCentreReadout.lean: SHA256 `fdd9925c59f544d068f67b7d9e4bea23a48fd8a6661b98ede5733f30a6169a45`, 354 lines, 20,622 bytes.
- NativeContinuationPreglueOrdinaryOffCentreActual.lean: SHA256 `33bcd067c033f7de3e71d1a9ad4b0a1d89d86af306feecddf296327e6df97b65`, unchanged from the frozen package.

No production source, workflow, contribution manifest, compiled artifact or audit is modified. Source review and this typing precaution do not establish compiler acceptance.
