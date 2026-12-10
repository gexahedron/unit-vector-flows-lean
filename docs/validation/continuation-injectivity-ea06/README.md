# Continuation gluing injectivity — ea06

## Original task and ownership

Claim [#200](https://github.com/gexahedron/unit-vector-flows-lean/issues/200)
owns exactly `continuation-maps--breaking-injectivity` from source main
`3743428f6731f92240cbec759b8eb67904d9543e`.

For each fixed originally allowed breaking and the same original coherent
correction family, the task is to find a later neck threshold such that two
equal literal recovered continuation maps have equal neck lengths. The original
datum, positive weight, reference phase, moving frames, state family, full
endpoints and branes are retained. The threshold may increase.

The recorded original prerequisites remain coherent corrections, the physical
phase slice, smooth recovery, and physical jets. Their other owners retain
their claims. This contribution does not construct an unproved correction
family or replace the original physical phase with another test.

## Proof under development

1. Use the original exponential weighted correction bound and the already
   defined fixed compact feature readout to control displacement uniformly
   on the entire strip.
2. On each autonomous exterior, identify the preglue with the original
   component at its exact signed neck shift.
3. Use finite-window translation separation of the nonstationary component
   to show that equal recovered maps have arbitrarily close necks.
4. Prove uniqueness of the small shift for the same normalized physical
   reference phase, and combine it with the original phase-zero clause.
5. Apply the result to the original compact and moving families and audit
   the complete original implication.

The negative and positive exteriors are treated with their original signs.
Only a per-breaking threshold is required; no new finiteness hypothesis or
uniformity over unrestricted parameters is introduced.

## Status

Research checkpoint. The original action is **Open**. Source code is not proof
acceptance. This file will be updated with exact successful and failed roots,
strict receipts, complete origin/axiom audit, and independent source/evidence
reviews. No blueprint field or frozen layout is changed by this checkpoint.

Local compilation uses the pinned Lean 4.36 runtime, read-only verified donor
artifacts, private outputs, and the repository's unchanged strict checker.
Donor hashes establish input compatibility; acceptance additionally requires
the original producer provenance and fresh owned-root/evidence review.

The workspace source checkout is isolated. Missing unrelated historical
archive entries are retained in the Git index and are not deleted or changed.
All Lean source files at the inspected base are present.

## Peer references

- Phase slice: PR #143; source pin
  `25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae`.
- Coherent corrections: PR #193; source pin
  `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.
- Original contract and paper review:
  `independent-original-contract-review.md`.

These are read-only references. No peer proof sources or unaccepted integration
ancestry are imported into the contribution by this checkpoint.
