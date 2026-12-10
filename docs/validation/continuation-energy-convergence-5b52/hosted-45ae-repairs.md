# Repairs after the exact 45ae hosted compiler check

## Genuine compiler result

The proof head was `45ae11b765636d9a172d288e7f1af855b33b1ab4` in scoped
run `48472141452`, attempt 1, job `148898758056`. The checked integration was
`0d337d7762b84639d30a1b8adafa355a01063e38`, with actual checked base
`6065574c66934524c0000a56478c4b00d0681364`. These are separate identities.

The owned incremental cache missed, so the job restored the authenticated
full donor checkpoint. Sixteen owned implementation modules have clean new
Lake build lines. Family has two hard errors and there are no Lean warnings.
The strict fresh-root checks and exhaustive Audit were not reached. The
failed run's complete original evidence and exact provider records are in
`hosted-45ae/`; neither the artifact nor the successful cache save is proof
acceptance.

## Exact mathematical and elaboration repair

At Family.lean lines 109 and 164, `hDiff.add hPreglue` has the intended sum
of the corrected-minus-preglued energy difference and the literal preglue
energy. The final `simpa only` did not unfold the local definition `centre`.
Consequently the two syntactically different presentations of the same
preglue integral remained in the result instead of cancelling.

Both final simplifiers now explicitly include `centre` and omit `add_comm`.
The positive preglue limit already has the required component-energy order.
The negative completion first rewrites only the target limit to the original
`u.toContinuation.energy + w.energy` order; its final simplifier then cancels
the identical integrals without a competing ordered commutativity rule. The
scalar identity used in both cases is exactly `(a - b) + b = a`.

Every theorem header, all inputs and all other proof-body bytes are unchanged.
The original family, state function, weight, threshold, phase, endpoint paths
and full region remain fixed. This is an elaboration repair, not a different
energy theorem or an additional premise.

| Owned file | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| `JainFirst/Unconditional/ContinuationEnergyConvergence/Family.lean` | `266735ba28d90deeb45853659396e66cbb003e31e217c43bf5cfdf800c8f17e0` | `fc4413873cf29e800aa3111e9c2b2d762b9c735687a93c53ec612a12b0c978e4` |
| `tools/lean/continuation_energy_convergence_evidence_5b52.py` | `c791058b982a19bcb264ab963ce6e1b3cd183dc50b05b060fb7d9450e4ed20a6` | `26acc2716377b710dec060523ec9688e52ac248d176e22935ba22ae8957520f9` |

The producer differs only at the Family source-pin literal. Audit, the
contribution manifest, the scoped workflow, compiler/configuration and the
common checking gates are unchanged. All 21 roots, 91 required public heads,
18 complete definition bodies and complete actual-origin/private/generated
recursive axiom checks remain required.

## Review and remaining acceptance boundary

The root authored the two-completion repair and the matching pin change. An
independent reviewer checked the exact diagnostic, original local definitions,
component-energy order and complete source diff. This source/API review is
separate from kernel checking; the repaired bytes still require a successful
complete fresh compiler packet and independent evidence/contract acceptance.

The original action stays Open with its unchanged statement, assumptions and
five prerequisites. No blueprint, layout, paper or peer source is modified by
this repair. The next scoped run must also record its actual integration base,
including later main changes rather than presenting this older checked base
as current-main compatibility evidence.
