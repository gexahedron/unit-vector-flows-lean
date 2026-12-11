# Independent compatibility review for the remaining five reductions

Reviewer: `proof_reduction`.

Previously reviewed integration parent:
`b5cb59147d861ab9f8d6bf99dbfcee63080e464b`.
Current integration parent:
`87902d293203e075fdf8d377aa7db3c0acc51da7`.

**Decision: the existing donor-source arguments remain compatible with the
current parent. Proceed with only the five reductions that remain active.**
The other five reductions have already been adopted by main. Their removal
and all intervening endpoint proof contributions must be preserved and must
not be counted as new changes of this final migration.

This review compares Git objects and complete mathematical records. It
does not assert a new Lean build, repeat the endpoint contributions' proof
acceptance, or certify an as-yet unapplied final migration. I made no change
to the existing `proof-reduction-0afad` evidence.

## 1. Complete source compatibility

I independently compared the entire `JainFirst` Lean source trees at the
two integration parents using Git blob identities:

| Source-tree quantity | Result |
| --- | ---: |
| Existing Lean files at `b5cb5914` | 11,248 |
| Lean files at `87902d29` | 11,258 |
| Added Lean files | 10 |
| Modified existing Lean files | 0 |
| Removed Lean files | 0 |

Thus every existing donor file and every existing project import in the
previously reviewed 4,493-file and expanded 4,883-file cones has identical
source bytes. This check is stronger than checking only the direct donor
files. No accepted theorem used by the proposed continuity or coverage
deductions has acquired a changed body, hypothesis or import.

The Lean toolchain, lake manifest and lakefile are unchanged. The checked
builder, template, router, geometry code and original Lean CI/gate sources
are also unchanged. In particular, compatibility is not obtained by
weakening an acceptance gate or changing a dependency pin.

The ten additions, all of which must remain in the final tree, are:

| Peer contribution | Added files under `JainFirst/Pairwise/` |
| --- | --- |
| Original cylindrical endpoint directions, PR #302 | `NativeCylindricalOriginalSpectralEnds.lean`; `NativeCylindricalOriginalDirectionalFredholm.lean`; `NativeSelectedCylindricalOriginalDirectional.lean`; `NativeSelectedCylindricalDirectionalWitness.lean`; `NativeCylindricalOriginalDirectionalAudit.lean` |
| Compact autonomous endpoint regularity, PR #304 | `NativeCompactAutonomousEndpointOnto.lean`; `NativeCompactAutonomousEndpointOntoAudit.lean` |
| Selected moving endpoint directions, PR #307 | `NativeSelectedMovingEndpointBranes.lean`; `NativeSelectedMovingEndpointDirectional.lean`; `NativeSelectedMovingEndpointAudit.lean` |

Preserve their three `ci/lean/contributions/continuation-*-20261211-6e96.json`
manifests and the corresponding validation directories:

- `docs/validation/continuation-original-cylindrical-directional-6e96`;
- `docs/validation/continuation-compact-autonomous-onto-6e96`;
- `docs/validation/continuation-moving-endpoint-directional-6e96`.

These are accepted supporting results for
`continuation-maps--breaking-sliced-inverse`. They do not close that whole
action. Each endpoint contribution leaves the milestone records unchanged;
the full spliced continuation inverse remains Open on current main and must
remain Open after the final five reductions. No overall PR-workflow success
is inferred from the scoped acceptance recorded by those contributions.

## 2. Current-main accounting and the reductions already adopted

I independently counted the current-parent milestones and dependencies:

| State | Active actions | Proved | Open | Conditional | Arrows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previously reviewed parent `b5cb5914` | 670 | 608 | 61 | 1 | 1,624 |
| Current parent `87902d29` | 665 | 608 | 57 | 0 | 1,618 |
| Intended remaining-five result | 660 | 608 | 52 | 0 | To be checked by the new migration |

The exact five actions already removed on main are:

- `continuation-maps--breaking-phase-normalization`;
- `continuation-maps--index-zero-single-level`;
- `continuation-maps--index-one-level-control`;
- `continuation-homotopies--end-breaking-slice-closeness`;
- `pair-square--local-height-curvature`.

There are no newly added actions or status promotions in this comparison.
The adopted manuscript and first five proof reductions arrived through
PRs #303 and #306. Those removals are part of the current baseline, not
five additional removals to apply again.

The five still-active candidates are exactly:

- `continuation-homotopies--composition-native-continuity`;
- `continuation-homotopies--end-breaking-native-continuity`;
- `continuation-homotopies--composition-coverage`;
- `continuation-homotopies--end-breaking-coverage`;
- `continuation-maps--breaking-coverage`.

All five are Open on this current parent. The final patch therefore removes
five further Open actions, 57 to 52, with the Proved count fixed at 608.
The entire session's ten reviewed reductions must be reported separately
from this final patch's five remaining reductions and from PR #256's earlier
independent proof promotion.

## 3. Preserve the current mathematical records

Between the two integration parents, seven surviving milestone records
change, exclusively in `needs` and `evidence`:

- `continuation-homotopies--end-breaking-preglue-closeness`;
- `continuation-homotopies--parameter-convergence-topology`;
- `continuation-homotopies--composition-preglue`;
- `continuation-maps--breaking-coverage`;
- `continuation-maps--index-one-broken-convergence`;
- `continuation-maps--breaking-sliced-inverse`;
- `target`.

For all 665 surviving actions, every other field equals the previously
reviewed parent's field, including statements, assumptions, statuses,
witnesses, file lists and conditional interfaces. The final migration must
start from these current records, preserving the already adopted evidence
and prerequisite substitutions rather than replacing them with an older
snapshot.

I also checked that all five PR #256 records remain exactly equal to their
accepted `b5cb5914` values:

- `continuation-analysis--parameter-fredholm`;
- `continuation-analysis--parameter-sections`;
- `continuation-homotopies--bubble-negative-index`;
- `continuation-homotopies--parameter-bubble-extraction`;
- `continuation-homotopies--parameter-ordered-levels`.

Their actual dependency direction and retained homotopy-section witnesses
must remain as adopted. In particular, the proved local Fredholm
construction remains a prerequisite of the still-Open section action.

## 4. The inherited K phase clauses must move one more time

This is the material preservation point introduced by the intervening
five-action reduction. The original Conditional phase-normalization row is
already absent. Its two complete hypotheses now occur in the **evidence of
the still-active `continuation-maps--breaking-coverage` row**.

I compared them against the two original `conditionalOn` hypotheses at
`b5cb5914`. Each complete string occurs exactly once in the current coverage
evidence. The first preserves the original family, full-fibre readout,
weighted gauges, native/C1 certificate and one fixed normalized physical
phase with its original inverse chart. The second preserves the same
sequence, signed centres, unchanged autonomous representative, original
smooth readings and undischarged total-energy duty.

When retiring coverage now, forward both complete current strings verbatim
to `cylindrical-comparison--identify-end-complexes`, along with the entire
original K coverage assumptions. Their original producers must remain in
the prerequisite closure. A search for `conditionalOn` fields only among
the five remaining retired rows would miss these inherited hypotheses and
is insufficient.

The already transferred H phase-normalization scope remains at
`end-breaking-preglue-closeness`, and the already transferred local
physical-jet/full-signed-class premise remains at `target`. Do not remove,
replace or count those transfers again. The two H coverage assumptions
must still be forwarded when those coverage rows are retired.

## 5. Final acceptance conditions

The remaining-five migration should verify the following against
`87902d293203e075fdf8d377aa7db3c0acc51da7`:

- exactly the five currently active candidates are removed, with no new
  action or proof-status promotion;
- every surviving statement, assumption, status, witness and source list
  is preserved, and prerequisite ancestry changes only by deleting those
  five direct applications;
- all current inherited hypotheses survive their further transfer, with
  the two complete K phase strings explicitly checked;
- the common natural readout is selected only at the two still-Open
  existential uniform-frame producers, before their correction families;
- all ten peer-added Lean files, their manifests and validation evidence
  retain their current-parent bytes;
- the previously adopted evidence directory and archives are unchanged;
- the current surviving node positions and existing layout are preserved,
  with final graph/render and manuscript-reference receipts checked
  separately from this compatibility review.

No new mathematical gap arises from the intervening peer changes. The
continuity and coverage arguments still consume their original unresolved
analytic, class, index and topology producers, and this review grants no
formalization credit for those producers.
