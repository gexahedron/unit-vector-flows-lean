# Optional coherent-core audit: authored scope and manifest outline

Status: prepared source only. This is optional reviewable evidence for a possible separately mergeable core-library contribution. It is not a new acceptance-policy gate, has not been compiled, and changes no active plan, workflow, branch, receiver, mathematical action or status.

## Exact deliverables

| Item | Git blob | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| CoreAudit440d.lean candidate | 4be1cbfde0204b80fde00ea302c44fd39edf2c9b | 30731 | b5a0fcc747e743922ea940e52b8e9d84e3156fab45b4465137478d7153d6d0c6 |
| Complete source/inventory/check bindings | 49da40343efc40bf3a127c03f53474121472c1a5 | 51528 | a0be75debcfbffccee25dc1c9105895406e5908e379d61f16d3dc4c0b4030960 |
| Unchanged original full Audit | 20dfe99a2fbdd45e431d1664ce3b0eb8181d6ce7 | 39822 | b0b5aa3a672061d8df3b3f6784b0e82108a76af2187cfc06469ccbd3d0f51d41 |
| Unchanged original GenericAudit | 6c37e7ab1a67d2c11537a815942d6f988dd456f5 | 12961 | 6d249cd9e86e3a57076a62fc501cf83a7d2794104a00c589aa97fa8e673b3ba3 |

Intended new path: JainFirst/Unconditional/ContinuationCoherentCorrections/CoreAudit440d.lean.

Implementation inputs are the eleven exact coherent modules in source commit 534daa4cb0c2d53408b2973c7d3ee602b949f187, as bound by static-v7 blob 5668f52823fc26503b1f4c01aa962dfcf86aa4fd. The inventory preserves every source blob, SHA-256, byte count, current declaration source line and direct import. All eleven fetched source bodies matched that reviewed static map. The new candidate and inventory were fetched back byte-for-byte.

This audit was prepared by owner-filtering the existing full Audit, not by changing any implementation source. The original GenericAudit and full Audit remain untouched.

## Exact scope

| Implementation origin suffix | Required heads |
| --- | ---: |
| Continuity | 3 |
| Finite | 7 |
| Framed | 5 |
| FramedFinite | 16 |
| FramedFiniteContinuity | 2 |
| GaugeContinuity | 2 |
| Newton | 3 |
| OriginalContinuity | 2 |
| PhaseContinuity | 20 |
| PhaseFinite | 4 |
| RegionalContinuity | 4 |
| Total | 68 |

The required kinds are 42 theorems, 18 definitions, four inductives and four constructors. The 18 definitions are twelve def declarations and six abbrev declarations in the current sources; the kernel kind of both is checked as definition. The four structures are FiniteSliceCorrections, FramedSliceInverse, FiniteFramedCorrections and PhysicalPhaseGaugeNeighborhood, with their existing .mk constructors.

The 18 complete body contracts are exactly the retained full-Audit definition subset. They include both literal later-threshold restrictions, all framed source/section/derivative/inverse/region readouts, correctionAt, physicalPhaseExtension, physicalPhaseGauge, and the original phase-neighborhood inclusion/base-point/domain readers. No substitute mathematical contract was written.

The excluded original origins are Classes, CoherentFamily, EquationCarrier, Main, OriginalCarriers, OriginalFrameData, Paper and PaperFinite. In particular this candidate does not import or accept exists_paperCoherentCorrections or the full nineteen-origin producer.

## Checks retained without semantic alteration

The candidate directly public-imports and import-all imports exactly the eleven origins. Its owners, required heads, definition-body and structure-contract arrays are exact filtered subsets of the original arrays. Only the four count guards change from 19/101/32/5 to 11/68/18/4, and the guard's diagnostic names this scoped audit.

Everything from the original let kindOf declaration through the end of the checking program is byte-identical. Thus it retains:

- Exact actual-module ownership, export and kernel-kind checks for every required head.
- Duplicate and missing inventory rejection and rejection of any transitive coherent origin outside the exact eleven.
- Closed types for every actual-origin declaration.
- Complete closed bodies for all eighteen semantic definitions/abbreviations, with omission rejection.
- Inductive metadata checks and explicit constructor coverage for all four structure contracts.
- Complete printed types for every exported actual-origin declaration, including instances and generated projections.
- Recursive collectAxioms for every actual-origin declaration, including private/generated declarations; rejection of new originating axioms, unsafe declarations, partial declarations and recursive axioms outside propext, Classical.choice and Quot.sound.

Required/public/contract/structure/origin/axiom/total output record names are unchanged. A future log must therefore be bound to this exact CoreAudit440d source and its actual 11/68 total; it must never be presented as execution of the original full 19/101 Audit.

## Source checks actually performed

A comment/string-stripped lexical inventory of the eleven exact source bodies, tracking their namespace and section commands, found all 64 explicit non-instance declaration heads plus the four existing structure constructors. Its complete name/owner/kind set equals the 68 filtered full-Audit entries, with no missing or extra head. The inventory records their source syntax and line positions. All current direct coherent imports lie within the eleven selected origins.

The candidate's public/import-all import sets, all retained arrays, guard counts and unchanged checker tail were compared programmatically with the original source. Source hashes and complete round-trip Git blob bodies were checked. These are source checks, not elaborated declaration inventories. Actual generated/private counts, type/body expression fingerprints and axiom results can only be recorded after compilation.

I authored this candidate. Independent source review was requested separately from ci_monitor, with real producer diagnostics taking priority. No independent acceptance or Lean success is asserted by this authored note.

## Optional source-only manifest outline

The existing contribution README at blob 0ca2bfe35212d4e304a6d1e9c82843fc6f1e9afc states that a manifest names one existing action, implementation roots and exhaustive audit roots, and that the planner additionally includes every changed tracked Lean source. It explicitly distinguishes declared build scope from full mathematical-action acceptance.

A separate optional core-library PR could use a uniquely named ci/lean/contributions/continuation-coherent-core-440d.json with:

```json
{
  "action": "continuation-maps--breaking-coherent-corrections",
  "roots": [
    "JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.Finite",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.Framed",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.Newton",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite",
    "JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity"
  ],
  "audits": [
    "JainFirst.Unconditional.ContinuationCoherentCorrections.CoreAudit440d"
  ]
}
```

This outline reuses the existing coherent-corrections action identifier; it creates no new mathematical node. Its status/evidence description must remain source-only/core-library scope and leave the full producer action Open. It does not represent the missing eight implementation modules or their full producer audit as checked.

If used later, the normal planner must determine the real changed-root union on that PR's declared baseline. The outline requests eleven implementation roots and one new audit; it does not suppress other changed sources, force a synthetic root count, or bypass unavailable equation dependencies. Existing compiler/configuration/cache and evidence requirements remain unchanged. It is not installed in the current native-continuity contribution or validation branch.

The active 110-root native run and its nine-owned-root receiver remain frozen and unchanged. This preparation does not fetch, restore, reconstruct or publish #134's blocked original archive, and supplies no claim that the whole Jain conjecture or coherent producer is unconditional.
