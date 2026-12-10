# Independent final candidate scope review

## Decision and exact scope

**Diff-scope review: pass. Mathematical acceptance: pending.** This report
does not authorize a merge, change a blueprint status, or establish that a
candidate theorem has compiled.

The coordination reviewer independently fetched the GitHub comparison from
baseline `a288d3696904c763b280d842895a7d1d955650ad` to candidate
`e58a7372ba8207f6a18b2e17bbdec17e9fa917b8`. The merge base is exactly the
stated baseline. The candidate has three additional commits and no divergence.
The checked comparison is [available on GitHub](https://github.com/gexahedron/unit-vector-flows-lean/compare/a288d3696904c763b280d842895a7d1d955650ad...e58a7372ba8207f6a18b2e17bbdec17e9fa917b8).

The review concerns [claim #194](https://github.com/gexahedron/unit-vector-flows-lean/issues/194)
and [PR #195](https://github.com/gexahedron/unit-vector-flows-lean/pull/195),
action `continuation-maps--breaking-energy-convergence`.

## Changed paths

The committed comparison contains **41 added files, zero modified files,
and zero deleted files**:

| Scope | Files | Finding |
| --- | ---: | --- |
| `JainFirst/Unconditional/ContinuationEnergyConvergence/` | 20 | Nineteen implementation modules and one exhaustive audit |
| `ci/lean/contributions/continuation-energy-convergence-20261209-5b52.json` | 1 | Uniquely named action manifest |
| `.github/workflows/continuation-energy-convergence-check-5b52.yml` | 1 | Uniquely scoped candidate workflow |
| `tools/lean/continuation_energy_convergence_evidence_5b52.py` | 1 | Uniquely scoped evidence helper |
| `docs/validation/continuation-energy-convergence-5b52/` | 18 | Contract, review, and explicitly unsuccessful local diagnostics |

No peer implementation, existing common build gate, shared lock/configuration
file, manuscript file, or blueprint file is changed. In particular,
`tools/lean/ci.py`, `tools/lean/lean_gate.py`, `.github/workflows/lean-ci.yml`,
`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` are untouched.
All frozen blueprint positions and statuses are untouched.

The actual committed Git blob hashes were compared with local bytes. Every
live implementation module, the audit, contribution manifest, helper and
workflow matched the candidate commit. The only already committed local file
with subsequent edits was the local-diagnostic README; thirteen additional
local diagnostic files had also been prepared for the publisher's next receipt
commit. Those later diagnostic additions are outside the commit reviewed here
and do not alter any live proof source.

## Manifest and audit coverage

The manifest contains exactly these nineteen implementation roots:

`CoefficientCompact`, `CompactImage`, `Curvature`, `DensityComparison`,
`EnergyComparison`, `EnergyQuadratic`, `Family`, `FamilyContract`,
`FramedEnergyComparison`, `NeckLimit`, `Paper`, `Preglue`, `PreglueBound`,
`PreglueEnergy`, `Readout`, `RetainedFamilies`, `SpliceIntegral`, `VelocityL2`,
and `WeightedL2`.

Its sole audit root is `Audit`. All names have prefix
`JainFirst.Unconditional.ContinuationEnergyConvergence.`. The sets of actual
live Lean files and declared implementation/audit roots are equal: **no live
source is missing from the manifest and no manifest root lacks a source**.
The audit's actual-origin owner list is exactly the set of nineteen
implementation roots. Archived failed-attempt `.lean` snapshots under the
diagnostic directory are not live implementation modules.

## Preservation of the original claim

The baseline action statement, assumptions and entire `needs` array are
unchanged. Its five predecessors remain:

- `continuation-maps--breaking-finite-energy`
- `continuation-maps--breaking-physical-jets`
- `capped-weights--continuation-coherent-class-addition`
- `continuation-energy-identity`
- `continuation-energy-identity--end-limits`

The candidate's `PaperEnergyConvergence` and `paperEnergyConvergence` cover
all nine original paper constructors. Their retained compact and moving
predicates quantify over every original allowed matched pair and both breaking
signs; the selected moving constructor retains its original direction. The
negative and positive family contracts retain the supplied original threshold,
state function, frame family, phase, complete coordinate region, exponential
correction estimate, physical recovery, equation and finite-energy witnesses.
The conclusions are limits on the complete real neck tail, not limits along
one selected subsequence. Properness, finite dimensionality and inclusion
isometry used by intermediate analytic lemmas are discharged for the actual
paper targets and are not added as premises of the paper theorem.

The proof candidate compares the original physical solution with the original
off-shell preglue through its tame quadratic density. It does not assume the
desired corrected-energy limit or apply Lagrangian area evaluation to the
enlarged moving coefficient label. No manuscript counterexample or required
manuscript correction was found in the mathematical cross-reviews.

## Evidence boundary

The committed README and independent-review checkpoint accurately describe
these as proof candidates. Failed local runs and empty SIGKILL logs are
diagnostics, not successful checks. The action remains **Open**. Acceptance
requires successful fresh checks of all nineteen implementation roots and
the audit, inspection of the full actual-origin/type/recursive-axiom evidence,
and review of that exact successful source revision. Neither this scope pass
nor the reused dependency cache supplies that evidence.

This scope review was performed by the coordination agent separately from
the publishing agent. The reviewer authored the quadratic-comparison portion;
its mathematical contents were independently cross-reviewed by the preglue
author. The scope and inventory findings above are based on the committed
comparison and exact blob checks, not on either author's compilation claims.

## Subsequent unused-binder amendment

The publisher authorized exactly two unused-binder renamings before the next
source pin: `hz` to `_hz` in the final congruence of
`tameDensity_continuousOn`, and `hη` to `_hη` in
`integral_quadratic_difference_bound`. Both binders have no uses in their
scopes. Reversing precisely these two identifier changes reproduces the
candidate's original file SHA-256 values exactly. Thus the propositions and
source proof terms are identical modulo bound-variable names; no assumption,
conclusion, tactic, proof expression, import, or declaration was added or
removed. This source comparison is not a successful kernel-check receipt.

| File | Candidate SHA-256 | Amended SHA-256 |
| --- | --- | --- |
| `EnergyQuadratic.lean` | `bdfe724261cb42f0772674b5c20b8b5ef91bc73bb5b20437d45b83d6bef22993` | `60a98897325829b5eeeabbeb736034c6c4e3b1e0020db60c66701086a1e2edd0` |
| `DensityComparison.lean` | `c0fcfa5569c631d5f0d90a7b4353282f8f18dd0fb9e1897879da4cb7cabc2182` | `0db3fdd707b90e32af632d6be11811c1ace2eac3b35908805174cd3ed3f33d59` |
