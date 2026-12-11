# Independent final acceptance of the original proper-ray action

## Decision

**PASS — the complete original action `generic-topology--proper-ray` is eligible
for `proved`.** The mathematical and original-contract review in
`proper-ray-review.md` is now joined to fresh executable evidence for the exact
reviewed sources. The compiler-pending decision in that earlier source review
is superseded by this report. The theorem's statement, assumptions and existing
compact-path prerequisite remain unchanged.

This is acceptance of the existing implementation owned under
[issue #270](https://github.com/gexahedron/unit-vector-flows-lean/issues/270).
The present work contributes coordinated validation, evidence verification and
independent review. It does not claim authorship of the proper-ray construction.
Its accounting effect is exactly one fewer unfinished action and one more
proved action. Its analytic consumers retain their own convergence, inverse
and coverage obligations.

The machine-readable decision is `proper-ray-verification.json`. The adjacent
`verify_proper_ray.py` independently reopens the durable archived evidence,
verifies its hashes and inventories, and regenerates that decision. The script
does not replace this mathematical review.

## Exact source and executable provenance

| Item | Reviewed value |
| --- | --- |
| Proof/configuration/gate source | `87902d293203e075fdf8d377aa7db3c0acc51da7` |
| Separate workflow controller | `39d76f100ec036eaaa8bb1d3b7d9e0766e6cdb07` |
| Controller file | `.github/workflows/proper-ray-check-6309.yml` |
| Controller Git blob | `0919eebc6aa25ab21afb1d934c26639e6ab32da5` |
| GitHub run | [48751392686, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48751392686) |
| Job | `149867760961` |
| Artifact | `16504570173`, `proper-ray-6309-exact-source-evidence-1` |
| Archive size | 1,552,617 bytes |
| Archive SHA-256 | `5869e6cf1c1f69c70c628ff1ae655195eeba92183008c6233b80ed369c039dca` |
| Exact Lean | 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Compiler SHA-256 | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| Strict run directory | `1796980286623303204` |

The GitHub run metadata, job steps, artifact metadata and controller contents
were fetched independently from the repository API. The run and every job step
are completed with conclusion `success`; its
controller SHA matches the fetched workflow. The controller explicitly checks
out the proof snapshot above, creates the existing contribution's plan, obtains
the pinned package cache, and calls the unchanged standard command:

```text
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000
```

The controller is separate from the proof snapshot. Its HEAD is not presented
as the elaborated source commit. The controller neither changes the gate nor
weakens any audit. It checks the dependency lockfiles remain unchanged after
package/cache setup. The only task is the explicit seven-root contribution;
this evidence does not claim a fresh whole-project replay.

The archived source copy has **20 source/configuration files**. Every SHA-256
was independently compared three ways: archived bytes, `git show` at the pinned
proof commit, and the current working tree's corresponding file. These include
all proof/audit/helper sources, `lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`, the contribution manifest, and all three existing gate
drivers. All matched. The generated plan, run-local plan and summary plan are
identical and name the same seven roots and the proper-ray action.

The complete archive is retained as `proper-ray-evidence.zip` alongside this
report, so this decision does not depend on the remote artifact's retention
period. Run metadata and controller contents are retained in
`proper-ray-run-and-controller.json`; the API artifact metadata is retained in
`proper-ray-artifact.json`. Independently fetched job and artifact API results
are also retained in `proper-ray-remote-verification.json`; their job/run/source
identities and artifact digest match the archived packet.

## Fresh compilation and import linkage

The contribution owns six implementation modules, each freshly compiled in
dependency order, and the exhaustive audit:

1. `JainFirst.Topology.ProperRayArcBarrier`
2. `JainFirst.Topology.ProperRayLastHits`
3. `JainFirst.Topology.ProperRayFinitePrefixes`
4. `JainFirst.Topology.ProperRaySlabs`
5. `JainFirst.Topology.ProperRayClosedPasting`
6. `JainFirst.Topology.ProperRay`
7. `JainFirst.Topology.ProperRayAudit`

Every strict record has exit code zero, `status = passed`, stable source/import
inputs, the same compiler digest, and the actual compiler flags
`-DwarningAsError=true -j1 -M10000`. Every owned source digest matches the exact
source review. All **42 owned output companions** and all seven log digests
were rehashed against the archive. The six implementation logs are empty; the
audit log contains only its complete structured receipts, with SHA-256
`d3a0645928de7c0f866ec55661506577f35bcd0433e396faadc960c0923170ef`.

The unchanged gate creates a new project namespace, explicitly excludes every
owned module's cached output, and places that namespace first on Lean's import
path. It only borrows outputs for the four unchanged project helpers:

- `JainFirst.Analysis.NativeCurveLocalFullness`
- `JainFirst.Topology.CompactPathArcsBasic`
- `JainFirst.Topology.CompactPathArcsLocal`
- `JainFirst.Topology.CompactPathArcs`

The recursive source-import closure was recomputed and contains exactly these
four helpers plus the seven owned roots. All **52 borrowed helper output/hash/
trace files** were rehashed against the archived original helper outputs; none
belongs to an owned root. All **104 project import hash references** in the
strict receipts were checked against either those verified helpers or an
earlier fresh owned output. In particular, the audit imported the newly
compiled owned implementation artifacts with matching hashes. The verification
JSON retains the explicit fresh-output links.

The helper inputs are recorded as `dependency-progress-only` by the standard
gate; they are not relabelled as seven further fresh roots. The original
compact-path prerequisite was already `proved` on the pinned main snapshot,
with its prior acceptance evidence unchanged. Mathlib and toolchain artifact
hashes appear in the runtime's stable-import receipts. Their binaries are not
included in this deliberately scoped archive, so this local receipt verifier
does not claim to have rehashed those external files after the hosted run.
The controller uses the existing pinned dependencies and official cache, and
the exhaustive recursive axiom audit below checks the owned declarations'
actual transitive proof assumptions.

The standard summary deliberately says `strict-roots-passed-review-required`
and `acceptance = none`; the strict record says independent audit review is
required. This independent report supplies that review without changing the
gate's separation of compilation and acceptance.

## Complete executable audit

The audit source publicly imports and `import all`s all six owned origins.
It traverses the actual nonexport-filtered environment by each declaration's
origin module, including private and generated declarations. It checks the
public declarations separately in the exporting environment. The inventory
is not inferred from a textual name-prefix search.

The fresh raw transcript has exactly:

| Receipt | Count |
| --- | ---: |
| `PROPER_RAY_PUBLIC` | 67 |
| `PROPER_RAY_CONTRACT` | 18 |
| `PROPER_RAY_AXIOMS` | 117 |
| `PROPER_RAY_ORIGIN` | 6 |
| `PROPER_RAY_TOTAL` | 1 |

The 67 required public heads comprise **47 theorems, 18 definitions, one
inductive declaration and its constructor**. The transcript names match every
entry of the literal required inventory in the exact audit source, including
their origin and kernel kind. Every corresponding recursive-axiom receipt has
the same type fingerprint and confirms the declaration is actually exported.
All 18 definition bodies are printed in full and checked; every public type is
printed without truncation. The exact ray constructor and every required field
are included.

The 117 actual-origin declarations comprise **84 exported and 33 private**
declarations. The per-origin declarations/private counts are respectively
19/0, 6/2, 23/16, 20/7, 4/0 and 45/8 for LastHits, ArcBarrier, FinitePrefixes,
Slabs, ClosedPasting and ProperRay. These counts, and all required-kind totals,
were independently recomputed from the individual transcript entries and
checked against the origin summaries and final total.

Every one of the 117 recursively collected axiom sets is contained in exactly
the allowed set `propext`, `Classical.choice`, `Quot.sound`; the union is that
set. No `sorryAx`, additional project axiom, or hidden proof-bearing contract
assumption is accepted. The exact source also checks the fourteen literal
axiom-guard heads, so their successful strict execution is bound to the same
compiled roots. The total reports 18 expanded definitions and zero unexpanded
instance-proof contract bodies.

## Original contract, unchanged witnesses and mathematical acceptance

The independently inspected public theorem's complete elaborated type is:

```lean
∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y],
  JainFirst.Topology.ProperRay.LocallyReal Y →
  ∀ c : JainFirst.Topology.ProperRay.HalfRay → Y,
    Continuous c →
    JainFirst.Topology.ProperRay.EscapesCompacts c →
    Nonempty (JainFirst.Topology.ProperRay.ExactProperRay c)
```

The recorded elaborated type fingerprint is `1783774367`; the fully printed
`ExactProperRay.mk` constructor has fingerprint `1904890528`. Full printed types
are retained in the verification JSON and the raw transcript. Their meanings
were read directly, rather than accepted from fingerprints alone.

The local-real predicate uses an open real coordinate in the original target
topology. It is the original action's hypothesis. `EscapesCompacts` refers to
every compact subset of that same target; the half-line retains its original
subspace topology. There is no new connectedness, second-countability,
compactification, eventual old-curve injection, or pre-existing proper ray
assumption.

The one constructed `ExactProperRay c` contains the same continuous injective
proper `gamma`, its open embedding on the positive half-line, original times
`t_n` with unit gaps, **equality of every strict tail in both directions**, and
a pointwise original-time selector `theta`. The selector equals `t_n` at new
integer parameters and lies in the literal additive interval **`[t_n,t_n+1]`**
on the nth open new unit interval. This is not weakened to the interval ending
at `t_(n+1)`. It is bounded on bounded new prefixes, tends to infinity, and has
the original arbitrary-sequence divergence equivalence. No continuity of the
selector is asserted or used.

The proof reviewed in `proper-ray-review.md` constructs last visits in compact
fibres, chooses compact arcs in those additive old windows, proves their
separation using the original real charts and compact escape, and pastes them
on a locally finite closed cover. Closedness of the pasted injective ray proves
properness. A connected-tail open/closed barrier gives the reverse strict-tail
inclusion. The pointwise reader is then selected in the same arc's old window;
its upper and lower bounds prove all readback conclusions. These arguments
prove the original conclusion with a single shared witness and do not assume
the desired collar compactification or any unfinished analytic result.

The exact action's only prerequisite is `generic-topology--compact-path-arcs`,
already proved at the pinned source. Its statement, assumptions and prerequisite
list were compared to the current blueprint and are unchanged. Accordingly,
there is no uncharged adapter, replacement action, strengthened premise or
weakened conclusion to add before this one action is marked proved.

## Accounting boundary

This acceptance changes one status from Open to Proved. It is separate from
the seven same-witness homotopy deductions in this session and from the other
agent's pending simplification batch. It does not count unrelated source
helpers as additional closed obligations, and it does not mark the original
analytic collar applications proved. The acceptance holds for the exact
source hashes in `proper-ray-verification.json`; changed proof or audit sources
would require corresponding fresh evidence and review.
