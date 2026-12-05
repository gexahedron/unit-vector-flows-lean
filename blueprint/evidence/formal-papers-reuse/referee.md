# Independent referee: PaperLib transition reuse and frontier ranking

5 December 2026. Referee: `/root/reuse_referee`.

## Verdict and scope

**ESTABLISHED by independent mathematical and source review:** the two transition drafts state the correct source domains and source-equivalence cocycles. Their proofs preserve the supplied charts and representatives and allow distinct coordinate/kernel types. I found no mathematical must-fix issue in either Lean draft.

**CORRECTIONS applied in the canonical assessment:** do not make a globally bounded isomorphism of the native weighted source completions a prerequisite of the chosen base-operator transfer route. The existing dense-core transfer theorem deliberately avoids that requirement. The coordinator applied this correction and the neck/gauge hypothesis qualifications in `blueprint/evidence/formal-papers-reuse.md`; the original frontier agent report is preserved verbatim as provenance.

**Verification boundary:** this referee did not run Lean or build dependencies. I inspected the final audit source and its emitted inventory: 15 originating declarations, including three private/generated declarations, and all 12 required public theorem heads, with only `propext`, `Classical.choice`, and `Quot.sound` in the reported recursive axiom sets. The strict builds are the coordinator's checks, recorded separately in the verification receipt.

**GAP:** the contribution does not establish a collar, coverage, native physical correction, or compactification, and justifies no blueprint status promotion.

Only this report and, at the coordinator's subsequent request, the finite-check script/result in the same assigned referee directory were written. No Lean source, blueprint data, Git state, or upstream checkout was changed by the referee. The read-only upstream `git rev-parse HEAD` returned `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`.

Final reviewed source SHA-256 values and original frontier-report snapshot:

| File | SHA-256 |
| --- | --- |
| `JainFirst/Imports/PaperLib/TransitionCocycle.lean` | `900cd3eced0f75d27e93ba36431326975640d734795e34bd33938c1f81a75c3e` |
| `JainFirst/Analysis/RegularQuotientTransitionCocycle.lean` | `edd610bdb0b53dcf5bf7719bb78ad2757eefc401391adc2f0e335a35df68d5e3` |
| `research/agents/formal_papers_reuse/frontier/report.md` | `3e8a83c05489f6a649efd834ad9a2d033015712681b3eca0c922b60f7353be26` |

## Transition mathematics

Write `Sᵢ = eᵢ.source`, `Tᵢ = eᵢ.target`, and put `x = e₁.symm y`. By the definition of partial-equivalence composition, membership in the composite source says

1. `y ∈ T₁` and `x ∈ S₂`;
2. `e₂ x ∈ T₂` and `e₂.symm (e₂ x) ∈ S₃`.

On `S₂`, the second chart's inverse law gives `e₂.symm (e₂ x) = x`, and `e₂ x ∈ T₂` is automatic. Thus the source is exactly

```text
{y | y ∈ T₁ and e₁.symm y ∈ S₃ and e₁.symm y ∈ S₂}.
```

This is the formula in `TransitionCocycle.lean:28–41`, and equivalently the image under `e₁` of the genuine triple source overlap. On this set the composite value is `e₃ (e₂.symm (e₂ x)) = e₃ x`. No inverse cancellation has been used outside the middle chart's source.

The upstream proof at `PaperLib/Logic/Equiv/PartialEquiv.lean:79–137` has the same five statements and proof steps. The draft's names are project-local names for those declarations. The open-partial-homeomorphism wrappers match `PaperLib/Topology/Homeomorph/OpenPartialHomeomorph/Gluing.lean:166–246`, with the draft selecting the explicit `restrOpen` image version.

### Source equivalence, restriction, and total equality

Mathlib's actual definition at `.lake/packages/mathlib/Mathlib/Logic/Equiv/PartialEquiv.lean:681` is

```lean
e.source = e'.source ∧ e.source.EqOn e e'
```

It requires equal domains, not merely agreement on their intersection. The draft uses this stronger, correct `≈` relation throughout its cocycle statements. It does not assert equality of the total forward/inverse function extensions.

The record equality in `partialEquiv_transition_restr_image` is also correct. Both sides restrict the *same* direct transition, so their total forward and inverse functions are literally unchanged. Only the source sets must be compared. Inside `T₁`, the image `e₁ '' (S₁ ∩ S₂)` and the preimage `e₁.symm ⁻¹' S₂` coincide. This is exactly the source calculation in lines 43–51.

For open partial homeomorphisms the image `e₁ '' (S₁ ∩ S₂)` is open, by continuity and openness on the valid chart domain. The unrestricted preimage under the total extension of `e₁.symm` need not be open. The use of `restrOpen` with the image, at lines 93–98, avoids requiring that unjustified global continuity or openness.

The overlap premise `S₁ ∩ S₃ ⊆ S₂` removes the source restriction. It is also necessary for the unrestricted `≈` assertion: given `x ∈ S₁ ∩ S₃`, take `y = e₁ x`. This is in the direct transition source; equality of source sets then forces `e₁.symm y = x ∈ S₂`. Thus the draft's wording that cancellation requires coverage of the outer overlap is justified.

There is a simple independent counterexample to replacing `≈` by total equality, even with this inclusion. On the discrete set `{0,1}`, let `e₁=e₃` have source/target `{0}` and total forward/inverse maps equal to the identity. Let `e₂` have the same source/target and total forward/inverse maps constantly zero. These are valid partial equivalences, and open partial homeomorphisms for the discrete topology. Both transition sources are `{0}` and the overlap inclusion holds, but the composite's total value at `1` is `0`, whereas the direct transition's value is `1`.

### Empty charts and distinct types

The generic lemmas require supplied partial equivalences, with no nonemptiness assumption on their sources or overlaps. Empty sources make the relevant source equivalences vacuous; the source formula still detects an empty middle overlap even when the direct transition has nonempty source. Upstream's separate real-line counterexample at `Gluing.lean:254–268` has this same domain-loss mechanism with an interval chart.

There is no claim that a partial equivalence exists between an empty and a nonempty carrier: its total forward and inverse functions already rule that out. All-empty carriers are allowed. A `RegularQuotientCoordinates` record has a nonempty source because of `centre_mem`, but different selected charts can still have empty pairwise or triple overlaps.

The generic parameter types `A B C D` are independent. In the native adapter they instantiate to `Q`, `D₁.ker`, `D₂.ker`, and `D₃.ker`. Its variables allow independent `Xᵢ`, `Yᵢ`, `Dᵢ`, centres, and predicates `Rᵢ`. No kernel equality, transport, common dimension, equality of centres, or reselected quotient carrier is silently assumed.

### Same representatives

The decisive original fields are `RegularRepresentedQuotient.lean:26–36`: `chart : OpenPartialHomeomorph Q D.ker`, the supplied `rep`, and `rep_spec` on `chart.target`.

In the final `RegularQuotientTransitionCocycle.lean:59–68`, `hk.1` is precisely membership in `S.chart.target`, and `hk.2` is membership of `q = S.chart.symm k` in `T.chart.source`. The explicit intermediate `hT` records exactly that latter membership and does not change any witness. Therefore:

- `S.rep_spec k hk.1` gives `R₁ (S.rep k) q`;
- `T.chart.map_source hk.2` permits use of `T.rep_spec` at the supplied coordinate `T.chart q`;
- `T.chart.left_inv hk.2` identifies its quotient readout with that same `q`.

This proves exactly the displayed conjunction, using the original `S.rep` and `T.rep`. It asserts neither equality of the representatives nor equality of the possibly different predicates `R₁` and `R₂`. No witness is selected. Smoothness of the transition is not inferred merely from smoothness of the separate representatives; the file correctly disclaims that stronger conclusion.

## Independent finite spot check

I implemented partial bijections directly as total forward/inverse tables with separate source and target sets, independently of Lean and of the upstream proof. For each partial bijection I checked two constant choices of off-domain extensions, deduplicating equal records. I enumerated all source subsets and all injective assignments between the indicated finite carriers.

| Carrier sizes `(A,B,C,D)` | Charts `(e₁,e₂,e₃)` | Triples checked | Empty composite domains |
| --- | --- | ---: | ---: |
| `(2,3,2,4)` | `(26,12,42)` | 13,104 | 6,768 |
| `(2,2,2,2)` | `(12,12,12)` | 1,728 | 1,304 |
| `(0,0,0,0)` | `(1,1,1)` | 1 | 1 |

All 14,833 triples passed: the exact source identity; record equality of the image/preimage restrictions; the restricted source-equivalence cocycle; and equivalence between the overlap inclusion and unrestricted source equivalence. The explicit off-source counterexample above also passed. This is a finite semantic spot check, not a proof of the general theorem or a Lean build. The complete independent script is `finite_transition_check.py`, and its saved output is `finite_transition_result.json`, both beside this report. The saved script was run successfully to produce that JSON.

The independent semantics used were:

```python
def sym(e):
    f, g, s, t = e
    return g, f, t, s

def trans(e, d):
    f, g, s, t = e
    p, q, u, v = d
    return (tuple(p[f[x]] for x in range(len(f))),
            tuple(g[q[y]] for y in range(len(q))),
            frozenset(x for x in s if f[x] in u),
            frozenset(y for y in v if q[y] in t))

def restr(e, r):
    f, g, s, t = e
    return f, g, s & r, frozenset(y for y in t if g[y] in r)

def eqsrc(e, d):
    return e[2] == d[2] and all(e[0][x] == d[0][x] for x in e[2])
```

## Frontier ranking and analytic limits

The ranking is a reasonable implementation recommendation: the transition extraction has an exact existing consumer and no analytic adapter; the neck and gauge sources require substantial native attachments; closed-source compactness is a reference rather than a replacement. This ranking is an engineering judgement, not a mathematical ordering of theorem strength or a project-wide absence claim.

### Exact chart transitions

The proposed local consumer is real. `RegularRepresentedQuotient.lean:29` supplies the exact chart type. `NativeSelectedStageTransitionData.lean:60–87` supplies observed charts of the original `Floer.StripModuli i o`, with representatives in the actual completed physical section. `NativeSelectedStageObservedOverlap.lean:60–66` proves pairwise transition smoothness on precisely the pairwise source. The generic cocycle applies directly to these charts as supplied; an optional observed-chart wrapper is not a new geometric construction.

The active `collar-coverage--collar-coherence` node asks for compatibility of the *chosen broken-strip and disc collars* with the original atlas. The new adapter concerns already supplied quotient charts. It does not produce either collar or identify a collar chart with one of these charts. Keeping that node Open is necessary.

### Neck estimates: established lead, precise qualifications needed

The frontier report correctly identifies the unperturbed equation and does not claim an inverse or correction from the annular estimate. The actual signatures add the following exact conditions:

- `NeckAnalysis.lean:241–258`, `annular_neck_energy_decay`: `0<a<b`; `c>0`, `M≥0`; `0≤t≤log(b/a)/2`; `ContDiffAt ℝ 2 u` at every point of the closed annulus; the displayed unperturbed CR equation; quantitative tameness and the `J` bound; and compatibility `om v (J₀ w) = ⟪v,w⟫`. Its energy is specifically the integral of `‖fderiv ℝ u z 1‖²`, not an already identified native weighted residual norm.
- `NeckAnalysis.lean:425–445`, `annular_neck_oscillation_le`: `C³` regularity, `4*a≤b`, the same CR/tameness/boundedness conditions, a **separate supplied small-energy mean-value inequality** `hmean`, and energy below `δ_euc`. The estimate is on the middle annulus `2*a≤|z-z₀|≤b/2`. It must not be presented as following from the energy-decay hypotheses alone.
- `ManifoldNeck.lean:392–409`, `DarbouxAtlas.exists_manifold_neck_oscillation`: a supplied Darboux atlas and tameness; smooth pseudoholomorphicity and integrable small symplectic area on the **enlarged open annulus** `a/2<|z-z₀|<2*b`; and a supplied chart index `i` for which `u(z₀+b)` lies in the chart's inner ball. It traps the closed annulus `a≤|z-z₀|≤b` in that chart and bounds coordinate oscillation by the square root of the enlarged-annulus energy. The theorem's signature does not itself choose the chart index.

These are useful qualified estimates. They do not address half-annulus reflection, physical Hamiltonian forcing, original brane boundary paths, or norm transport. `NativeInterface/V2/Gluing.lean:36–69` independently confirms that the native collar contract requires actual configurations, the retained weight, two physical Sobolev realizations, coverage/full-convergence equivalence, and uniform actual-frame first-jet comparisons. The frontier report is correct to leave these attachments open and to avoid replacing already established proper-stage disc-neck work.

### Gauge comparisons: exact algebra, narrower necessary attachment

`LinearCauchyRiemann.lean:1072–1088` defines the transformed coefficient with the derivative-of-gauge term and the inverse gauge in the stated order. `linearCROperator_gauge_equiv` at lines 1217–1221 requires real differentiability of **both** the operator-valued gauge and the section `s` at `z`. The displayed identity in the frontier report is correct under those hypotheses.

The fibre `W` is an arbitrary complex normed space (`LinearCauchyRiemann.lean:1059`), not necessarily Euclidean or finite dimensional. The smooth-coefficient theorem at lines 1266–1270 separately assumes smoothness of `g`, `g⁻¹`, and `A` on an open set. Suggested text correction: say “a pointwise gauge identity on a trivial complex normed bundle,” and include differentiability of `s`.

**Required scope correction to the original frontier/report.md:62, now applied in the canonical report:** a bounded isomorphism of the entire native weighted source completions is not necessary for the chosen base-surjectivity route. The report's own cited `base_inverse_onto_obstruction.json` explicitly rejects that extra requirement. Independently, the actual theorem `JainFirst/Unconditional/CylindricalRegularity/Conjugacy/Transfer.lean:55–59` assumes only an onto original operator `T`, a bounded onto target map `m`, Fredholmness of the target operator `S`, a dense spanning core `K`, and `m (T k) ∈ range S` on that core. It does not take a bounded map or isomorphism between the full source spaces.

The accurate remaining attachments for that route are transport of the actual compact raw-jet core respecting the physical boundaries, the exact intertwining including the original Hamiltonian derivative, and a bounded onto target gauge, using the already supplied Fredholm closed range. The upstream pointwise identity supplies none of those native identifications by itself. A full weighted-space conjugacy could be another route, but should not be turned into a required task.

The continuation limit is also real: `HamiltonianImageContinuationUniversal.lean:53–76` still takes actual Fredholm state linearization, its CR test realization, physical frame, and the parameter-range approximation premise. The gauge identity cannot discharge these merely by being imported.

### Closed-source Gromov compactness

The assessment at frontier/report.md:68–72 accurately describes the theorem's scope. `GromovCompactness.lean:312–352` requires finite-dimensional, compact, Hausdorff, boundaryless source and target manifolds; fixed smooth source/target almost complex structures and compatible source orientation; a symplectic target form taming the target structure; smooth pseudoholomorphic maps; and a uniform area bound.

The output is a strictly increasing subsequence, finite `Z`, a smooth pseudoholomorphic limit, a nonconstant sphere through each `u_inf z`, a positive universal sphere energy quantum, the inequalities `Z.card*ħ≤E_bound` and `area(u_inf)+Z.card*ħ≤E_bound`, and compact-open convergence of continuous maps away from `Z`. The sphere-witness clauses do not encode explicit rescaling sequences, an entire bubble tree, energy equality, integral-class equality, derivative-jet convergence, strip ends, or boundary labels.

`BubbleAnalysis.lean:852–882` is similarly a conditional connected-sphere existence theorem: it assumes a smooth pseudoholomorphic limit on the full ball, compact-open and local `L¹` energy-density convergence off zero, a supplied mean-value estimate, and quantitative concentration. Its conclusion alone is not a full native building extraction.

The mismatch with the native contract is concrete. `NativeInterface/V2/Boundary.lean:336–403` requires actual reparametrizations, all-chart derivatives, source landing, node/breaking collapse, complete external ends, side labels, equation convergence, energy equality in the limit, and eventual integral-class equality. `FullConverges` at lines 406–408 descends that exact package. The closed-source result cannot replace it by weakening the convergence relation.

### Already available abstract machinery

Spot checks support the decision not to create duplicate abstract tasks: `StrongParametricNewton.lean:70–81` already gives unique continuous small slice zeros under strongly continuous uniformly bounded right inverses and the quantitative contraction inputs; `CollarGluing.lean:32–35,114–122` already turns continuous injective gluing families into open collars in a locally real interior; and `CollarAssembly.lean:466–477` assembles actual finite face collars with the required convergence, uniqueness, and sequential compactness premises.

The transversality comparison is also correct. The upstream `ParametricTransversality.lean:197` is a finite-dimensional result. Local `JainFirst/ParametricTransversality.lean:105–113,135–143` has Fredholm state derivatives and total surjectivity, with a Haar-a.e. finite-dimensional-parameter theorem and a residual theorem also allowing Banach parameters. Neither version constructs the required actual surjectivity premise by itself.

## Integration boundary

The final canonical report now contains the substantive analytic qualifications and the correct dense-core route. I re-read the final representative proof with its explicit `hT` and found no remaining mathematical issue. The audit source at `RegularQuotientTransitionCocycleAudit.lean:14–72` enumerates declarations by actual module origin, checks exported required theorem heads, and rejects recursive axioms outside the standard three. The emitted `strict-audit.txt` inventory agrees with its stated counts. I did not rerun Lean.

Additional independent source checks confirmed the two toolchain/Mathlib pins and the differing TauCeti pins stated in the canonical report. The two adapted upstream files match the pinned `git show REV:path` bytes exactly, with SHA-256 values `84b0519d12721e81830211ae8be929095ed45da82f6fc421afd52e069311d767` for `PartialEquiv.lean` and `28bd1d905d420a60d90c06985cbd03b9dfb9dffb4153f712fd69433ad4ea3c36` for `Gluing.lean`. Neither path collides by case. The pinned tree has 84,018 Lean files specifically under `PaperLib/`, and 15 case-colliding Lean-path groups; the whole tree has 84,024 Lean files and 30 case-colliding groups across all file types. These counts should be labelled with their scope.

`PaperLib/Meta/Megatheorem.lean:129–163` really elaborates the command through a private axiom, and `PaperLib/Meta/Linter/ForbidAxioms.lean:54–94` permits recognized megatheorem axioms with the stated tagging rules. The canonical report is right not to extend the port's standard-three-axiom acceptance to the unintegrated analytic leads.

Accept the transition contribution as source-refereed support together with the coordinator's successful strict-build and axiom receipts. Preserve the existing chosen witnesses, native contracts, pins, and Open geometric obligations. No layout or mathematical-node edit follows from this contribution.
