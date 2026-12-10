# Eleven further Open obligations removed

This contribution to [issue #269](https://github.com/gexahedron/unit-vector-flows-lean/issues/269) removes **11 additional active Open actions** by using existing theorems and direct deductions from retained inputs. It also aligns the manuscript with those deductions and states the required continuity domains precisely.

**Validation passed:** the rebuilt manuscript, source/contract review, graph review, and all **88 reindexed manuscript searches** passed. The normal blueprint builder regenerated the actual index with 722 actions and 1,814 arrows. [The final integration receipt](final-integration-review.json) binds the delivered metadata, paper and index.

## Exact accounting

The integration baseline is `0de5c122393fa1a0a7ad9e4b5f973a2b122d461c`.

| Measure | Baseline | Reduced proof | Change |
|---|---:|---:|---:|
| Active actions | 733 | 722 | −11 |
| Proved | 613 | 613 | 0 |
| Open | 108 | 97 | −11 |
| Conditional | 12 | 12 | 0 |
| Open plus Conditional | 120 | 109 | −11 |
| Dependency arrows | 1,875 | 1,814 | −61 |

There are **zero added actions and zero status promotions**. This follows merged [PR #263](https://github.com/gexahedron/unit-vector-flows-lean/pull/263), which removed fifteen Open actions against its own baseline, 127 → 112. Those fifteen are already absent here and receive no duplicate credit. The separate peer changes to continuation preglue closeness (Conditional) and cylindrical continuation energy (Proved) are also preserved without credit to this reduction.

## The eleven retired actions

Every entry was Open at the integration baseline. Its original node and source-audit record remain archived; the surviving consumers receive its actual retained prerequisites. Exact IDs and deduction recipes are bound by [reduction-spec.json](reduction-spec.json) and [reduction-patches.json](reduction-patches.json).

| Original title and ID | Proof area | Mathematical replacement |
|---|---|---|
| **Recover the actual continuation breakings** — `continuation-maps--boundary-gluing` | Ordinary strips and minimal discs | Apply the existing closed-collar extension to the same recovery curves, tagged breakings, convergence and full native coverage. |
| **Identify ordinary compactified boundary ends** — `strip-gluing` | Ordinary strips and minimal discs | Read the whole tagged boundary directly from the retained ordinary compactification and its positive-face and marked-disc equivalences; preserve side, class and multiplicity. |
| **Place strips near a disc face in the retained slice** — `collar-coverage--disc-slice-closeness` | Nonlinear gluing | Compose the original normalization/scales, whole-square closeness and retained nearby-coordinate, phase and residual readbacks. |
| **Place continuation strips near a breaking in the one-phase slice** — `continuation-maps--breaking-slice-closeness` | Ordinary strips and minimal discs | Compose those same original continuation normalization/necks, closeness, coordinates and exact phase/zero readbacks. |
| **Select one neck-continuous family of composition corrections** — `continuation-homotopies--composition-coherent-corrections` | Replacing one edge | Apply existing pointwise Newton existence and moving-source zero continuity with a zero-dimensional phase space and the corrected common C0 domain. |
| **Select one neck-continuous family of end-breaking corrections** — `continuation-homotopies--end-breaking-coherent-corrections` | Replacing one edge | Apply the same theorem on the original state–displacement product, retaining the nonzero real physical phase and original inverse/remainder bounds. |
| **Converge the energies of the end-breaking maps** — `continuation-homotopies--end-breaking-total-energy` | Replacing one edge | Class addition gives fixed-parameter index zero; retained extraction, prescribed-centre capture, low-index classification and no-loss conservation give the energy limit. |
| **Construct the end-breaking collars** — `continuation-homotopies--end-breaking-collar` | Replacing one edge | Apply the retained proper-ray result to the same native recovery curve; preserve physical-tail identities and extend at its original tag. Coverage stays separate. |
| **Construct the composition collars** — `continuation-homotopies--composition-collar` | Replacing one edge | Use the original homotopy parameter as inverse coordinate, native real charts and continuity, then extend the same curve at the tag. |
| **Collar the identity face of the homotopy family** — `continuation-homotopies--identity-collar` | Replacing one edge | Apply the existing implicit-function theorem to the original section and retained identity regularity, then restrict the original parameter to the nonnegative half-line. |
| **Make the compactified homotopy fibres one-manifolds with boundary** — `continuation-homotopies--parameter-boundary-topology` | Replacing one edge | Apply the pinned TauCeti half-space atlas assembler to the original topology, actual native charts and covered half-collars; no prior finiteness of identity solutions is needed. |

These are reductions of the active proof's unfinished work. They do not assert that every application has been added as a new Lean declaration. Existing generic results are used directly by the retained consumers, and the original analytic/geometric producers keep their statuses.

## Existing results that make the reduction work

The pointwise theorem `JainFirst.StripGluing.exists_unique_zero_in_slice` supplies the original small zero, its norm bound and uniqueness within the original slice. The existing theorem `JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero` is fully abstract over moving normed sources. It requires the original inverse/remainder bounds, continuous norm readers, locally bounded inverse gauges, a continuous surjective finite-dimensional phase and joint **C0** of the pulled equation at the selected zero. It requires no neck continuity of the state derivative or chosen right inverses. Composition uses a zero-dimensional phase; end-breaking uses the retained scalar phase on the original state–displacement product. The source-gauge operator lemmas already supply the raw-jet readers from the specified continuous gauge package. See [the independent Newton review](external-newton-review.md) and [the full premise mapping](proof-reduction.md).

For the homotopy atlas, the already pinned theorem [`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean) assembles a half-space charted structure on a **supplied topology**, from real models in the interior and half-interval neighbourhoods at the specified boundary subset. That subset need not already be finite. The original metric topology, native charts, same-section identity IFT charts, and full coverage at the finite added composition/end tags provide these inputs. The pinned topological boundary-counting route requires no smooth boundary atlas. See [the atlas review](homotopy-boundary-atlas-review.md).

Both results are already available with the project's pinned Lean 4.36.0 dependencies. No new external import or toolchain upgrade is credited.

## Three explicit surviving-contract corrections

[continuity-contract-corrections.json](continuity-contract-corrections.json) records the exact full before/after nodes and source-audit bindings. All three remain Open, with unchanged prerequisites, assumptions, files and selected witnesses.

| Surviving producer | Corrected requirement |
|---|---|
| `continuation-homotopies--composition-equation-continuity` | Choose one threshold and positive radius before the retained configuration and base neck. The original equation pulled through the original source gauge is jointly continuous on the neck neighbourhood times that closed source ball, in the original L4 target realization and norm. The whole domain lies in the original coordinate region and contains the later, strictly smaller Newton ball. |
| `continuation-homotopies--end-breaking-equation-continuity` | Require the same joint C0 control on the original **product ball** in `X_(e,a) × ℝ`, explicitly `norm(y,sigma) ≤ rho`. Preserve the original sigma interval, identity on sigma and base-identity state gauge. |
| `continuation-homotopies--end-breaking-source-identifications` | Specify bounded-function-norm continuity of forward and inverse coefficient fields and their longitudinal/transverse first derivatives, exactly as in `ContinuousWeightedSourceGaugeFamily`; the existing operator lemmas then give the norm readers and locally bounded inverse gauges. |

The former arbitrary radius chosen separately at each base neck did not guarantee continuity at the selected Newton zero. The correction fixes that domain gap and drops unnecessary derivative-in-neck continuity. It neither supplies an unproved source gauge nor absorbs native-map continuity into the equation contract.

## Inputs that remain charged

The original weighted sources, exact inverse estimates, residual decay, nonlinear remainder bounds, physical phases, admissible coordinate regions and same selected families remain. So do source-gauge construction, joint equation continuity, native physical-map continuity, regional value uniqueness, full neighbourhood coverage, ordinary low-dimensional compactification, extraction/conservation/classification and class/weight identities. The generic proper-ray action and raw-disc full convergence remain Open. Identity-face regularity retains its existing Conditional hypotheses. No original geometric attachment is replaced by a bare abstract-model assumption.

Fresh graph review confirms that every surviving action has exactly its old ancestor set restricted to surviving actions. All twelve Conditional records and all surviving assumption/witness fields are preserved. This rules out counting a removed premise as a completed input.

## External alternatives checked and rejected

The [external exact-source audit](external-reuse.md) records declaration bodies, toolchains and adapters rather than relying on repository descriptions.

| Candidate | Why it does not lower the remaining native work |
|---|---|
| TauCeti family inverse theorem at the existing pin | Assumes fixed Banach sources and Cn convergence; the missing H gauges/equation continuity must already be supplied. The chosen C0 Newton theorem is weaker and already applicable. |
| Current TauCeti parametric inverse theorem and Floer pregluing | Main used Lean 4.37.0-rc1 when checked. The pregluing theorem concerns periodic cylindrical W1p sources with vector-space target and exact translated component data, and excludes local surjectivity. Original Lagrangian traces, weights, curved readback, perturbation terms and full coverage are substantial adapters. |
| Deicyde/atlas-lean | Lean 4.35.0; smooth one-manifold classification requires a smooth boundary atlas and countability work that the existing topological counting route avoids. |
| stevensivek/1-Manifolds | Lean 4.30.0-rc1; genuine topological classification, but roughly a thirteen-file port plus locally-real/chart and countability adapters. |
| t4v1/damian_formalizare | Lean 4.34.1; compact boundaryless classification and abstract Floer algebra do not construct the required native boundary compactification. |
| TauCeti separation-corner models and DeepMind PaperLib neck estimates | Models of finite shifts and interior-annulus estimates require actual native-moduli identification and Lagrangian-boundary adapters. PaperLib's `megatheorem` declarations also require axiom scrutiny before any proof credit. |

The alternative predicate `ker d ⊆ range d` is algebraically sound and already formalized in `RawStripExactness.lean`, `RawFiniteStageCountEndpoint.lean` and `RetractedEdgeComparison.lean`. It does not identify independently selected native matrices. The current H contracts cover the cylindrical based round trip, while the alternative needs additional compact outgoing attachments, endpoint regularity and counted one-sided retracts for compact U/O/T comparisons. Protected Hamiltonians and outgoing Hamiltonian-image branes block literal identification. With pair-square already retired, the immediately visible saving is only two current Open actions, before those new geometric tasks. No net reduction was established, so this route is not adopted. It would also require changing the terminal assertion to direct intersection if square-zero were no longer proved; cohomology nonvanishing could not simply remain unchanged. See [the rejected-route analysis](proof-reduction.md).

## Manuscript and verification

The rebuilt manuscript has **60 pages**. All **73 labels**, **26 bibliography keys** and **21 theorem statements** are preserved; the theorem statements are byte-identical. The revision adds the common-C0 Newton argument, the prescribed-centre energy argument, the cofinal-ray proof and the atlas construction in the original topology. It clarifies that open mapping-cone chains need not be homology classes, introduces “closed labelled class” explicitly, uses standard Fredholm-index terminology, and preserves the existing Hamiltonian/end-convention mapping. The [build receipt](paper-build-and-visual-review.json) records three successful passes, no unresolved references/citations, no missing characters and no overfull boxes in the final build. Selected new pages received visual review; [the independent mathematical spot review](post-recovery-manuscript-review.md) passed.

The independent [reference reindex review](reference-reindex-review.json) matches all **88 manuscript searches**, preserves all **118 reference definitions** and **722 active node bindings**, and verifies all **73 compiled labels and numbers**. Exactly 76 page windows move with their source passages; external reference definitions are unchanged.

The fresh [source/contract audit](post-recovery-contract-review.md), its [machine-readable receipt](post-recovery-contract-review.json), and [independent graph review](final-postintegration-graph-review.md) passed. All **3,248 source fingerprints and actual bytes** match the exact upstream baseline; all **722 active action digests** match. Retired records and all 34 original affected nodes are archived. Validators, dependency pins, surviving node positions and panel/viewport geometry are preserved. There was **no fresh Lean compilation**, no new theorem acceptance and no status-promotion claim.

## Which evidence describes which stage

- [migration.json](migration.json) is explicitly the **intermediate retirement stage**, before the three contract corrections and manuscript reindexing. Its output hashes and unchanged-statement assertion apply to that stage only.
- [continuity-contract-corrections.json](continuity-contract-corrections.json) binds the three visible contract repairs to exact before/after records.
- [post-recovery-contract-review.json](post-recovery-contract-review.json) and [final-postintegration-graph-review.json](final-postintegration-graph-review.json) give fresh, hash-bound checks of the corrected graph after recovery. Their source/graph scope does not certify later rendering or reference changes.
- [paper-source-reconstruction.json](paper-source-reconstruction.json), [paper-build-and-visual-review.json](paper-build-and-visual-review.json) and [post-recovery-manuscript-review.md](post-recovery-manuscript-review.md) cover the reconstructed source, build and mathematical reading.

[final-integration-review.json](final-integration-review.json) records the final reference-audit PASS and combined publication hashes. Historical stage receipts are not hashes of later files.
