# External source and manuscript audit

Date: 2026-12-11. Baseline: main after PRs 313 and 314, with 24 Open actions.
Scope: primary literature, actual source statements in other GitHub repositories,
and terminology in the active manuscript. No external repository was modified.
No dependency was imported and no new kernel compilation or transitive axiom
audit is claimed. Source statements and relevant proof bodies were inspected;
repository headlines and roadmaps were used only to discover candidates.

## Result

**This external search supplies no additional counted reduction.** It does
identify genuine analytic primitives, particularly newer Tau Ceti linear strip
gluing, but none proves one of the remaining original geometric contracts
without an adapter of material size. The separate numerical bubble-index
deduction is reviewed in `bubble-negative-index-review.md`; it is a deduction
from retained project obligations, not an imported Floer theorem.

The earlier audit at
`proof-reduction-20261211-b3c/agents/external-reuse/report.md` remains relevant.
It already checks one-manifold classification, compactness certificates,
abstract Fredholm/implicit-function results, and alternative graph routes.
Those rejected substitutions were not proposed again as new reductions here.

## 1. Audin--Damian formalization

Repository: [t4v1/damian_formalizare](https://github.com/t4v1/damian_formalizare/tree/545ebb1a7d4c55299b1f59787a7ff0d4d703af27),
revision `545ebb1a7d4c55299b1f59787a7ff0d4d703af27`.
Inspected the README, `MorseFloer/Part2/Ch8.lean`, and
`MorseFloer/Part2/Ch11.lean`, in addition to the earlier audit.

`Ch8` defines `FloerData` with supplied orbit, Conley--Zehnder index, solution,
and linearization data. `HasCZIndex` is the hypothesis that the actual
linearization has the stated difference of endpoint indices. Fredholmness and
regularity likewise enter the relevant interfaces as hypotheses. There are
real proofs of useful operator and index bookkeeping statements, but this
interface does not construct the moving Lagrangian weighted operator and
prove its geometric index formula.

In `Ch11`, `HasEnergyEstimate`, `ChainMapPairs`, and `HomotopyPairs` carry the
energy or boundary identities from which the finite count algebra follows.
The required geometric gluing and converse gluing theorem is not supplied as
a theorem of the actual continuation moduli. A finite maximum derived from
assumed pointwise energy estimates does not prove a uniform estimate on the
present infinite collection of strips.

**Exact mismatch:** adopting this interface would still require the original
weighted state operator, all endpoint/cap identifications, class and energy
conservation, compactification, and complete boundary count identities.
Supplying `HasCZIndex` or `HomotopyPairs` would assume the work under another
name. There is also a toolchain migration from Lean/mathlib v4.34.1 to this
project's v4.36.0. No Open action is retired.

## 2. Google DeepMind formal papers

Repository: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181),
revision `7308d778fb017668cbed66cd6ebb2cd693f6d181`.
The inspected sources are:

* `PaperLib/Geometry/SymplecticFloer/NeckAnalysis.lean`;
* `PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean`;
* `PaperLib/Geometry/SymplecticFloer/LagrangianRabinowitz.lean`.

The README explicitly distinguishes theorems with residual private axioms.
That warning does not make every file unusable. The inspected neck and
removable-singularity statements have actual proofs. In particular,
`annular_neck_energy_decay`, `annular_neck_oscillation_le`,
`DarbouxAtlas.exists_manifold_neck_oscillation`,
`DarbouxAtlas.exists_contMDiffOn_extend_puncture`, and
`DarbouxAtlas.exists_sphere_compactification_of_plane` are genuine useful
analytic results for ordinary holomorphic annuli, punctured discs, and
planes with the supplied tamed-manifold/Darboux-atlas data.

**Exact mismatch:** the remaining Jain actions concern the same
inhomogeneous strip maps with actual moving Lagrangian boundary, original
full chords, neck and parameter regimes, and signed relative classes. The
donor does not provide their boundary-disc version or the original
graph-construction/boundary attachment. It also does not by itself prove
the ordered strip-tree, no-loss energy identity, or geometric class
conservation. The graph conversion and bubble extraction have already been
deduced in the current route; replacing their removable-singularity step
would not remove a remaining Open action.

`LagrangianRabinowitz.lean` concerns a particular magnetic/Coriolis
cotangent-bundle chord problem. Its ambient space, exactness assumptions,
and target conclusion do not instantiate the compact sphere-product
continuation and triangular count construction. It is not a reusable
proof of the present existence assertion.

The expected paths for the Frauenfelder--Zehmisch paper (arXiv 1403.6139)
and Biran--Cornea paper (arXiv 1109.4984) were also queried and not found.
This is a negative result for those paths, not a claim that the entire
formal-papers corpus contains no relevant theorem.

## 3. Newer Tau Ceti linear gluing

Repository: [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/b868979376de436f7cfd87d2979c9e06acc46b56),
inspected revision `b868979376de436f7cfd87d2979c9e06acc46b56`.
The Jain dependency remains pinned to
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`.

The important positive finding is
`TauCeti/Analysis/Sobolev/Strip/Glued/Basic.lean`.
Its theorem `exists_forall_ge_exists_rightInverse_jetOperator_gluedCoeff`
is an actual analytic splicing theorem: for a common translation- and
cutoff-stable test-section submodule, coefficient fields approaching the
same asymptotic coefficient uniformly on the ends, and bounded piecewise
right inverses, it supplies right inverses for long glued operators with
bound `4 * (norm Q1 + norm Q2)`. The jet-closure setup permits fixed
Lagrangian boundary subspaces, as well as periodic-cylinder sources.
Stabilized versions are also present.

`Glued/Index.lean` proves index additivity for these glued coefficients,
and a uniform positive norm radius in which nearby operators remain
Fredholm with the same summed index. Related kernel, gluing-map,
determinant-line, and exact-stabilizer modules exist. This is more than an
abstract Neumann-series lemma.

**Exact remaining adapters:** identify the original moving-boundary
completed source with that same fixed jet-closure source, prove the
original coefficients are the prescribed glued coefficients up to the
required small error at the original positive weight, carry the actual
phase slice and trace planes, and obtain bounds independent of the
original neck. The current action's uniform frames and uniform inverse
are precisely where these geometric attachments are required. No
weighted translation may be treated as an isometry. A theorem about a
newly chosen source or coefficient field would not discharge the
original action.

The project already backports the abstract cut/patch Neumann step in
`JainFirst/StripGluingInverse.lean` and has a substantial ordinary-stage
retained inverse comparison. Neither fact supplies the missing moving
continuation attachment automatically. No use of the newer concrete
`jetOperator_gluedCoeff` right-inverse theorem was found in the searched
current Jain source. Pin-specific queries for its newer file path and
an older aggregate path did not resolve; that does not alone establish
when this theorem became available.

The inspected `Geometry/Symplectic/Floer/Gluing.lean` and
`Pregluing/Gluing.lean` additionally prove Newton gluing for Floer
cylinders in a finite-dimensional vector space with periodic time,
piecewise regularity, and the specified global bounds. Their scope does
not include full inverse gluing, the native phase identification, or the
entire one-dimensional moduli boundary. The cylinder low-energy-neck
theorem gives closeness to an isolated periodic orbit; that is not by
itself total energy tending to zero on every increasing neck.

**Assessment:** worth using when implementing the surviving inverse
actions, but it does not support a numerical reduction today. Updating a
dependency or adding an exact source adapter would need its own build,
axiom, and compatibility checks.

## 4. Primary literature and conventions

The following primary sources were checked against the paper's usage:

* Robbin--Salamon, *The spectral flow and the Maslov index*,
  Bull. London Math. Soc. 27 (1995), 1--33,
  [author-hosted text](https://www.maths.ed.ac.uk/~v1ranick/papers/robbsala1.pdf),
  DOI 10.1112/blms/27.1.1. The relative Fredholm/Maslov formula requires
  coherent boundary and endpoint identifications; it does not turn
  differently ended continuation levels into one same-ended solution.
* Biran--Cornea, *Lagrangian cobordism I*, JAMS 26 (2013),
  [author-hosted text](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf),
  DOI 10.1090/S0894-0347-2012-00756-5. Its test-curve, triangular matrix,
  ungraded, and finite-coefficient conventions are the relevant
  comparison. Replacing the explicit kernel-image argument by its cone
  theorem would additionally require the common weighted-potential and
  actual chain-complex hypotheses; these cannot be silently assumed.
* Frauenfelder--Zehmisch, *Gromov compactness for holomorphic discs with
  totally real boundary conditions*, J. Fixed Point Theory Appl. 17
  (2015), 521--540,
  [arXiv:1403.6139](https://arxiv.org/abs/1403.6139),
  DOI 10.1007/s11784-015-0229-0. Its holomorphic-disc/removal-of-singularity
  setting is consistent with the paper's already explicit graph
  conversion and frozen boundary labels. It should not be cited as if
  it alone supplies the original continuation class and energy identities.

No literature citation was substituted for a surviving formalization
obligation.

## 5. Manuscript terminology and edits

The abstract already gives the graph-theoretic result, method, and
scope in connected prose; it was retained. The existing title, author
line, header, citation commands, and typography were not changed.
The paper already introduces its phrases "physical map", "phase
slice", and "kernel-image condition" where they matter. The last is
an explicitly defined algebraic property, not an unexplained claim
that every intermediate operator is a differential.

The surgical edits replace implementation-flavoured terminology:

| Prior phrase | Revised explanation |
| --- | --- |
| bounded clocks; gate | source arguments, the round-trip boundary parameter, and a smooth cutoff in the neck parameter |
| fibre Hadamard factor | the factor of the fibre variable supplied by Hadamard's lemma |
| bounded value reader | the bounded map from a weighted state to its continuous representative |
| smooth readback | the smooth map back to the original target |

The explanation of smooth truncation is supported by the exact earlier
nonlinear referee computation: the bounded scalar function equals the
original source argument on the active interval and stays in the exact
zero-perturbation collars outside it. Thus the Hamiltonian coefficients,
including their target gradients, are unchanged. The neck cutoff remains
distinct from the relative perturbation scale; the latter is not
silently replaced by `exp(-T)` at all nonnegative necks.

These are expository changes only. They are not credited as reducing
Open actions. Source whitespace validation is delegated to the final
combined manuscript check and PDF build.
