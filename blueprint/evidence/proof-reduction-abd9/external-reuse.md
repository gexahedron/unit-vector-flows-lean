# External reuse and terminology audit

Reviewed on 10 December 2026 against
`gexahedron/unit-vector-flows-lean@b8a70fa9593ce6608692b0c32701b776537c02a9`.
The target pins Lean `v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and TauCeti
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`.

The useful reductions in this campaign consume exact results already in
the target's accepted dependency closure. The refreshed external search
found new relevant analysis, but no additional external theorem with a
verified native adapter that removes an Open action. That finding is
recorded separately from the actual blueprint reductions; importing a
broader theory without discharging its adapters receives no reduction
credit.

This is a targeted source and hypothesis audit, including primary papers.
It does not claim an exhaustive inspection of all Lean repositories, a
new build of unimported code, or a recursive axiom audit of every external
candidate. Repository revisions below are the fetched snapshots, not
floating branch references.

## 1. Compatibility and decisions

| Repository and inspected revision | Toolchain and dependency fit | Exact reuse decision |
| --- | --- | --- |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642) | Lean 4.36.0 and the same Mathlib revision; TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` differs from the target | Existing selective Newton/transition ports remain useful. New annular or global Floer candidates do not supply the target's missing boundary, weighted-source and same-map gluing statements. Zero additional retirements. |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/de90b9f049eeed48e9df3e674da3180b10db207b) | Current snapshot uses Lean 4.37.0-rc1, beyond the target pin | Genuine new cylinder gluing and continuation compactness results exist. Their source domains and retained data differ materially. A broad upgrade does not remove a checked Open obligation. |
| [FormalCommons/symplectic-geometry](https://github.com/FormalCommons/symplectic-geometry/tree/b23dd06735435bf8862f2d85c62ae26506e4f77c) | Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, TauCeti `1ecb9b509a56896eaedec5eaeb327d43ce3bf9b4` | The inspected recursive tree has relevant manifold, Morse, Weinstein and symplectic foundations, but no identified theorem producing the required native weighted strip compactification or gluing. Zero additional retirements. |
| [t4v1/damian_formalizare](https://github.com/t4v1/damian_formalizare/tree/545ebb1a7d4c55299b1f59787a7ff0d4d703af27) | Lean 4.34.1; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` | The abstract continuation theorems assume the relevant count identities. Existing Fredholm substrate duplicates available target results. No native geometric producer to import. |

The target already consumes pinned TauCeti Fredholm, index, transversality
and one-dimensional boundary-parity results. Mathlib's elementary
open-embedding/homeomorphism APIs also suffice for the punctured-collar
assembly reviewed in `independent-class-collar-review.md`. Those are
actual compatible uses, with no toolchain migration.

## 2. PaperLib: exact components and remaining mismatches

The previous selective ports remain the right granularity of reuse:

- `JainFirst/Imports/PaperLib/NewtonResidual.lean` adapts two-sided Newton
  residual estimates to the original inverse slice; the actual correction
  comparison is in `NativeRestoredStageResidualStability.lean`.
- `JainFirst/Imports/PaperLib/TransitionCocycle.lean` supplies precise
  triple-overlap identities, with the original middle-chart restriction;
  the target has quotient and observed-chart adapters.

They were already integrated and accepted before this audit, as recorded
in [formal-papers-reuse.md](../formal-papers-reuse.md). They receive no
second reduction credit. The native Newton application still needs trial
coordinates for every nearby solution; it does not manufacture coverage
from an abstract zero-existence theorem.

The current [ManifoldNeck.lean](https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean)
contains `DarbouxAtlas.exists_manifold_neck_oscillation` on an open
annulus and `DarbouxAtlas.exists_contMDiffOn_extend_puncture` for an
interior puncture. These are analytic results, but the missing consumer
has Lagrangian boundary, original Hamiltonian terms, a marked disc face,
specific positive weighted completions and the same selected maps.
Replacing the target's existing half-annulus tools by a full-annulus
theorem would add boundary/reflection and same-operator adapters. It
would not remove the remaining uniform inverse or converse-estimate
obligations.

The [UnitVectorFlow.lean](https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean)
module defines `Graph.JainUnitVectorFlowConjecture : Prop`. The theorems
using that conjecture take `hJ : JainUnitVectorFlowConjecture`. Its graph
examples and elementary flow implications are not a proof of Jain's
conjecture. Transport from its general graph encoding to the target's
finite cubic half-edge encoding would add work while leaving the main
premise unchanged.

PaperLib's [megatheorem implementation](https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Meta/Megatheorem.lean)
can introduce a private kernel axiom. An apparently strong theorem or
successful build is therefore insufficient for this project's recursive
standard-three-axiom requirement. Every proposed port must be checked
through its dependencies, including private declarations. The accepted
small ports have that audit; no broad new Floer import is claimed here.

## 3. New TauCeti results: real analysis, costly native adapters

### Cylinder gluing

[Gluing.lean](https://github.com/TauCetiProject/TauCeti/blob/de90b9f049eeed48e9df3e674da3180b10db207b/TauCeti/Geometry/Symplectic/Floer/Gluing.lean)
proves
`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`.
Its setting is a finite-dimensional symplectic vector space with periodic
time and an unweighted cylinder Sobolev source. The inputs include
regular component operators with supplied right inverses, exponential
C1 asymptotics, and uniform bounds and Lipschitz control on the
coefficients. The conclusion supplies a uniformly controlled preglue
right inverse and a small weak correction, unique in the specified
inverse-range ball.

The theorem is a genuine gluing result. To use it for the present Open
disc or continuation gluing actions, however, one would have to provide:

- a boundary-preserving conversion from the strip with its two prescribed
  Lagrangian tracks to the periodic cylinder domain;
- equivalence with the original positive weighted and, for discs,
  scale-dependent measured source/target norms;
- a realization on the retained manifold tube with its actual nonlinear
  coefficients, and the same selected correction family;
- physical jet, label and class readbacks, plus uniqueness/coverage in the
  original moduli-space topology.

These are not harmless coercions. They overlap precisely with the
remaining geometric constructions. Directly importing the theorem would
not remove their work and would additionally require a version port and
recursive axiom validation. No such import is recommended as a count
reduction.

### Continuation compactness and augmentation

[Continuation/Compactness/Regularity.lean](https://github.com/TauCetiProject/TauCeti/blob/de90b9f049eeed48e9df3e674da3180b10db207b/TauCeti/Geometry/Symplectic/Floer/Continuation/Compactness/Regularity.lean)
contains
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_continuationHomotopy`.
It concerns periodic closed cylinders in a compact boundaryless target,
with a standard Hamiltonian interpolation and controlled tails. It
extracts C1 local convergence off finitely many interior bubbles and
records an energy lower bound. Its local regularity statement explicitly
does not identify all escaping levels.

The present consumer needs boundary discs, original moving boundary
tracks, noncompact cylindrical target control where relevant, complete
ordered levels, and full original energy and labelled-class conservation.
A local closed-cylinder subsequence theorem does not supply these.

The associated `ParameterAugmentation.lean` construction supplies
`augmentedJ`, `augmentedX`, `contDiffOn_augmentedJ` and
`contDiffOn_augmentedX`: a parameter is encoded by adjoining two copies of
its vector space with the standard rotation and keeping the original
almost complex structure on the target factor. This is a plausible small
analytic component for future estimates. It does not by itself establish
uniform original-family coefficient bounds or passage to the retained
homotopy equation with moving boundary. `ComparisonFamily.lean` similarly
has substantive curvature/energy estimates for its own neck-stretched
data, but equality with the target's prescribed family is an additional
requirement.

The current gluing and compactness paths were not available at the
target's pinned TauCeti revision. This observation is path-specific;
it is not a claim that the pinned library lacks all related analysis.
No broad dependency upgrade is justified by the present reduction audit.

## 4. Why abstract Morse/Floer count interfaces do not replace geometry

In [MorseFloer/Part2/Ch11.lean](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch11.lean),
`ChainMapPairs` assumes the equality between the two once-broken finite
counts. `transfer_chainMap` consumes that equality. `ChainHomotopyPairs`
likewise states the endpoint/count relation needed by
`transfer_homotopy`; `IsConcatenation` supplies a gluing-count relation.
These abstractions package the algebra after the geometric count
identities have been supplied. They do not prove the identities needed
by this repository. A coefficient, grading and graph adapter would not
change this logical dependency.

The classical Morse argument is valuable as an organizational model:
one-dimensional compactified trajectory spaces yield boundary relations.
Wehrheim's [primary paper](https://arxiv.org/abs/1205.0713) constructs the
corresponding manifold-with-corners structures and gluing maps for Morse
trajectories. It does not identify this project's perturbed Lagrangian
strip moduli with a Morse trajectory space. Such an identification would
be a new geometric comparison, with its own transversality, gluing and
coverage work. Roadmap documents about future Floer libraries likewise
cannot be substituted for executable theorem producers.

The previous local-geometry review already tests a tempting reflection
alternative. Reflection of the actual height-perturbed triangle strip
changes the boundary triangle; it does not produce a disc on the
original triangle Lagrangian. Returning to the clean height-zero case
loses the four isolated chords and requires a Morse–Bott comparison.
That adapter is not supplied by any inspected external theorem. The
argument and exact native scope are retained in
[local-geometry-reuse-round2.md](../../../docs/research/v2-simplification-308c/local-geometry-reuse-round2.md).

## 5. Primary literature and conventions

The main comparison sources are Biran–Cornea,
[*Lagrangian Cobordism I*](https://arxiv.org/abs/1109.4984), especially its
monotonicity and Floer-theory conventions; Oh's
[*Floer cohomology of Lagrangian intersections and pseudo-holomorphic disks I*](https://doi.org/10.1002/cpa.3160460702)
and its [minimal-Maslov-two addendum](https://doi.org/10.1002/cpa.3160481104);
and Wehrheim's
[*Smooth structures on Morse trajectory spaces, featuring finite ends and associative gluing*](https://arxiv.org/abs/1205.0713).
The publisher's description of Oh's addendum specifically identifies the
minimal-Maslov-two extension. This is relevant to the disc boundary term,
but is not a machine-checked replacement for that term.

| Item in the manuscript or blueprint | Convention and recommendation |
| --- | --- |
| Monotonicity constant, Maslov index, minimal Maslov number | Standard terminology. State the actual equality `omega(beta) = tau * mu(beta)` and the selected normalization. Biran–Cornea uses the same convention with another letter for the constant. |
| Compactification, broken strip, gluing map, collar | Standard language. A collar of a boundary point includes a neighbourhood in the compactification; call an interval-to-open-image construction a **punctured collar** until the zero endpoint and full convergence topology have been identified. |
| Disc potential or `m_0` term | Introduce the precise weighted Maslov-two disc count when the notation first occurs. Equality of these counts and the boundary identity for actual strips are distinct statements. |
| `native`, `retained`, `local fullness` | Useful implementation vocabulary, but not standard mathematical objects. In prose use the original moduli-space topology, the fixed chosen data, and local openness of the gluing map. If retained as a technical definition, define it explicitly once. |
| `trine` and `local-S` | Code identifiers should not become unexplained paper terminology. Use the already defined triangle Lagrangian and its specified perturbation. |
| Fixed end or same ended strip | State that the strips have prescribed full asymptotic chords; when equality matters, say that the two asymptotic chords agree. Their endpoints alone are insufficient. |
| Unparametrized dimension | Keep the distinction between the autonomous strip quotient by translation and the source-dependent continuation problem. The latter does not receive an automatic subtraction of one. |

The active simplified manuscript already avoids most implementation
vocabulary. No broad terminology rewrite is warranted merely because
code identifiers use different names. The useful change is a precise
abstract sentence: replace "Monotonicity and the relative index formula
make the required strip counts finite" by "Fixed-index energy bounds and
compactness make the required strip counts finite." The body supplies
regularity, energy control and exclusion of low-dimensional degenerations;
the abstract should name compactness rather than imply that a numerical
index formula alone proves finiteness.

The mathematical reductions can be explained in ordinary prose: the
existing norm estimate gives uniform closeness of the recovered maps;
the existing surgery theorem fixes their class; local openness,
continuity and injectivity give the punctured collar. Describe those
implications directly and keep blueprint action names and evidence
accounting out of the paper's main argument.

## 6. Reduction accounting

This external refresh adds **zero Open actions**, changes **no dependency
pins**, and credits **zero additional retirements** to an unimported
external theorem. It rejects routes whose adapter cost would replace or
increase the remaining work. The separate independent review identifies
fourteen defensible retirements through exact results already accepted in
this repository; the campaign's final active-graph diff and action count
are the authoritative accounting. Older accepted imports and concurrent
session retirements must not be counted again.
