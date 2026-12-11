# External reuse and terminology audit

Reviewed 11 December 2026 against the exact repository revisions below.
No external theorem is counted as a completed project obligation in this
contribution. The reductions use generic results already present in the
project; this avoids introducing a second representation of its weighted
sources, full chords or physical strip maps.

## PaperLib: classification does not retain the original curve

Repository: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181).
The inspected module is
`PaperLib/Topology/Manifold/OneManifold/NoncompactLine.lean`, specifically
`homeomorph_real_of_noncompact_connected_openArcCover`.
It constructs a homeomorphism with the real line for a connected,
Hausdorff, second-countable, noncompact space with the specified open
arc cover. The theorem has a proof body and is not a megatheorem
declaration. This source inspection is not an exhaustive compiler axiom
audit of its imported closure.

The project needs more than an abstract line: the new ray must have the
same strict tail images as its original correction curve, with the
prescribed original-time selector and control of finite prefixes.
An import would still require establishing the connected component,
second countability and noncompactness, then proving the exact tail and
selector properties for the original curve. Those are material adapters.
The existing project theorem `ProperRay.exists_exactProperRay` already
targets that stronger contract. Its independent mathematical review and
separate fresh build are therefore more useful than replacing it with
this classification theorem. No reduction is credited from PaperLib.

## FormalCommons: closed-surface energy does not settle strip energy

Repository: [FormalCommons/symplectic-geometry](https://github.com/FormalCommons/symplectic-geometry/tree/420d97170690d6872716c599134dd57e5b37d619).
Inspected the full source inventory, the Fredholm helper, and
`Geometry/Symplectic/JHolomorphic/Energy/{Surface,Homology}.lean`.
`energy_eq_closedFormHomologyPeriod` assumes a compact source surface
and a smooth pseudoholomorphic map representing its stated fundamental
class. The surface energy identities also require the corresponding
compactness hypotheses. The library's own energy erratum identifies
the different behavior of its top-form integral on noncompact domains.
Its pinned Lean version is `v4.37.0-rc1`; this project's is `v4.36.0`.

For `continuation-maps--fixed-index-energy`, an application would still
need a cap for each full Hamiltonian chord, a smooth attachment of the
original noncompact strip, a comparison of the actual continuation
energy with the capped area including Hamiltonian and curvature terms,
and the original class/index identification. Neither a compact target
nor finite strip energy supplies a compact smooth source surface.
These are precisely substantial parts of the outstanding contract.
Changing toolchains and translating the manifold, form, integral and
class representations would add work before addressing that gap.
Accordingly the fixed-index energy action remains Open.

The inspected Fredholm theorem transfers Fredholmness through a continuous
linear equivalence under a supplied continuous Fredholm family. It does
not establish the original moving-boundary index or an inverse for the
project's sliced strip operator. No claim is made that this search proves
the absence of every useful result elsewhere in these repositories.

## Existing Mathlib and project results are the useful reuse here

The coordinate reductions apply the existing uniform inverse,
reverse-trace, endpoint-jet and weighted-membership theorems to the same
chosen tubes. The frame reductions use the existing finite splice and
first-jet readout results. Each application has an explicit source binding
and material-hypothesis review. They do not import a large alternative
Floer formalization or assume that a theorem name certifies suitability.

## Manuscript language

The manuscript already states the mathematical strategy in its abstract:
finite strip counts, the local square-zero calculation, the kernel/image
condition and the edge replacements. No blanket square-zero assertion for
all intermediate stages is introduced. The new paragraphs explain the
inverse coordinates, trace planes, weighted Sobolev membership and the
one-dimensional slice using those standard notions. Implementation words
such as `native`, `reader`, `packet`, `sourceChecks` and `certificate` are
kept in the formalization evidence rather than introduced into the prose.

Salamon's *Lectures on Floer homology*, sections 2.7 and 3.3, use the
standard exponential-convergence and gluing framework; the present
argument specifies its coordinate and uniformity details for the actual
moving boundary. The primary bibliography is
[the author's publication page](https://people.math.ethz.ch/~salamon/publications.html).
The paper's fixed phase means a compactly supported scalar test transverse
to the translation direction; its kernel is a codimension-one slice.
An original-time selector is only a pointwise selector and is not called
a continuous reparametrization. The manuscript PDF and all its existing
reading locations must be regenerated and checked before integration.
