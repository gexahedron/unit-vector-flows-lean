# Manuscript insertion and live ownership check

The separate `bubble-extraction-paragraph.tex` is intended immediately
after the inserted “Local convergence in the relative family” paragraph
and before “The low-index possibilities for the relative family”. It
uses the existing notation `S`, `v_n`, `lambda_n`, `b_n`, `G_lambda`,
`widehat g_n`, `widehat J`, `widehat omega`, `Pi`, `L0`, `L1=V` and the
same initial concentration threshold `hbar`. No active manuscript is
edited here. The opening restarts from an arbitrary bounded-energy
sequence, so it does not inherit the previous paragraph's additional
finite-exceptional-set and local small-energy hypotheses.

The new text distinguishes the physical nonconstant bubble from the
source graph, and states explicitly why both auxiliary projections
have zero derivative. It uses finite graph area only as a route to
finite physical area; it does not assert equality with the original
prelimit native energy or conservation for a full limiting building.
The upper affine rescaling is multiplication by a negative real number,
which preserves its holomorphic orientation. Actual lower and upper
labels are retained through the forward gauge, with the original
finite source offset in the frozen datum.

## Verified bibliography and precise locators

The draft uses existing actual bibliography keys `Sa99` and `RS01`,
and adds the justified boundary-removal reference `FZ15`. The original
manuscript has a `paper@FZ15` sidebar definition, but no actual
`bibitem[FZ15]{FZ15}`. The separate `bubble-fz15-bibitem.tex` supplies that
one missing entry; it is a new bibliography item, not an already existing
item. Its authors, exact title, journal, volume, year, page range and DOI
were checked against the authors' arXiv record
<https://arxiv.org/abs/1403.6139> (journal-reference and related-DOI fields).

* Salamon, *Lectures on Floer homology*, proof of Proposition 3.3,
  authored-preprint page 28, especially footnote 5:
  <https://people.math.ethz.ch/~salamon/PREPRINTS/floer.pdf#page=28>.
  The footnote states the complete-metric-space Hofer selection lemma
  for a nonnegative continuous function. Its application selects
  nearby centres and shrinking neighbourhoods with derivative control.
  Section 4.1, pages 42--43, then sets the rescaling equal to the inverse
  derivative norm, obtains derivative bound two on expanding windows,
  and retains norm one in the limiting plane. This directly supports the
  normalization used in the insertion. The primary indexed text was
  read in full at these locators; a fresh direct fetch of the old ETH
  URL currently returns 404. The mirror
  <https://www.math.utoronto.ca/mgualt/Morse%20Theory/Salamon%20floer.pdf>
  was also downloaded, but its text encoding is poor. Proposition 3.3
  itself is periodic Floer compactness and is not cited as a boundary
  removal theorem.
* Robbin--Salamon, *Asymptotic behaviour of holomorphic strips*, Lemma
  C.3, journal page 605, gives the local derivative bootstrap for the
  boundary equation. Primary journal PDF:
  <https://www.numdam.org/item/AIHPC_2001__18_5_573_0.pdf>.
* Frauenfelder--Zehmisch, *Gromov compactness for holomorphic discs with
  totally real boundary conditions*, Section 2.4, arXiv:1403.6139v2,
  page 6: <https://arxiv.org/pdf/1403.6139#page=6>. This section explicitly
  treats a punctured half-plane with its boundary on the fixed totally
  real submanifold, as well as a punctured plane, assuming finite energy
  and confinement in compact target and boundary sets. It establishes
  removal at the puncture. Conformal inversion brings the point at
  infinity in our extracted limit to that local case. The actual lower
  and upper labels are proper Lagrangians, so their preimages of the
  retained physical compact set supply the required boundary confinement.
  The readable primary text was checked directly, including its
  finite-energy and confinement hypotheses; no periodic-only result is
  being used for disc compactification.

The external references supply the standard analytic methods. The
specific parameter classification, graph embedding, two product labels,
actual physical readout and exact vertical-area calculation are supplied
by the source-level deduction and its checked local Lean donors.

## Live ownership, 11 December 2026

Read-only GitHub searches returned no open issue or PR claiming
`parameter-bubble-extraction`, including an exact action-name comment
search. Open PRs matching “bubble” concern existing class conservation
and ordinary given-limit work; they are outside this extraction action.

Issue <https://github.com/gexahedron/unit-vector-flows-lean/issues/305>
explicitly reserves `parameter-unbroken-convergence` for session585b.
That route is therefore left with its existing owner. The same issue
explicitly says that H bubble extraction, full class/index and topology
tasks remain separate. Our extraction deduction does not claim their
unbroken-convergence, disc-coverage, nonlinear or physical-jet work.

The live PR matches included #292 and #297, both draft original
class-conservation/forest contributions; neither claims this varying-H
concentration extraction. Issue243 and its current comments concern
the already attributed composition preglue, not this bubble action.
No claim or other message was posted by this child agent.
