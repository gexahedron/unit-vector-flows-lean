# Reconciliation with the accepted relative-family bubble extraction

Inputs: our frozen reviewed commit `092363d20` (83-page paper, TeX SHA `87441e11d087f987f5d30b7b25a97c9823fc4f9648e03e0d284a648826898b5e`) and latest main `0c258c123bd967353161a9765d81e59d5897c792` (PR #314). Read-only Git exports and mathematical/prose review; no canonical edits, builds or Git mutations.

## Proposed merged source

`merged.tex` has SHA256 `538efd249e01166b0ffd8e8d8cc89e719c2b63ed826644c2969b8f802b5385e7`.

It starts from the complete frozen 83-page edition, inserts the peer's bubble-extraction proof immediately after local equation passage and before level matching, and inserts the exact peer FZ15 bibliography item after FHS95 and before GKMRR25. Every earlier graph-energy threshold, parameter classification, compact-middle exception, weighted scale estimate, full-chord preglue, actual-operator index, phase, local branch, coordinate, class and topology argument is retained.

`merge_paper.py` reproduces this temporary-only merge from `ours.tex` and `peer.tex`. `ours-to-merged.patch` is the exact proposed source diff. `merge-review.json` records both input hashes and preservation assertions.

## Arbitrary concentrating sequences: the necessary precision

The original retired action concerns **any bounded-energy native sequence** with the same eventual positive energy concentration at a point after its original shifts. It does not supply a finite concentration set or convergence away from that set.

The peer proof uses only the algebraic parameter classification and graph construction from the local-passage argument, not the latter's small-energy derivative estimate or extracted value convergence. The proposed source now says so explicitly: first classify the neck/offset parameters along a subsequence; obtain the actual local smooth family and its exact graph equation even at a point of concentration; do not assume any finite concentration set or off-concentration convergence.

This is the only prose precision added to the peer paragraph. It preserves the same original concentration threshold hbar, actual shifts, selected members, relative parameter and frozen boundary labels. It does not replace the original concentration hypothesis by a stronger one.

## Mathematical preservation audit

* The parameter/offset classification applies to an arbitrary sequence after a subsequence. It gives the same finite-neck, comparison-window and autonomous limit regimes. Constructing the graph requires the native equation and actual boundary straightening; it does not require bounded derivatives or C0 convergence of the maps.
* Uniform bounds on the original Hamiltonian vector fields and the physical readback on the compact local graph target turn a graph derivative bound into a bound for the original energy density. Eventual positive mass in every small neighborhood therefore forces derivative blow-up approaching the concentration point.
* Hofer normalization retains derivative norm one at its normalization point and bounds derivatives on expanding rescaled windows. The interior and the two boundary cases give a nonconstant graph plane or closed half-plane; upper-boundary coordinates use a negative real scale, which is holomorphic and retains the original upper boundary.
* Auxiliary and source projections become constant in the rescaling limit. Restoring the same gauge therefore gives a physical curve holomorphic for the original limit datum frozen at the original point. A constant physical curve would force the entire graph limit constant, contradicting its retained derivative normalization.
* On the original fixed source neighborhood the graph-area density is bounded by a constant times one plus the **original** continuation density. The original energy bound and Fatou give finite limiting graph area. The shear is symplectic on each fixed physical fibre; with both source projections constant, the physical area is exactly that graph area.
* The physical image stays in the original compact target window. Removal at infinity consequently gives a nonconstant sphere or disc on the actual frozen lower Lagrangian, or on the unchanged upper Lagrangian. Lower labels are restored through the same fibre gauge; they are not replaced by the straightened labels in the physical conclusion.
* The argument asserts only extraction. Full energy/class identities, index losses, bubble exclusion and compactification are still separate required work. It does not smuggle their conclusions into the extraction step.

The new source [Frauenfelder–Zehmisch, §2.4](https://arxiv.org/pdf/1403.6139) was read directly: it gives removability for finite-energy punctured planes or half-planes whose images and boundary images remain in the stated compact sets. Applying inversion transfers that local statement to the point at infinity. The explicit current compact-image and frozen-Lagrangian conditions are the relevant hypotheses; no blanket import of that paper's full Gromov compactness theorem is used. Its publication metadata agrees with the new FZ15 item.

## Labels, bibliography and blueprint bindings

All 79 source labels remain unchanged. The list of old bibliography keys is preserved in exactly its original relative order, with only FZ15 added; the complete resulting bibliography order equals the peer's. The exact citation/margin preamble remains unchanged. FZ15 uses the peer's ordinary bibliography/citation mechanism; no new margin-note macro or selection behavior is introduced.

The peer retires `continuation-homotopies--parameter-bubble-extraction`, which was still Open in our frozen 092 branch. Preserve that new retirement and its complete original witness/prerequisite ancestry at the surviving consumers. The expected merged graph is 633 nodes / 609 Formalized / 24 Open; metadata reconciliation is owned by another agent.

No new mathematical-reference key, search phrase or TeX label is required. All 88 canonical manuscript searches retain the same legitimate text and label, but every PDF page range and manuscript hash must be rechecked after the merged build. Preserve all old bibliography keys plus FZ15; do not restore the retired bubble binding.

## Required build and prepared review

A fresh merged-source build is required: neither the old 83-page frozen PDF nor the peer's 79-page PDF represents both contributions. Root owns the only compilation worker. This reviewer does not provide a PDF or claim post-build page counts.

The temporary `reindex_review.py` is updated for the exact `0c258c...` baseline and its `proof-reduction-3282-bubble/paper/{compiled-labels,build-provenance}.json`. It checks the peer's source/PDF hashes and all 79 compiled labels without recompiling the baseline. Bibliography comparison is now ordered, not merely a set comparison. Its render queries additionally cover arbitrary-sequence extraction, constant projections/physical readback and removal at infinity. It writes only the designated temporary output directory and must be run only after root's final metadata reconciliation and new PDF/AUX/log exist.
