# Author source and mathematical review: actual residual-aware splice covariance

Status: **UNCOMPILED RESEARCH SOURCE. Independent review pending. No compiler
acceptance, production integration, contribution-manifest change or workflow
activation is claimed by this checkpoint.**

This package belongs to the existing continuation-maps--breaking-sliced-inverse
action (#213). It is a bounded continuation of the retained-readout work. The
first four source files are byte-for-byte the stable snapshot at
b9f7bbdd6471de7aa3dad47fe0bbb2fe03cc9771; the last two complete its reader bound and
actual splice application. It introduces no new axiom, sorry, admit, unsafe
declaration, partial definition or replacement geometric witness.

## What is now proved in the candidate

Let C be the original completed physical section of the original ordinary
endpoint strip, W the actual retained preglue frame at an admissible neck, and
xi the original coordinate recovered through the same Q. Write M for the
ordinary-to-preglue frame field and N for the opposite field. At the actual
recovered point these are the literal compositions of the original native
frames, and are mutual inverses.

The candidate establishes the complete raw coefficient identity

    L_pre(j) =
      M(z) L_ord(z + (shift, 0), xi(z), D_t xi(z), jet(N)(z,j))
      + E_pre(z)(j_value)
      - M(z) E_ord(z)(N(z)(j_value)).

Here L_ord is the original four-term finite coefficient, including the
derivative of the principal coefficient in the fibre direction applied to
the current transverse state derivative. The longitudinal raw slot is
retained as well. E_pre and E_ord are the derivatives of the actual auxiliary
Gram readers in the fibre direction, applied to the actual ambient residual.

The main geometric premise at this stage is exactly the full local physical
source germ returned by the earlier actual recovery theorem. A pointwise
map equality alone is not substituted for that germ. The covariance proof
derives local smoothness of the fields, equality of their vertical images,
and equality of their physical variation fields. It does not assume any of
these targets or a coefficient-conjugacy theorem.

The last file applies this result to both literal production preglue
families. It proves, for constants fixed before every sufficiently large
admissible neck R,

    ||L_pre(j) - M(z)L_ord(..., jet(N)(z,j))||
      <= B exp(-rate R/2) ||j||,

where rate is positive and strictly larger than the original weight delta.
The negative ordinary source shift is +R and the positive ordinary source
shift is -R. The continuation preglue stays on its original source.

## Why the nonzero reader terms are necessary

The preglue is not a native solution in its splice window. If a residual is
read in a moving frame, differentiating the readout has two terms:

    D(reader * residual)
      = reader * D(residual) + D(reader) * residual.

The production tube-family proof at an actual zero omits the second term by
using its zero equation. The first file repeats that genuine product-rule
argument while retaining the actual residual value. It then compares two
tube families that have the same physical source and variation germs. This
yields the plus preglue correction and minus transported ordinary correction
shown above. A claimed exact conjugacy with both terms deleted would require
an additional zero equation and would be invalid for these splice states.

No paper correction is inferred from this observation. The proof must
supply this analytic estimate when formalizing the paper's gluing argument;
the present package records that estimate rather than treating the preglue
as an exact strip.

## The two ambient readers are deliberately distinguished

The retained preglue construction uses
cobordismFixedBoundary_smoothLeftInverse. The ordinary spatial construction
uses its specified round-graph Hilbert identifications for spatialGramLeftInverse.
Their extensions to all ambient vectors are not automatically identical.

The auxiliary tube calculus uses the same smoothLeftInverse construction
for both tubes. The existing production range lemma therefore applies.
The physical-tube bridge proves that this auxiliary reader returns the
literal native frame on physical tangent vectors. It then identifies the
entire nonlinear residual with the native pair residual on the original
fibre ball. The actual ordinary and preglue coefficient derivatives are
obtained by differentiating those native residual germs. Thus the literal
ordinary coefficients are preserved even though an auxiliary whole-ambient
reader has been used in the proof.

The reverse finite field N remains the original ordinary spatial reader
composed with the preglue vertical derivative. On the physical germ it is
the actual inverse frame composition. No assertion identifies its arbitrary
ambient extension with the common-metric reader.

## File responsibilities

1. TubeHamiltonianResidualCovariance defines the reader residual coefficient,
   proves the full product rule in a C2 tube, and compares two literal tube
   derivatives with both correction terms present. Its hypotheses are local
   smoothness, ordinary finite-dimensional derivative certificates, equal
   physical source and variation germs, injective vertical derivatives and
   equal vertical ranges. The concrete files discharge these geometric
   hypotheses from the retained data.

2. SpatialTubeAmbientPairJet uses the actual physical tube composed with an
   ambient embedding and an affine source shift. It derives full local
   smoothness and the literal horizontal and vertical derivatives, proves
   the reader/frame identity, and identifies the nonlinear native pair
   residual on the whole original fibre ball. It also differentiates the
   raw three-slot coefficient residual to obtain the full four-term symbol.

3. NativeContinuationPreglueOrdinaryAmbientJet specializes the compatibility
   identities to the actual sphere-product ambient structure and height
   field. It reuses production completedSection_coefficients_eq_pair for
   the original ordinary chart. The preglue uses its actual principal_native
   and zeroth_native fields and the original continuation plateau equality.
   Both coefficient identities hold on the whole respective original balls.

4. NativeContinuationPreglueOrdinaryResidualCovariance derives local
   smoothness of both finite frame fields on the original ordinary ball,
   identifies the physical vertical derivatives with the finite ones, and
   proves the two physical variation identities. The raw variation jet is
   realized by an affine test field, so the identity holds for every raw jet,
   not merely for a preferred family of variations. The same physical source
   germ supplies the full first-derivative comparison.

5. NativeContinuationPreglueOrdinaryReaderCorrectionBound identifies the
   preglue ambient correction with the already retained physical reader
   correction and proves the ordinary ambient residual at the recovered
   full jet is the same physical continuation residual. Compactness bounds
   the fibre derivative of the ordinary common-metric reader. It obtains a
   combined estimate with factor 1 + ||M(z)|| ||N(z)||. These frame norms are
   derived uniformly in the final file; no new neck-uniform bound is assumed.

6. NativeContinuationPreglueOrdinarySpliceCovariance instantiates the result
   on the actual negative and positive frames. It retains the same Q and all
   the earlier recovery, actual-frame, inverse, local smoothness, source
   first-jet bound and exponential drift certificates, adding the new full
   coefficient covariance error estimate.

## Exact use of original input data

The original height identity

    P.hamiltonian = (mixedStageRoundData axes).hamiltonian

is explicit. It is used to identify the ambient height field with the
original pair Hamiltonian field. It is not inferred from regularity.

The actual continuation datum K is identified with P only where its
ExactOnStripData certificate says so. The final application takes that
certificate directly from T.preglue_at.at_length R hR.splice_exact, on the
literal negative or positive splice interval. These certificates quantify
over every target value, so the fibre residual germs and their derivatives
are legitimate at the displayed source point. No global replacement of K
by P is made.

The original W.tube_radius, A.readout_tube, A.readout_injective,
A.readout_injective_ball, A.featureSet, A.backgroundSet, the actual features
and native coefficients all remain unchanged. On the ordinary side the
same C, C.frame, C.tube, C.compactTube_eq, original background and original
coefficient maps are used. The original weight indexes every section and
tube throughout.

The regional compact estimate chooses an auxiliary positive radius
r <= C.tube.radius/2 inside a compact domain of the finite coefficient
reader. This is an estimation threshold only. The actual recovery
certificate remains membership in the full original C.tube.radius ball,
and the tube is never replaced or shrunk. The actual original displacement
and its full first derivative decay, so the estimation condition follows
for sufficiently large R.

Finite dimensionality of the feature space and chord coordinate space is
the same specialization used by the earlier actual off-centre package.
It supplies the compact closed balls and the proper jet-space instance.
No comparison estimate is smuggled into these instances.

## Constants and rates are genuinely prior to the neck

The preglue reader derivative bound comes from the fixed compact feature
carrier at zero displacement. The ordinary reader derivative bound comes
from the original compactified feature carrier times a compact fibre ball
inside its open injectivity domain. Both constants are selected before W,
the source shift, the recovered field and the neck.

The final application obtains M and N and their full source first jets
from the frozen actual off-centre theorem at the original Q. The physical
residual estimate is derived from the production matched-end-jet theorem,
coordinate_endJets in the same original chord-flow coordinates, and
exists_negative_ambient_residual_exp or its positive counterpart.

The recovery and physical estimates may return different valid positive
rates. The candidate takes their minimum; it proves this minimum is still
strictly larger than delta. This does not change Q, C, W, the weight,
Hamiltonian, chord or endpoint paths. On nonnegative large necks, the
original two exponential bounds imply the common minimum-rate bound.

If Bframe bounds the two actual source first jets and Bphysical bounds the
physical residual, the error constant is obtained from

    Breader * (1 + Bframe^2) * Bphysical.

A final maximum also retains all prior frame, state and drift bounds.
No constant is selected after an admissible R or its proof hR.

## Scope that remains open

The final statements are on the literal fixed-width splice windows, at
open-strip points. The source germ used in their proofs is a full open
neighbourhood germ; neighbouring points are not forced to remain in the
closed splice window. The package does not prove a boundary extension or a
growing-window version.

The estimate compares the preglue coefficient to the original ordinary
coefficient at its actual recovered coordinate and current transverse
derivative, transported through the actual M and N fields. The earlier
ordinary finite-coefficient package separately compares this off-centre
ordinary coefficient with the original centre coefficient. A completed
global cutoff/patch argument must combine these facts on its actual
domains and handle the original kernel and phase constraints.

There is no constructed global weighted conjugacy, translation isometry,
completed inverse, new index-zero ordinary operator or replacement
continuation regularity family. The original ordinary index-one and
translation-kernel problem is preserved. No closed-strip trace assertion is
extrapolated from the open-strip estimate.

The present source-level result reduces a concrete geometric splice
comparison to existing native geometry, elementary finite-dimensional
calculus and the production end-jet estimates. It does not by itself close
the full breaking-sliced-inverse action or make the entire Jain
formalization unconditional.

## Verification status

The six local source byte hashes were checked against the published/stored
texts. The first four stable source files remained byte-identical while
root and evidence_review began independent reading. A lexical placeholder
scan found no sorry, admit, new axiom, unsafe or partial declaration.
These are source integrity checks only.

No Lean, Lake, compiler, fresh-check command or test build was launched by
the implementation author for this package. The standalone residual-reader
dependency is separately under hosted validation at source 2a7ff96c,
run 48524213011 attempt 1; that run is not acceptance evidence for these
six new modules. The accepted RegionalReadoutJets dependency has its
separate existing receipt. Compiler acceptance of this package remains a
future root-controlled gate.
