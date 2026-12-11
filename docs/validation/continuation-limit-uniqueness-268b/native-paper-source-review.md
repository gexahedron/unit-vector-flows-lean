# Independent native and paper-family contract review

Action: `continuation-maps--breaking-limit-uniqueness`, claim #184, draft PR #186.

Reviewer: `paper_gap_review`, separate from the seven mathematical implementation authors. This is a source-contract review. No successful Lean compilation, recursive axiom transcript, imported-artifact validation, or final action acceptance is claimed here. The exact reviewed bytes are recorded in `complete-source-review-inventory.json`; a later source change requires a corresponding review update.

## Verdict at this checkpoint

**Source-level GO for the original uniqueness contract.** The seven implementation modules prove a stronger uniqueness statement on all native continuation strips with the original convergence readings. Restricting the sequence to the caller's index-one fibre therefore does not require an additional analytical hypothesis. The proposed carrier contains every allowed single-end breaking and retains the original autonomous translation quotient. Both complete middle chords and literal central continuation components are identified. All nine ordered interior/negative/positive cases are present.

The original two prerequisites can stay unchanged: `continuation-maps--index-one-broken-convergence` and `continuation-maps--unbroken-limit-convergence`. They produce the convergences whose uniqueness is established here. No compactness, extraction, regularity, collar, finite-count, or index-attachment conclusion follows from this uniqueness proof alone. Those remain the responsibility of their existing nodes.

No manuscript amendment is indicated by the inspected contract. The code must not be reported as a completed kernel proof or an action closure until the scoped compilation and independent evidence checks pass.

## Native carrier and quotient semantics

`NegativeBoundary` fixes both actual outer paths and stores the complete negative middle Hamiltonian chord, a literal `ContinuationStrip D lower upper input middle.val`, and `StripModuli middle output`. `PositiveBoundary` stores the positive middle chord, `ContinuationStrip D lower upper middle.val output`, and `StripModuli input middle`. The central component has no quotient and no nonstationarity premise. The autonomous factor is exactly the existing quotient of nonstationary strips by real source translations.

`NativeLimit` is the disjoint sum of the native interior and these two boundary carriers. It is intentionally broader than an index-zero/index-one allowed-breaking subtype. A theorem asserting uniqueness in this broader sum restricts to any such actual subtype. The present contribution does not claim that the previously absent index-restricted carrier or its compactness producer has been constructed merely by defining this broader sum.

`NegativeConverges` and `PositiveConverges` quantify over a nonstationary representative of the stored original quotient point. They require a centre tending to the correct infinity, unshifted smooth closed-strip convergence to the literal central component, shifted smooth closed-strip convergence to the autonomous component, and convergence of the original total continuation energies to the sum of those two original energies. There is no bounded-relative-centre, uniqueness, tightness, or extra mass-capture assumption hidden in these definitions.

`NativeConverges` uses convergence in the actual compactified-map space for its interior branch. It adds no energy or derivative premise to interior convergence. The full bodies of these definitions, and the complete constructor types of `FirstJetReading` and `SmoothReading`, are required audit outputs.

## The nine cases and their mathematical justification

| First reading | Second reading | Source mechanism |
| --- | --- | --- |
| Interior | Interior | Uniqueness of limits in the original continuous-map space, then literal continuation-strip equality. |
| Interior | Negative | Continuity of evaluation at a moving compactified source point forces the autonomous map to be independent of its length coordinate, contradicting nonstationarity. |
| Interior | Positive | The corresponding positive compactified endpoint argument. |
| Negative | Interior | The same negative exclusion with the two readings exchanged. |
| Negative | Negative | Equal unshifted maps give the whole negative middle chord and literal centre. Three-window original-energy accounting forces frequently bounded relative centres. Bounded-centre comparison identifies the same original autonomous quotient point. |
| Negative | Positive | The original central window and both escaping windows would exceed the exact original total-energy limit by one strictly positive autonomous energy. |
| Positive | Interior | The same positive exclusion with the readings exchanged. |
| Positive | Negative | The opposite-sign energy exclusion with the readings exchanged. |
| Positive | Positive | The same full-chord, central-map, bounded-centre, and original-quotient argument at the positive end. |

For negative/negative equality, `central_full_ends_eq ... .2` compares the entire path at `chordStart`; for positive/positive equality, `.1` compares the entire path at `chordFinish`. `Subtype.ext` transports the Hamiltonian chord itself before comparing autonomous quotient points. Comparing only the two corner values would have been insufficient; this implementation compares every value of the chord path.

The same-sign proof uses the energy equality from one broken reading and positive energy of the other endpoint component. It does not need positive central energy. The opposite-sign proof correctly uses energy accounting: equality of central maps or middle/outer chords alone would not exclude a positive-energy autonomous strip with the same chord at both ends.

`native_indexOne_limit_unique` merely applies the universal theorem to the underlying sequence of the supplied subtype `index u = 1`. It does not establish an index formula or identify an arbitrary index with a Fredholm index. This is legitimate because no index premise is needed in the stronger theorem.

## Exact original-family attachment in Paper.lean

`admissibleFamily_native_limit_unique` takes the supplied `AdmissibleContinuationFamily F`, the supplied original Hilbert parameter, the actual arbitrary lower/upper tracks, both complete outer Hamiltonian chords, and the original source sequence. It obtains the exact negative and positive tails from `F.exact_negative parameter` and `F.exact_positive parameter`. It does not select or replace the family, parameter, datum, track, frame, weight, or sequence.

The `PaperContinuation` source in `JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean` has nine constructors. Eight store a `CompactContinuationFamily` whose `.family` field is exactly an `AdmissibleContinuationFamily`. The ninth, `selectedMoving`, stores `NativeCylindricalSelectedComparison.Family`, whose `.family` field is also exactly that interface, with the original retained cylindrical datum at both ends. Consequently the universal all-admissible-family theorem applies directly by supplying each stored `K.family`, with the original parameter. No new geometric or regularity premise is inserted by that substitution.

This file deliberately does not import the large `PaperContinuation` elimination hierarchy merely to repeat nine applications of the universal theorem. The coverage here is the stronger fully quantified family theorem, together with the existing stored-field types checked in source. It should be described that way, rather than as a newly elaborated nine-constructor case-split consumer.

For the moving case, equal endpoint data do not imply equal boundary supports. The theorem leaves the negative and positive supports independent. It therefore permits the actual lower-track values at `chordStart` and `chordFinish`, and the actual fixed upper support, for both values of `forward`. Those exact track types appear in the existing `ContinuationBreakingPreglue/Paper.lean`, `SelectedMovingBreakingPreglues`; the new theorem does not collapse them.

`negativeBoundaryOfRepresentatives` and `positiveBoundaryOfRepresentatives` accept the literal matched continuation/autonomous pair, retain the whole middle chord and central strip, and apply the existing `stripPoint` to the nonstationary autonomous representative. The two coverage theorems use quotient surjectivity to show that every boundary point has such a matched representative. They do not replace quotient equality by equality of a conveniently chosen parametrized strip. Importing the larger `BreakingIndex` preglue infrastructure solely for a record alias is mathematically unnecessary: the full raw matched-pair types are exposed directly.

## Convergence and density follow-up

The latest `Convergence.lean` and `Central.lean` were reread after mechanical source changes. The first-jet adapter now explicitly applies the continuous multilinear curry equivalence at order one, using the fact that the closed strip is a neighbourhood of an interior point. This does not shrink the original convergence contract.

The density implementation uses chart convergence within the original chart target and eventual chart membership. It does not assume the target is open in the entire model space, and it introduces no hidden `Boundaryless` model assumption. Only the finite-dimensional manifold and actual nondegenerate-form assumptions remain in the native density theorem.

## Required compilation and evidence gates

The audit source requires seven direct public imports and seven direct import-all accesses. Its inventory contains 44 required public declarations: 30 theorems, ten definitions, two inductives, and the two structure constructors exposing all convergence fields. It prints every required complete type and all ten complete definition bodies. It also enumerates every declaration by the compiler's recorded implementation origin, including private and generated declarations, and recursively rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. Originating axioms and unsafe/partial declarations are explicitly rejected.

The standalone scanner verifies transcript completeness and consistency and optionally checks the exact source-declared head inventory and records source hashes. Its synthetic positive and rejection fixtures are labelled synthetic and supply no Lean build evidence. Authentic compiler execution, exact checkpoint/cache provenance, and independent mathematical acceptance are separate gates.

Fresh compilation must include each of the seven implementations and `Audit.lean`, without accepting an existing owned `.olean` as proof that the new source compiled. The complete raw audit transcript must be retained for review; a receipt, status summary, or successful scanner over a manufactured transcript is insufficient. This source review remains provisional until those gates are met.
