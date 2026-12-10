# Independent source review: one common parameter with retained readout geometry

**SOURCE/API/MATHEMATICS REVIEW: PASS. UNCOMPILED; NO KERNEL OR FULL-ACTION ACCEPTANCE.**

## Exact scope and independence

This review concerns the root-authored
[NativeSelectedContinuationRegularityReadoutPaper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/f9691f0cf20b22a9636b25900da09c86de7cd0a0/docs/research/continuation-readout-retention-6e96/selection-candidate/JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutPaper.lean)
and [paper-selection.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/f9691f0cf20b22a9636b25900da09c86de7cd0a0/docs/research/continuation-readout-retention-6e96/selection-candidate/paper-selection.md).

| Binding | Identity |
|---|---|
| Integrated research commit | `f9691f0cf20b22a9636b25900da09c86de7cd0a0` |
| Integrated tree | `f511c7a2a78611ae7942bea6f1f54c115e7d3919` |
| Paper candidate | 178 lines; SHA-256 `5b9e1953f1e7713ee5d854e46818bca7f49a6a92e69262bac7d5a4bc7172635a` |
| Paper selection note | SHA-256 `644f27117a7c0faccb2f51ab06a5924fa9e22b04ea7a1052bb017b36f8ca2201` |
| Original production revision | `12c328d9fde7d002071c04dbacc8672493899ad8` |
| Original Paper source | SHA-256 `ea41dbd118f49144389421bf086fd2a7de0f87168e071e2b0fcfaaf15bfa15db` |
| Original common-selector Global source | SHA-256 `a7d40101a5a098bc6c3964896f7bc8723ba17845d8ddc8d01bf6629b5b8ccf0a` |
| Integrated stronger moving source | SHA-256 `00b1b84a11511d7bcd33facdba4fc2b8ec230a1be9e78855315e6494928e95ea` |

The reviewer did not author the Paper assembly. The reviewer did author its
five nonmoving adapter modules; their independent implementation review is the
root's separate responsibility. Here their frozen interfaces and same-witness
forgetful bodies were checked as dependencies of the new Paper assembly.
The moving adapter was authored by a separate agent.

All five integrated nonmoving adapter Git blobs match the immutable
`61add3a3a5d8a4a6017a0d33513f0e074d295316` checkpoint exactly.
The integrated moving source matches its separately frozen
`2aad3c31da43faa8beee1b35194766866309355c` source byte-for-byte.
No compiler, audit, or workflow was launched for this review.

## The original problem type and all nine cases

The candidate imports the original production Paper module. It does not
redeclare PaperContinuation or introduce a second problem type.

The complete new predicate reduces to the complete original PaperFamilyRegular
definition after reversing only the stronger family predicate names. Its
match has exactly the original nine constructors and original arguments:

| Original constructor | Stronger branch and data retained |
|---|---|
| ordinary | Original Pminus, Pplus, stage s, family K, weight delta and auxiliary c |
| compactPhysical | Original end index i, physical family K, physical fixed lower and upper branes |
| compactFinal | Original final family K and actual final-time moved lower brane |
| ordinaryToIncoming | Original ordinary P, stage s and forward compact family K |
| incomingToOrdinary | The reverse original family with the same endpoint presentations |
| selectedCompact | Original pminus, pplus, end index i and family between their literal Q.data endpoints |
| ordinaryToSelectedIncoming | Original P, s, selected endpoint parameter p and family K |
| selectedIncomingToOrdinary | The reverse family with the same selected endpoint p |
| selectedMoving | Original s, selected p and b, direction encoded by K, and the same retainedData hQ W p s b |

Every branch uses the identical c supplied to PaperFamilyRegularWithReadout.
No branch chooses its own auxiliary parameter. The moving predicate omits the
edge-nonmembership proof and direction from its match-pattern variables in
exactly the same way as the original predicate: the direction is still indexed
by K, while the nonmembership proof remains available to the residual theorem.

There are exactly nine cases in each of the definition, forgetful proof, and
residual proof.

## Complete command comparison

The following four complete declarations, including both statements and proof
bodies, were mechanically compared to the original production Paper source:

1. PaperFamilyRegularWithReadout.
2. residual_paperContinuation_regular_withReadoutGeometry.
3. exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open.
4. exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_ball.

After reversing only the intended stronger predicate/theorem names, each is
identical to its original declaration modulo whitespace. The shared section
variable context is also unchanged. This verifies the full original argument
order and hypotheses, not just a paraphrase of their conclusions.

The new source contains one definition and four theorems. The extra theorem
is the explicitly casewise forgetful implication.

## Residual calls and implicit proof binders

The residual proof extracts hOrd and hCyl from the exact same projections of
the original packet weight. It uses the same family stored in each constructor.
Its stronger calls preserve the original orders:

| Branch | Residual call arguments |
|---|---|
| Ordinary | `G φ hOrd Pminus Pplus s K` |
| Physical and final | `G φ edge hRef Up hUp hR a i hCyl hQ K` |
| Incoming directions | `G φ edge hRef Up hUp hR a hOrd hCyl P s hQ K` |
| Selected compact | `G φ edge hQ W hWeight pminus pplus i K` |
| Selected incoming directions | `G φ edge P s p hQ W hWeight K` |
| Selected moving | `hQ W s p b ordinaryAxes F aL hWeight he K` |

The nonmoving wrappers retain the original include/omit controls that determine
these arguments. In particular, the incoming residuals keep hOrd and hCyl;
the selected incoming residuals omit those ambient section premises and derive
the needed spectra and rates from hWeight as before.

In the moving branch, the exact constructor field he is passed to the stronger
moving residual theorem. Its implicit forward parameter is inferred from the
same K, whose dependent type includes the original direction, buffered window,
selected datum, family, and boundary track. The source makes no replacement
choice of any of those indices.

The inherited R, hR, smallness Fact, Q, hQ, W, axes, ordinary family parameters,
weight and typeclass context are the same as in the original assembly.
No extra finite-dimensionality, end-jet, frame-bound, regular-member, or
local-cover premise appears in the Paper theorem.

## Same-c and same-C/x forgetting

The forgetful theorem is an implication at a fixed problem, delta, and c:

`PaperFamilyRegularWithReadout ... problem delta c →
PaperFamilyRegular ... problem delta c`.

It performs case analysis on that same problem and invokes the corresponding
family-level forgetful theorem. All nine applications match the source
interfaces and their argument order.

The eight nonmoving forgetful theorems have no weight, end-jet, spectral or
EndMembers premises. They introduce the original input, output and u, then
apply `(h input output u).toNativeRegularAt`. The moving forgetful theorem
uses precisely the same proof pattern.

The underlying NativeRegularAtWithChart implication retains the original
existential C and x and removes only Property C. It preserves state-domain and
core membership, the actual physical-map equality, section zero, Fredholmness,
the original index comparison, and surjectivity of the actual state derivative.
No existential chart or state is chosen again in the Paper forgetful proof.

For the first five branches the explicit context arguments match the
nonmoving family interfaces. For selected compact, the endpoint parameters,
index and K are inferred from h; for selected incoming the explicit P, s and p
are retained. For moving, hQ, W, s, p and b are passed explicitly, and K,
forward, delta and c are inferred from the same h. No input is silently dropped.

## One upstream common-parameter choice

There is exactly one direct call to
`exists_commonRegularParameter_mem_open` in the source. Its Regular argument
is the strengthened paper predicate, and its residual premise is the stronger
casewise theorem at each originally supplied problem.

The imported generic selector requires only a countable index type, the
residual predicate for each index, and the same nonempty open set. Its original
proof intersects those residual conditions and chooses one point in that set.
The candidate supplies precisely those inputs.

The ball theorem calls the new open-set theorem once with the original
`Metric.ball centre r`, `Metric.isOpen_ball`, and
`Metric.mem_ball_self hr`. It does not choose a parameter separately in
each branch, reduce r, or choose a second parameter after the open-set result.

The collection problems is fixed before this call. Every constructor still
stores the original continuation family K and all selected endpoint members.
This is a prospective strengthening of the one upstream selection. It supplies
no implication from an arbitrary old weak chart or an already chosen weak
regular parameter to a geometry-retaining witness.

## Documentation and limits

The accompanying paper-selection note accurately describes the nine original
cases, unchanged problem type, single generic selection, same-witness
forgetting, and prospective-use boundary. Its statement/proof comparison and
one-definition/four-theorem count agree with the independent source checks.

No mathematical mismatch was found at this bounded interface. The result is
data retention through the existing selection argument; it introduces no new
analytic premise and requires no manuscript change for this step.

All candidate implementations, including this assembly, remain uncompiled
research sources. This review does not certify elaboration, actual exported
types, generated declarations, axiom sets, or executable evidence. It does not
supply preglue correction, cutoff operator estimates, a two-sided parametrix,
or the uniform inverse for the full one-phase slice. The full continuation
sliced-inverse action remains Open.
