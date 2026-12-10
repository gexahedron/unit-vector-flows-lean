# Raw strip counts and the selected local vertex problem

Review date: 10 December 2026. Source and graph base: 74df9e63a064544001f77276fa7ed9d31d4d10c4.

## Precise reduction

The graph endpoint needs the inclusion ker(d) ⊆ range(d), and its failure, for the literal finite strip-count operators. It does not need d² = 0 at every ordinary stage. This is an algebraic fact about the original operators, not a change of count, coefficient field, generator carrier, geometric member or final graph statement.

For D(u,w) = (dU(u) + a(w), dW(w)), retain the original cross identity dU a + a dW = 0. If every dU-cycle and every D-cycle has a primitive, then every dW-cycle has a primitive: for dW(w)=0, write a(w)=dU(u), lift (-u,w) to a D-primitive, and project its lower coordinate. The other two implications follow by the same correction using the cross identity. None uses either diagonal square identity.

The checked RawStripExactness.lean proves all three implications and EdgeComparison.torus_acyclic_of_cross. EdgeReplacement.lean's original ChainRetract already transfers this inclusion using its intertwining equations and id = i p + d h + h d. On a d-cycle the final h d term vanishes; intertwining transports a primitive. This proof also requires no square identity.

RawFiniteCountWitness in RawFiniteStageCountEndpoint.lean retains exactly these original fields:

1. All original StageCounts, with full native chord and isolated-strip carriers, integral exponents and the same generic coefficient field.
2. Nonemptiness of the original base carrier.
3. Vanishing of the original base matrix.
4. The EXACT original EdgeComparison between each adjacent pair of the same selected ordinary-stage operators.
5. The original terminal Hamiltonian convention.

It omits only the square field of FiniteCountWitness. A nonempty carrier with zero operator fails ker(d) ⊆ range(d). The same edge comparisons propagate that failure. Disjoint graph supports and the terminal zero Hamiltonian would give an empty chord carrier, whose zero-dimensional module satisfies the inclusion. This is the unchanged contradiction. RawGenericFiniteEndpoint.lean then applies the original loop and cubic reductions to obtain JainFirstConjecture.

The local four-generator square identity remains necessary to prove baseZero. The exact geometric EdgeComparison remains Open. The target theorem remains Open; no geometric count witness is declared constructed.

## Scope of the remaining ordinary index-two problem

After the global curved identity leaves the target dependency closure, the remaining ordinary index-two compactification is used only for the same originally selected local vertex datum S = F.data aL. Restrict precisely eight Open contracts to S:

- face-pregluing--disc-slice-inverse;
- face-pregluing--disc-coherent-corrections;
- collar-coverage--disc-physical-jets;
- collar-coverage--disc-raw-full-convergence;
- collar-coverage--disc-slice-normalization;
- collar-coverage--disc-coverage;
- ordinary-low-dimensional-compactification;
- collar-coverage--parameter-full-convergence.

These are restrictions of universal quantifiers to the actual sole consumer. Each still uses the complete local face carrier, both boundary labels, original marked discs and attaching nodes, original positive weight and norms, full chord paths, original labelled integral class, the same correction and scale, and all required quantitative convergence and coverage conclusions. No normalized inverse estimate is weakened. No uniformity before an unbounded node assignment is added. Energy convergence is not inferred from finite energy.

The common ordinary index-one construction, all-stage/base regularity, cylindrical data, cross-block work and continuation problems are unchanged. Shared source libraries and all pruned records remain preserved.

The only removed index-two breaking obligation is the now unused base case. The already Proved proper-stage case and other unreachable Proved ancestors leave the active graph without receiving unfinished-work credit.

## Exact local recovery applications

For a fixed original local face, node and positive scale, set Q = W.trineMeasured x side b node epsilon hEpsilon. The coherent correction is an element d of Q's ORIGINAL measured source satisfying d ∈ Q.region and Q.equation d = 0.

The accepted theorem actual_trine_measured_zero_regular in CompletedTrineFaceWMeasuredZeroRegularity.lean returns, for that literal d:

- its original source equivalence and smooth-core membership;
- smooth coordinate values and physical smoothness on the entire closed strip;
- equality of the original raw weighted jets;
- the pointwise original Hamiltonian equation;
- both original physical boundary labels and both full chord paths.

It does not assume that the corrected map is already a native strip, smooth, finite-energy or centred at a solution. Thus the local smooth-recovery action and its Conditional physical-equation application need no independent producer.

The accepted theorem actual_trine_measured_zero_finite_energy in CompletedTrineFaceWMeasuredZeroFiniteEnergy.lean gives integrability of the original stripDensity of Q.map d from precisely the same regional zero. Its additional 0 < epsilonL < pi hypotheses are the existing P.local_pos and P.local_lt_pi of the selected packet. No new size choice is made. The already accepted trineFamily_finiteEnergy consumer agrees with this application.

The native strip record is assembled from those conclusions inside the existing downstream consumers. It is not a premise to the regularity argument. In particular disc-physical-jets now takes the same coherent corrections and original physical coefficients directly. Disc-raw-full-convergence takes these same two inputs in addition to its original five other inputs.

The original local-index-gluing--disc-face-index prerequisite is explicitly retained at parameter-full-convergence. It places these SAME corrected disc strips in the original index-two stratum. Omitting it would invalidate the quotient-curve construction even though the maps are smooth and finite-energy.

## Independent comparison data remain independent

The formal raw endpoint still requires the original EdgeComparison on the selected ordinary operators d0,d1,d2. The cylindrical construction can produce independently selected end operators Q0,Q1,Q2. Continuation maps between them do not prove equality of their matrices.

The paper must keep these operators distinct. If Ij and Rj intertwine dj and Qj and the counted based homotopies give

    id = Rj Ij + dj hj + hj dj,
    id = Ij Rj + Qj kj + kj Qj,

then ker(dj) ⊆ range(dj) is equivalent to ker(Qj) ⊆ range(Qj), without a square-zero assertion. This explains the geometric transfer but does not silently construct the stricter Lean EdgeComparison field. That attachment stays explicitly Open. The broader RetractedEdgeComparison redesign and its additional compact comparison producers are not adopted by this reduction.

The raw graph endpoint alone proves the graph intersection, not nonzero global Floer cohomology or nondisplaceability under every Hamiltonian image. A Floer interpretation requires its own square-zero inputs. Optional extensions of the paper require the corresponding actual geometric comparison, not equality inferred from continuation.

## Source acceptance and accounting

The raw source acceptance already exists in docs/research/v2-simplification-308c/evidence/public/hosted-eight-roots.json: run 48352296043, job 148481773777, checked merge 93b58d22d318874db2b5f31f0f68dcb401e8adef. Its original evidence reports 116 actual-origin declarations, eight origins and 36 required public heads with the standard three recursive axioms. The bounded migration rechecks the used raw source hashes against that receipt. It does not claim a new compiler run or an independent download of that historical binary checkpoint.

The local recovery sources are bound to the existing complete source audit. The original-contract reviewer inspected the exact local theorem applications and all eight restricted contracts independently.

On the pinned graph, this raw/local change alone gives 707 actions: 604 Proved, 93 Open and 10 Conditional, from 722: 614 Proved, 96 Open and 12 Conditional. Exactly three Open and two Conditional obligations disappear. Ten already Proved ancestors are pruned and are not counted as unfinished work. The original records, premises, source checks, citations and layout fragments are archived by the migration. Subsequent direct deductions are counted separately.
