# Same-carrier index-one topology and compactification: independent review

Reviewed source: PR282 commit 53dda25d40cce7f8c3a70c2c26a3207b242d930c.
Source path: JainFirst/Unconditional/ContinuationIndexOneTopology/Openness.lean.
Git blob: 8234c3405ab180339b084b5b78ddac40aab7f8e2.
SHA-256: 2088b28e9a27307008297a48d878634ad71c930960c11c901524823f12d9ebaa.
This exact file was fetched again after executor replacement and its SHA-256 matches the historical reviewed bytes.

**Mathematical original-contract decision: PASS.** Compiler, public-type, exhaustive private/generated axiom and workflow acceptance are separate gates; this note supplies no substitute compiler receipt. No saving from PR282 is included in the nine-action metadata reduction.

## Original action and exact carrier

The possible target is continuation-maps--one-dimensional-compactification. Its contract asks for the original full regular index-one continuation carrier, compact Hausdorff one-manifold compactification, and exactly the two original kinds of broken ends. A new arbitrary supplied integer function or a selected finite subset would not satisfy it.

The predicate HasRetainedIndexOneMap is the already existing exact retained witness: one original continuation chart C, a state x in its original state domain and smooth core, literal physical map equality, actual section zero, Fredholmness and surjectivity of the actual represented derivative, equality with that same chart's centre index, and index one. It is the map version of the existing Consumer.HasRetainedIndexOneWitness.

NativeFibre is the full original physical-map carrier in C(Square,M), with Square the product of the original compactified chord intervals. Native strip-map injectivity is the existing physical readout equality (other strip fields are proofs). IndexOneFibre is exactly its original HasRetainedIndexOneMap subtype. No new restriction, endpoint change, quotient of the continuation component or independent index assignment is introduced.

## isOpen_hasRetainedIndexOneMap

Start from an existing witness (C,x) at m. Set f(y) = C.sectionMap(y,a) on the original weighted source W and L = fderiv f x. The original source is complete and the target remains the original Lp space.

The source's original full tube region is open and contains x by the smooth-core inclusion. C.section_smooth gives smoothness of the fixed-parameter f there, hence operator-norm continuity of fderiv at x.

Fredholm small-perturbation stability supplies Fredholmness and the same index nearby. Surjectivity is open by the existing continuous-linear-map nonlinear-right-inverse theorem and the corresponding Neumann norm criterion. Intersect the resulting neighbourhood with the original region. No generic finite-dimensional replacement of the actual derivative is used.

FixedRegionalZeros C a maps by the accepted fixedParameterZeroHomeomorph onto an open subset of the entire NativeFibre. The open embedding transfers the selected state neighbourhood to an ambient native neighbourhood of m.

For each nearby regional zero b, the same C is retained. The physical map is a native strip by the original zero homeomorphism. C.core_of_native recovers the original smooth-core witness at b's state. Fredholmness and onto-ness hold by the state neighbourhood. Its index agrees with L, then with both the original centre comparison and the original index-one value. Thus exactly the same predicate is open.

The proof does not obtain openness only in an already selected index-one subspace, which would be circular. It proves openness in the full NativeFibre.

## indexOneFibre_locallyReal

The accepted exists_realCoordinate_of_retainedIndexOne gives an original native real coordinate at the existing point. Since the just-proved index-one inclusion into NativeFibre is open, restrict that coordinate to its inverse image in the exact IndexOneFibre. The composition of the two open embeddings is an open embedding into R on an open neighbourhood of the original point.

This is a coordinate on the full original index-one carrier, not on a newly chosen component or an abstract substitute.

## indexOneFibre_secondCountable

For the actual metric second-countable geometric targets, the full compactified square is compact and locally compact. The existing ContinuousMap second-countability instance applies to C(Square,M). Both NativeFibre and IndexOneFibre are subspaces, so they inherit second countability. The compact and cylindrical geometric targets in the original problem provide the required target hypothesis.

This theorem's explicit SecondCountableTopology M premise is not being inferred for every conceivable manifold; it is checked for the original concrete targets. Metric Hausdorffness likewise descends from the continuous-map ambient space.

## Exact map to existing FaceCollars compactification

Let I be the full original IndexOneFibre.

Let F be the two tagged dependent sums of the original full middle-chord carriers, the actual index-zero continuation components and isolated index-one autonomous translation classes at the appropriate end. Only the autonomous factor is quotiented. The continuation component remains the literal native map. The original finite-chord and index-zero/autonomous finiteness deductions give a finite F.

For each original face, use the same previously chosen corrected proper ray and its accepted open-embedding/cofinal-tail properties. A reciprocal coordinate supplies the required interval collar without changing its image or cofinal tails. No independently selected gluing family replaces it.

The interior convergence input is the original compactified-square/native topology. The face convergence input is precisely the original converse-coverage statement for the physical map, parameter, translated limits, jets and total energy. Cofinality of the accepted proper ray translates this same condition to every collar tail. One-directional closeness is insufficient and is not substituted.

Uniqueness uses the accepted original NativeLimit uniqueness theorem, for every ordered-case tag. The original face data injects into those native limits because it retains the full middle chord, literal continuation component and autonomous quotient class. End tags distinguish the two allowed breakings.

Sequential compactness comes from the original fixed-index energy/extraction, bubble exclusion and level classification, class conservation and chain-index identity, plus the same original broken/unbroken convergence statements. All those original suppliers remain in the dependency ancestry. The new openness theorem alone does not establish compactness.

Under exactly those inputs, existing FaceCollars.exists_compactification provides a compact Hausdorff first-countable half-line-chart space I disjoint union F, with I open and dense, boundary exactly F, and the prescribed original sequential convergence. This is the original compactification contract. Count/weight consequences remain their separate actions.

## Minimal elaboration fix audit

The failed first source run required only two explicit namespace resolutions:

- the norm-distance rewrite is _root_.dist_eq_norm B L;
- the neighbourhood extraction uses _root_.mem_nhds_iff.mp.

Reversing exactly those two edits in the historical fixed file reproduced the earlier reviewed source hash. The fixed source now recovered from GitHub has the same final hash above. No theorem statement, hypothesis, mathematical step or carrier changed in that fix.

The three public heads are isOpen_hasRetainedIndexOneMap, indexOneFibre_locallyReal and indexOneFibre_secondCountable. Their compiled closed public types and exhaustive axiom provenance still require their own original-artifact acceptance. A successful CI job alone is not being silently substituted for that review.
