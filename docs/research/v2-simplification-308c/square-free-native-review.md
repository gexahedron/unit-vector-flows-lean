# Independent audit of the strip-count endpoint without stage square-zero

Audit date: 9 December 2026. Baseline: `gexahedron/unit-vector-flows-lean` at `3367d65f2473ad7ed8255f26ec801dfd400715b0`. The additive `RawStripExactness.lean` and `RawFiniteStageCountEndpoint.lean` files being prepared by the mathematical agent were also read in the shared checkout. No source, status, dependency record or layout was modified by this review. This is a mathematical/source-contract review, not a fresh Lean execution.

## Verdict

**Go for the mathematical reduction.** The graph argument only needs the property

\[
   \ker d\subseteq\operatorname{im}d.
\]

The triangular implication needs the off-diagonal identity `dU ∘ a + a ∘ dW = 0`, and the continuation retract needs two intertwining identities and one composition homotopy. Neither argument uses a diagonal square-zero identity. Consequently the actual strip-count matrices at ordinary graph stages need not first be made into complexes. Ordinary index-two compactifications with minimal-disc boundary can be removed from the main route; the local four-generator square identity remains.

**Do not claim the reduced geometric witness has been constructed.** The main fixed-continuation and parameterized-continuation compactifications, their class/index attachments and their gluing remain Open. Independent ordinary end data also require actual counted one-sided continuation retracts. Two intertwiners alone do not suffice. The audit found the corresponding compact round-trip *data* already in source, so this is not a request for a new analytic framework, but the counted compact round-trip application must be stated and supplied.

The active target closure already excludes the 502 unrelated catalog nodes. Their removal would not reduce the actual target work. Most savings here come from narrowing a family of existing contracts from “local S and every ordinary P(s)” to “local S,” rather than merely deleting graph nodes.

## 1. Algebraic audit

The baseline [`TwoBlockAcyclicity.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/TwoBlockAcyclicity.lean) defines

```lean
def Acyclic (d : M →ₗ[K] M) : Prop :=
  ∀ x, d x = 0 → ∃ y, d y = x
```

There is no square-zero field. The old triangular lemmas take the stronger hypothesis `D (D p) = 0` only to obtain a closure fact involving the off-diagonal map. The new proofs correctly replace it by the cross identity.

For `D(u,w) = (dU u + a w, dW w)`:

* If `dW w = 0`, then the cross identity gives `dU(a w) = 0`. A primitive `dU u = a w` makes `(-u,w)` a D-kernel vector, and a D-primitive projects to a dW-primitive of w.
* Conversely, if `dU u = 0`, a D-primitive `(p,q)` of `(u,0)` has `dW q = 0`. Choose `dW z = q`. The cross identity gives `dU(a z) = -a q`, so `p-a z` is a dU-primitive of u.

The third triangular implication, from both diagonal primitive properties to the total one, also uses only the cross identity. It is not needed for the particular sphere-to-torus step, but the new proof is consistent.

The existing [`EdgeReplacement.ChainRetract.acyclic`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/EdgeReplacement.lean) already has the desired strength. `ChainRetract d d'` contains

\[
 d'i=id,\qquad dp=pd',\qquad
 \operatorname{id}=pi+dh+hd.
\]

For `dx=0`, take a d′-primitive y of i(x); then `p(y)+h(x)` is a d-primitive of x. This uses no squares. Its source name “ChainRetract” is historical; outside a square-zero context the paper should state its displayed operator identities rather than call the vector spaces chain complexes.

The new `RawFiniteCountWitness` removes exactly the `square` field from `FiniteCountWitness`. Its same-native-carrier base contradiction, stage induction and empty terminal carrier argument are mathematically valid. They preserve the original `StageCounts`, integral exponents and terminal Hamiltonian convention. The new theorem is an implication from an actual `EdgeComparison` witness; it does not manufacture that witness.

## 2. Native cross-block identity has no hidden ordinary square

The decisive baseline theorem is [`selected_incoming_offDiagonalIdentity`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/NativeCylindricalWeightedOffDiagonalIdentity.lean). Its explicit geometric inputs are the same retained member selection `S`, the same stage and member parameter, `SelectedStageParameterRegular`, and `SelectedIncomingCompactification`. Its conclusion uses the original full incoming rigid carrier, the original weights, the actual chord-sum equivalence and the literal three matrix blocks. It proves

```lean
dU.mulVecLin.comp aUW.mulVecLin +
  aUW.mulVecLin.comp dW.mulVecLin = 0
```

There is no `dU²=0`, `dW²=0`, ordinary disc count, ordinary potential, or ordinary disc-collar premise.

Its source calls `selected_incoming_faceWeights_zero`, then the finite-sum matrix lemma `offDiagonal_comp_eq_zero_of_pair_sums`. The former uses the actual cross-block compactification, local constancy of the original labelled class, and the original two-strip limiting weight identity. Its final selector `select_originalPacket_regularCylindricalMembers_weighted_identity` calls the already proved same-member compactification selector once and retains all selected witnesses.

The geometry is precisely the bubble-free argument needed for the weaker algebra. A bubble costs at least two units of Fredholm index. For a full-index-two cross-block sequence, the source-minus-chain energy/index identity forces the remaining chain's total index to be nonpositive. Every regular nonstationary autonomous level has positive index, every stationary level has index zero, and distinct exterior end fibres force at least one nonstationary level. The contradiction excludes concentration. There is no need to glue a disc that has already been excluded.

The audited source chain includes:

* `NativeCylindricalWeightedOffDiagonalIdentity.lean`;
* `NativeCylindricalWeightGraphSum.lean`;
* `NativeCylindricalWeightMatrix.lean`;
* `NativeCylindricalIndexTwoBoundarySelectedGraphCompact.lean`;
* `Unconditional/CrossBlock/{Interface,Exclusion,TotalIndex,CrossIncoming}.lean`;
* `Unconditional/CylindricalEndBlocks/{Main,IsolatedBridge}.lean`.

The complete diagonal-block carrier identifications in `selected_regular_endBlocks_isolated` include identical input/output chords, via the even self-index argument. Thus removing ordinary square-zero does not reopen a diagonal-finiteness gap.

## 3. Fixed continuation identities are square-free, but not yet proved

The current native continuation construction distinguishes finite counts, the one-dimensional boundary identity and the final intertwiner. This is the right architecture for the reduction.

| Actual action | Needed geometric dimensions | Does its contract require ordinary square-zero or ordinary disc gluing? |
|---|---|---|
| `continuation-maps--finite-counts` | Fixed-K index zero | No. It needs energy, extraction, regularity and exclusion of breaking/bubbling on this carrier. |
| `continuation-maps--one-dimensional-compactification` | Fixed-K index one | No. Boundary is one index-zero K-component and one autonomous index-one component. |
| `transverse-test-image--continuation-boundary-count` | Same index-one K fibres | No. It needs their native compact one-manifold, class constancy and product weights. |
| `cylindrical-comparison--comparison-chain-maps` | Reads the same boundary cancellation | No. Its conclusion is `ΦK ∘ Din = Dout ∘ ΦK`. |
| `transverse-test-image--independent-weighted-map` | Compact fixed-boundary comparisons | No. It reads the same boundary cancellation after identifying the retained endpoint matrices. |

A fixed-K solution has no translation quotient. Surjectivity implies state index at least zero. If an index-one K configuration had a bubble of Maslov contribution at least two, its principal continuation remainder would have index at most −1, contradicting regularity. Autonomous nonstationary end pieces have index at least one. This leaves exactly the stated broken configurations.

The corresponding actual geometric attachments remain Open: in particular `cylindrical-comparison--actual-index-attachment`, `continuation-maps--chain-index-identity`, `continuation-maps--level-class-conservation`, the index-one level classification, and the native breaking collars. One cannot read these desired identities off the existence of regular continuation data.

The already proved `PaperContinuation` type and `PaperFamilyRegular` in [`NativeSelectedContinuationRegularityPaper.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean) include ordinary-to-selected-incoming and selected-incoming-to-ordinary compact families, selected compact endpoints, and both selected moving directions. They do not assume any square-zero theorem. A single parameter can be selected in a prescribed ball for a countable collection fixed in advance.

### Endpoint compactness does not import ordinary index-two disc collars

The apparently broad `continuation-analysis--endpoint-compactness` action is, in its actual proved form, compactness of the autonomous **rigid** endpoint fibres. [`FixedCompactOrdinary.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Unconditional/ContinuationEndpointCompactness/FixedCompactOrdinary.lean) derives this directly from whole-carrier ordinary isolated-fibre finiteness. `FixedCompactPaperPairs.lean` combines the ordinary and selected compact endpoint finiteness for both directions, preserving the actual collars and complete chord paths. It does not construct or require the ordinary index-two disc-bubble compactification.

The ordinary whole isolated-fibre finiteness theorem itself uses index-one source sequences. Its proper-stage concentration argument excludes bubbles, and its base-stage branch transfers the original finite local trine carriers through the literal product datum. It does not use a local trine square-zero identity, and certainly not all-stage squares. Keep this theorem and its regularity/index/energy prerequisites.

## 4. The one required homotopy has the same independence

The geometric homotopy count uses fixed-parameter index −1 with one parameter; its boundary identity uses fixed-parameter index zero with one parameter. Removing a bubble of Maslov contribution at least two leaves principal expected dimension at most `−2+1 = −1`. The relevant regularity is surjectivity of the *state-plus-parameter* derivative on the same retained family. The correct boundary terms are the identity, the two selected continuation maps composed, and the two autonomous-end breakings giving `Dh+hD`.

The current `continuation-homotopies--index-zero-boundary-classification` contract explicitly makes exactly that classification. It uses no stage square, but its relative class conservation, actual state-index relation, parameter regularity, identity-face operator identification, and composition/end-breaking collars remain necessary. The opposite round-trip identity is not needed when only the displayed retract direction is consumed.

The graph proof does not need Floer cohomology to phrase this step. It can say that the two maps intertwine the strip-count operators, and that their composition differs from the identity by `Dh+hD`; therefore the primitive property transfers. This avoids silently assuming that `im d ⊆ ker d`.

## 5. Important endpoint adapter: independently selected data

The incoming triangular operator is built over the actual selected end data `Q.data pStar`, while the endpoint witness uses one coherent ordinary family `P.data s`. The outgoing end is also a prescribed Hamiltonian image, whose geometric transport and coefficient normalization must be retained. Merely having a map from P to Q which intertwines the operators does **not** make their primitive properties equivalent.

For exactness transfer, it is sufficient to construct the required direction of a counted compact continuation retract, just as for the moving cylinder. The existing native files already contain suitable data-level constructions:

* [`NativeRelativeContinuationCompact.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/NativeRelativeContinuationCompact.lean): actual `compactRoundTrip`, the identity member, the original end collars and translated composition windows;
* [`NativeRelativeContinuationCompactRelative.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean): `selectedCompactRelativeData` for the two supplied selected members, exact identity at zero parameter and exact ends;
* `NativeRelativeContinuationSectionCompact.lean`: completed section construction;
* `NativeRelativeContinuationCompactCurvature.lean` and `...CompactCorrectionBound.lean`: the same-neck uniform curvature control.

These are not a proved count-homotopy theorem. The detailed blueprint homotopy contracts mostly quantify the moving cylinder round trip; the compact fixed-boundary use should be made explicit when narrowing the proof. It uses the same bubble-free index ranges, so it does not reinstate ordinary disc gluing.

There is also a useful interface choice. The old `EdgeComparison dP_sphere dP_torus` asks for a strict triangular operator on the P-end spaces. The geometry initially gives the strict triangle on Q-end spaces. To establish the desired primitive implication one can retain the auxiliary Q-native matrices and their actual P–Q one-sided retracts, apply the triangle argument there, and transport the primitive property back. This avoids demanding an unproved strictification of a triangular operator along independent homotopy equivalences. The new theorem retaining the old `EdgeComparison` is sound and conservative; it should not be described as having solved this remaining geometric assembly problem.

For example, write S and T for the ordinary sphere and torus matrices, U and W for the two actual incoming diagonal matrices, C for their actual triangular total matrix, and O for the actual outgoing matrix. It suffices to retain concrete counted retracts giving

\[
 E(S)\Rightarrow E(U),\quad
 E(S)\Rightarrow E(O),\quad
 E(O)\Rightarrow E(C),\quad
 E(W)\Rightarrow E(T),
\]

where `E(d)` means `ker d ⊆ im d`, together with the cross identity for C. This uses no matrix-square theorem. These arrows must be obtained from the appropriate actual operator maps and one-sided homotopies, not supplied as unexplained implications.

## 6. Exact removal and narrowing candidates

### Directly unnecessary mathematical actions

The following ordinary-stage actions cease to be prerequisites of the main graph implication after the endpoint and comparison are switched to the weaker algebra:

* `pair-square`: all ordinary stage matrices square to zero;
* `pair-square--curved-identity`: the full ordinary-stage curved boundary identity;
* `pair-square--same-family-potential-cancellation`: cancellation of the ordinary-stage curvature.

Local `pair-square--local-height-curvature` and `pair-square--local-height-zero` remain. The local matrix proof currently extracts diagonal entries of D², precisely where disc bubbles cannot be excluded merely by distinct exterior ends.

Deleting just the two explicit `pair-square` prerequisites of `target` and `cylindrical-comparison` from the baseline graph makes six nodes unreachable: the preceding three, `antidiagonal-maslov`, `edge-curvature`, and `edge-curvature--no-index-two`. This is a mechanical graph result, not a blanket recommendation to discard the mathematical antidiagonal Maslov/area facts: independent trace monotonicity and character restrictions must still be checked where used. No status change follows from this hypothetical calculation.

### Restrict the entire ordinary index-two boundary construction to S

The following current families of contracts can be restricted to the originally selected local trine datum S, with the original weight, four full chord carriers, original native quotient and coefficients:

* `face-list`, `face-list--disc-limits`, and the corresponding broken/minimal-disc face classification;
* `ordinary-low-dimensional-compactification`, `--boundary-topology`, `--boundary-parity`, `--finite-faces`, `--limit-uniqueness`, and their actual boundary/interior comparison clauses;
* the **disc branch** of `strip-gluing`, and `strip-gluing--disc-end-acceptance`;
* `face-pregluing--disc-slice-inverse`, `--disc-coherent-corrections`, `--disc-coherent-smooth-recovery`, `--disc-coherent-physical-equation`, `--disc-coherent-finite-energy`, and `--disc-corrections`;
* all `collar-coverage--disc-*` correction, native continuity, injectivity, local fullness, coverage, convergence and same-Sobolev-realization clauses;
* `pair-square--boundary-weight-identity` and `pair-square--disc-boundary-weight`, insofar as they only feed the local square after the ordinary square is removed.

This is the main reduction. The unconstructed face inverse and correction must now be proved only for the fixed six-dimensional target `(S²)^3` and its local finite face carrier, rather than uniformly for all graph stages and arbitrary ambient graph size. Existing generic analytic results and existing proved stage constructions remain available for reuse; no Lean source needs deletion.

Stage-specific index-two actions such as `ordinary-low-dimensional-compactification--base-index-two-breaking` are then candidates for removing from the chosen proof entirely. `--stage-index-two-breaking`, the proper-stage critical-disc shape/attachment family, and the ordinary-stage branch of nodal disc inverses likewise need no new work for this endpoint. Some are already proved, and some underlying lemmas also serve index-one compactness or continuation index/energy work; preserve those actual shared dependencies.

### Preserve these tasks at their full scope

* `ordinary-stage-data`, whole chord finiteness, `canonical-stage-count`, ordinary whole isolated-fibre finiteness, all required endpoint regularity and actual index identification;
* graph and trace relative classes, full labelled evaluations, original weights, product factorization and Hamiltonian transport;
* relative Maslov/area identities and positivity of every permitted disc and sphere bubble on compact and cylindrical targets;
* actual bubble extraction and class/energy accounting for fixed continuation and homotopy families. Excluding a bubble is different from avoiding its extraction/index accounting;
* actual cross-block index-two compactification and broken-strip gluing, already proved in their own cylindrical framework;
* all remaining continuation count finiteness, fixed-index energy, intertwiners, parameter homotopy compactifications and breaking/composition collars;
* the compact independent-data one-sided homotopies needed for P–Q transfer;
* the local trine disc potential calculation and local square identity over the universal coefficients.

The generic ordinary two-strip gluing library may still be useful as an analytic engine for continuation end-breaking, even if its standalone all-stage index-two compactification is no longer a main theorem. Do not equate loss of a catalog conclusion with permission to remove every imported lemma used in another construction.

## 7. Mechanical dependency check and limits of the result

The baseline catalog has 1,293 records; the prerequisite closure of `target` contains 791. Of the 502 outside records, 41 are Open and eight Conditional. These were already outside the actual chosen target proof.

A breadth-first dependency search found no path from any of the following active actions to `pair-square`, ordinary index-two compactification, ordinary disc collars or ordinary disc corrections:

* `cross-block-equation`;
* `cylindrical-comparison--comparison-chain-maps`;
* `transverse-test-image--independent-weighted-map`;
* `continuation-homotopies`;
* `canonical-stage-count`;
* `continuation-analysis--endpoint-compactness`;
* `end-blocks`.

The only active comparison path found was the explicit aggregate edge `cylindrical-comparison → pair-square`. This mechanical observation was cross-checked against the actual native cross-block theorem, the actual retained continuation regularity and endpoint compactness statements, the compact round-trip source, and the actual continuation/homotopy contracts.

It does not prove that every future implementation of the Open continuation actions will automatically avoid unnecessary ordinary square assumptions. Those implementations should use the index-remainder and native-boundary arguments described here, and their final theorem types should expose the same selected data and omit unrelated square or ordinary disc-collar hypotheses. The evidence supports a smaller proof architecture; it does not claim that its still-open analytic constructions are finished.
