# Reconstructed mathematical simplification

This reconstructs the latest, incomplete response in [Simplify Proof Formalization](https://chatgpt.com/c/6b197bfc-7ff4-83eb-8a5f-5ce806b91da8) from the owner's transcript and the repository's existing mathematical sources. The stopped cloud upload was not recovered. This is a new, source-reviewed reconstruction, not a claim of byte identity with that upload. The earlier square-free/retract replacement proposal is not adopted.

## The actual homotopy has two ends

Fix the original datum A, the two selected admissible comparison families and their selected parameters b+ and b-. For the moving comparison, take exactly `translatedData Kplus Kminus bplus bminus T c`. Its parameters are b± + alpha(T)c±, with alpha(T) = eta(T) exp(-T). The compact comparison uses exactly `selectedCompactRelativeData` on the two supplied selected members. These are choices made from the supplied data; no regular member is selected again.

At T=0 the datum is literally `ContinuationData.ofStripData A`, for every relative parameter. At the broken end T tends to infinity, the translated windows converge in the required local jets to the same selected comparisons, because alpha(T) tends to zero. This supplies the two ends of the inverse homotopy. There is no additional finite geometric comparison face. A finite continuation equation is not equated to an algebraic composition of count operators.

The original parameter-data record demanded that additional finite face. Its old record, and every changed contract, are preserved in the history packet. Removing that unused demand is a mathematical contract correction, not a proof of the stronger old assertion. The paper already uses identity at zero neck and the selected comparisons at the broken end; see its section 3.1 and the original source review `native-relative-continuation-contract.md`.

The checked constructors also supply confinement of the same native strips. The checked physical collar acts on the same full product, tracks and chord paths. Finally, translation invariance and the original admissible-family curvature bound give

    integral |curvature(T,c)| <= B0 + B1 ||c||,  T >= 0.

Thus, on any ball chosen before T, one allowance bounds the ordered Hamiltonian end-integral difference minus integrated curvature, at every nonnegative neck. A bound uniform over unbounded c is neither used nor claimed. No compactness of an infinite-dimensional ball or boundedness of the neck is assumed. The regular relative parameter must be selected inside the prechosen ball by the remaining regularity action.

The four formerly Open exact-constructor applications are therefore supplied by the already accepted sources. The five Conditional cap/class/Maslov/area applications had only the same selected-family attachment as blocker. That attachment is now literal, so their existing proofs apply. Parameter sections, Fredholmness, the parameter index, global regularity, compactification and gluing retain their own unfinished actions.

## Count the native boundary without the stronger acceptance bundle

For fixed original endpoints and integral class B, let I_B be the original one-dimensional native quotient and let F_B be the finite tagged carrier of actual broken pairs and marked minimal discs in class B. Tags are retained: equal full-building images never identify distinct counted ends or discard multiplicity.

For every f, retain the same native gluing collar (0,epsilon_f) homeomorphic to an open subset of I_B. Use geometric convergence only to the designated interior points and designated face buildings. The following obligations remain required:

1. interior convergence is convergence in the original quotient;
2. convergence to a designated f is equivalent to eventual membership in every tail of its same collar, for arbitrary native sequences;
3. designated limits are unique;
4. every native interior sequence has a strictly increasing subsequence with a designated limit;
5. the original interior is Lindelof and locally real, and the tagged face carrier is finite.

The existing `FaceCollars.exists_compactification` constructs a topology and half-line atlas on I_B disjoint-union F_B, with compactness, Hausdorffness, open dense original interior, and boundary exactly F_B. Boundary charts are part of its conclusion, not an additional construction. On overlaps of given native charts, transitions are compositions of homeomorphisms; no separate smooth transition or norm assertion is needed.

Now instantiate `JainFirst.PSS.BoundaryCompactification` with precisely these fixed-endpoint class fibres. `boundaryEven_of_compactification` gives even cardinality of F_B, and `classCount_zero_of_boundaryEven` turns that parity into the zero class-refined boundary count. This uses the genuine class fibre; it does not demand the all-arity `BubbleInclusiveGluing` interface. The retained `strip-gluing` action still identifies the actual labelled native ends, with multiplicity and original class, with the counted carrier. The existing positive-face equivalences are reused rather than quotienting the carrier by its building image.

`ClassFibreCollar.ofStrip` transports any supplied native open strip collar with its class identity into the polygon class fibre. Its radius and strip readbacks are literal; `passage` returns the original StripModuli point. Applying it to the supplied disc collar is not a new geometric transport theorem.

The direct boundary-counting route does not consume `NativeEndGluingAcceptance`. That stronger interface explicitly asks for an additional polygon Sobolev realization, and is preserved as an optional library interface. All original weighted estimates needed to construct the native corrections remain prerequisites. Neither the two missing Sobolev conversions nor their two already checked strip-specific support actions are needed in this full-proof route.

The arbitrary-building assertion in old `face-list--disc-limits` is also unnecessary. `DiscLimits/Rerooting.lean` proves that a FullConverges limit can be rerooted to a different full-building quotient point. We do not change FullConverges or claim the disproved arbitrary-building exhaustion/CompactificationFibreAcceptance. We retain all selected-profile extraction, disc/body/node/gauge assembly, full native convergence to designated buildings, designated uniqueness, face injectivity and coverage. The compactification action still owes every hypothesis listed above.

## Disc energy and index use the class threshold already required

Fix the original packet, positive delta, all base product charts Q and their relative evidence, and the local-S pair acceptance and relative-chain law. Suppose the same chosen native recoveries satisfy the class-addition identity below the common epsilon_class already required by `disc-class-addition`. Apply the existing pointwise lemmas to each such recovery; no selector is called and epsilon_class is not decreased.

For every ordinary stage, including the empty stage, `retainedIndex_eq_two_of_lowerClass` and `retainedIndex_eq_two_of_upperClass` give retained full index two for the supplied Q. For local S, `trineFace_nativeIndexTwo_of_class` gives index two for the supplied acceptance and relative law at the original delta. These are statements about the recovered strip, not the derivative at an uncorrected preglue.

For ordinary energy, subtract the stationary strip with the same full chord paths. The original energy/degree identity together with `nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree` gives E(g)-E(stationary) = pi mu(g-stationary). The lower/upper face class lemmas give mu=2, and the stationary energy is zero. Nondegeneracy is supplied by the existing all-stage `stageNondegenerate`. For local S, `trineSameEnd_classArea_eq_energy` and `trineFace_classArea` give E(g)=2*pi directly. Hence these energy and index consequences hold at the same common class threshold, for the same recovery maps and all faces.

These computations remove separate thresholds and separate geometric work. They do not prove the still Open class-addition, native recovery, injectivity, coordinate normalization, gluing coverage or uniform inverse. `disc-recovery-smoothing` also remains: it supplies whole compactified-square closeness used by the same class and jet constructions.

## Accounting and verification boundary

The reconstructed change removes ten Open records and two unused Formalized support records. Four exact applications become Formalized, and five Conditional applications lose their sole unfinished family-attachment premise. No Open record is added and no Lean source is changed.

On the earlier main 14389c1b the resulting counts are 615 Formalized, 158 Open, 6 Conditional, matching the transcript. On current base 66fd24c6 they are 615 Formalized, 155 Open, 9 Conditional. The three intervening peer Open-to-Conditional changes are preserved. The net saving is fourteen Open obligations on either base; removing finished support records is not counted as remaining work saved.

The proof uses the existing checked constructors and pointwise theorems, not a new compiler receipt. The source bindings and original accepted run authorities are recorded separately. No fresh Lean build, cache admission or new axiom audit is claimed by this metadata reconstruction. The original blueprint validator, exact source hashes, target prerequisite closure, statuses, unchanged-node geometry and new edge inventory are checked. The broader formalization goal remains paused apart from this requested reconstruction and merge.
