# Independent review of the round-2 closure and work ledger

**Date:** 9 December 2026. **Reviewer:** the local geometry/reuse workstream, independently of the ledger author. **Audited main:** `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.

This review covers the proposed records and their mathematical scope. It is not a compiler receipt, an axiom audit, acceptance of the eight source candidates, or authorization to mutate the active blueprint.

The reviewed snapshots are:

| File | SHA-256 |
| --- | --- |
| `corrected-closure-round2.json` | `c7bd85480e36f3e281ec9fb9b6d5fcf05bee028b1b420a1910324ab8db0b6961` |
| `corrected-work-ledger-round2.json` | `275edbb7731629b3ffb2d10bd40333500e4bc6d428d7947ff78dcab1004e3d10` |

## Structural result

An independent traversal and comparison with `blueprint/milestones.json` reproduces the following counts.

| Snapshot | Nodes | Edges | Proved | Open | Conditional |
| --- | ---: | ---: | ---: | ---: | ---: |
| Current audited main | 791 | 2,340 | 608 | 172 | 11 |
| Unapplied corrected proposal | 779 | 2,291 | 589 | 180 | 10 |

There are eleven new records, all conservatively Open, and twenty-three retired original records. No surviving original record changes status. All 599 surviving Proved or Conditional records are equal to their original JSON records, including statements and prerequisites. Every proposed node is reachable from `target`; there are no dangling prerequisites or dependency cycles. All thirty-seven currently Open narrowed records and all seventy-three listed broadened homotopy records remain Open. The three associated broadened analytic records also remain Open. The retired `compact-retract-data` identifier no longer occurs in active statements or assumptions.

Eight source candidates are listed separately from three added obligations without implementations. If, and only if, all eight independently satisfy their original geometric contracts and acceptance gates, the arithmetic becomes 172 Open. This returns to the current count; it is not a numerical reduction below it. The intermediate 171 calculation omitted the separately required outgoing-family attachment and must not be used.

## What is actually removed, and what remains a cost

The three retired original Open records are `ordinary-low-dimensional-compactification--base-index-two-breaking`, `pair-square`, and `pair-square--curved-identity`. The two `pair-square` records are a parent and child describing the same all-stage boundary construction. They must not be presented as two independent analytic problems saved. Retiring nineteen already-Proved records does not reduce remaining proof work.

The raw-operator argument genuinely removes the need to establish square-zero for every autonomous ordinary-stage count. Its conclusion uses the inclusion `ker d ⊆ im d`, and the implemented comparison consumes the exact certificates `ChainRetract U S`, `ChainRetract O S`, `ChainRetract C O`, and `ChainRetract T W`. The geometric construction of those certificates remains necessary. The generic algebra does not provide it.

This autonomous index-two requirement is not merely renamed inside the retained homotopy boundary classification. The latter explicitly asks for composition pairs of continuation solutions of state index zero, or an autonomous index-one end strip matched to a parameterized solution of state index minus one. It does not ask for a compactification of a full autonomous index-two fibre at every stage. The local index-two diagonal fibre at the chosen vertex datum is still required, together with all of its actual ends and disc contributions.

Nevertheless the compact comparisons broaden real remaining work. Their seventy-three homotopy actions include native inverses, nonlinear corrections, recovery, compactness and coverage. They also depend on `continuation-analysis--parameter-data`, `continuation-analysis--identity-face-regularity`, `cylindrical-comparison--actual-index-attachment`, and the newly explicit outgoing-family, endpoint-regularity and counted-retract actions. Therefore seventy-three is not an exhaustive count of widened statements, and narrowing thirty-seven other statements does not establish a net time estimate. The current ledger states both limitations accurately.

## Compact family construction is retained with the right hypotheses

`NativeRelativeContinuationCompactRelative.selectedCompactRelativeData` consumes actual ordered families `Qf : CompactContinuationFamily A B` and `Qr : CompactContinuationFamily B A`, plus selected members. It supplies the round-trip interpolation, collars, zero-neck identity and separated windows after those inputs have been supplied. It does not by itself identify different boundary pairs, select regular maps, or construct their counts.

The corrected dictionary uses the right middle endpoints: `B=S` for the `U`- and `O`-based trips and `B=W` for the `T`-based trip. It no longer identifies a compact middle endpoint with its based endpoint. The compact ambient embedding is `sphereProductInclusion`. The zero-neck solution is the stationary strip `u(s,t)=x(t)` along the full Hamiltonian chord, not necessarily a constant point.

The incoming sphere and torus comparisons fit existing source scopes. `NativeSelectedContinuationSectionCompactCases.nativeTraceEndStageBrane_false_eq_nativeStageBrane` gives the literal false-end brane equality for any stage. `NativeSelectedContinuationRegularityPaper.PaperContinuation.ordinaryToSelectedIncoming` and its reverse cover arbitrary stage `s`, so they apply both at `s` and at `insert e s`. Generic `exists_compactContinuationFamily` supplies the two ordered data families once their common boundary pair is fixed. Their counted homotopies and retained-weight endpoint attachments remain Open as recorded.

The actual outgoing index is `(insert e s, true)`. Its upper support is the image of the inserted-stage support under `nativeTraceEdgeEndHomeomorph`; the final map is not assumed to preserve the lower vertex constraint. An ordinary-to-selected-incoming constructor cannot be used at this true end. The corrected proposal therefore keeps `transverse-test-image--compact-outgoing-family-attachment` as its own reachable Open prerequisite, with seven inputs and four direct consumers. It requires the time gauge, complete chord and class transport, endpoint coefficient units, the actual operator attachment, both ordered comparison families, and a compatible regular selection. This is the honest scope while the exact attachment remains unimplemented.

## Local node and coefficient scope

The node-normalization statement now distinguishes the two carriers. For the stationary two-component face it retains the identical `FaceRep`, disc component, boundary label and root, using the identity vertex permutation in the rooted `FullBuilding` relation. Independently, translation of a genuine nonstationary strip preserves its original strip-moduli point, labelled class and coefficient. It does not identify a stationary strip with a member of the nonstationary carrier. No arbitrary rerooting, extraction, norm-invariance or gluing claim has been introduced.

The vertex records retain the original generic-circulation field and its existing compatible local automorphism. No mandatory universal coefficient extension, finite-count descent or rational specialization has survived in those active contracts. The one-diagonal statement still requires the original weighted native matrix, not an abstract replacement with unverified geometric hypotheses.

## Exact identification of the chosen chord

The manuscript choice `x₀=C₊(0)=(1,ξ,ξ²)`, with `ξ=exp(2πi/3)`, is the native index `(false,false)` itself, not just another chord in its symmetry orbit. The source chain is:

1. `NativeHeightFiniteVertex.nativeHeightFourChord (false,false)` uses `nativeLabelChordEquiv` on `prescribedHeightChord ... false false`.
2. `TrineHeightChords.prescribedHeightChord` is the constant path at `globalArcEndPoint false false`.
3. `TrineGlobalStrips.globalArcEndPoint`, `TrineAmbientNativeStrips.endAngle false false`, and `TrineGlobalTransport.circleMap false` reduce this endpoint to `ambientMap (axisPoint 0)`.
4. `TrineAmbientOtherCircle.ambientMap_axisPoint_coe` gives the ordered angular triple `(0,2π/3,−2π/3)`; `SphereCylinderArea.angleVector` gives the corresponding equatorial vectors. Thus the ordered triple is exactly `(1,ξ,ξ²)`.
5. `NativeLabelEquiv.nativeLabelChordEquiv` changes the label packaging and preserves the full path.

The Hamiltonian sign dictionary is also exact: TauCeti uses `ι_Xω=+dH`, whereas the manuscript uses `ι_Xω=−dH`. Native `−εx` and manuscript `+εx` give the same physical vector field and negative first-factor rotation. The existing native negative-to-positive transpose theorem preserves the literal fibres, weights and the selected diagonal of the square.

## Verdict

At the two hashes above, the corrected ledger is a conservative and mathematically faithful proposal. It acknowledges a real reduction in the strength and scope of ordinary-stage geometry, and it also retains the new compact-family work that prevents a claim of fewer current Open actions. It gives no acceptance credit for source-only implementations. No remaining status overreach or missing outgoing-family prerequisite was found in the reviewed snapshot. Implementation and acceptance of the compact transports, regularity, counted retracts, and full local diagonal boundary theorem remain substantive work.
