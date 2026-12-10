# Independent mathematical review of the same-Q local and boundary frame pair

**Result: the mathematical construction and the inspected inverse-function, trace and full-jet APIs pass source review. Known elaboration work remains. Both owners and their research ancestors are UNCOMPILED; this is not compiler or contribution acceptance.**

## Exact frozen sources

| Owner | Immutable source checkpoint | SHA256 | Git blob |
| --- | --- | --- | --- |
| `NativeContinuationPreglueOrdinaryRecoveryFrameLocal.lean` | `bcbcd5f2ffa50520c78e61905071fd5e5823231a` | `8aaf9f318cb39d4a85dd88af5f3c736436134f348a1dc692e73ade0686011369` | `a1957fcb52bd37be65169bef4e4b37520a084c4a` |
| `NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame.lean` | `93057c0d0371592c10fc9819a2b5505d64815575` | `ff611bda8c159fae973bfcc956a331af602c674e3f4adceb5cd8ee1b554d319f` | `a2e3a583b30823405d7b9f9752b1375c0745a012` |

The logical paths are under `JainFirst/Pairwise/`. The immutable research copies are respectively under `docs/research/continuation-readout-retention-6e96/ordinary-recovery-frame-local-candidate/` and `ordinary-recovery-boundary-frame-candidate/`. I fetched and read both complete files (14,386 and 26,594 bytes), their scope records, and the relevant pinned APIs.

The local owner has two explicit public theorems and one private continuity helper. The boundary owner has three explicit public theorems and one private finite-plane helper. Both also contain local instances. These are source-written inventories; no generated-declaration, recursive-axiom or executed-audit count is asserted.

## Same chart, same recovery and actual neighborhood

The local theorem takes the original ordinary section C, the given initial Q and its global smoothness/recovery certificates, the actual preglue frame W, and the literal shift. It does not choose any of them.

The displacement is exactly the ambient inclusion of the preglue centre minus the inclusion of the shifted ordinary map. Its norm less than the original recovery radius defines the actual open source patch. Continuity of the literal physical maps proves openness. The shifted original ordinary feature and the actual displacement map into Q's retained domain, so the recovered coordinate is smooth on the intersection of that open patch with the closed Floer strip.

Physical readback uses the same global Q certificate at the compactified shifted source. It returns membership in the whole original C.tube.radius and equality of the original tube value with the actual preglue centre. No smaller replacement tube is selected.

The two fields are the existing finite expressions from the typed-domain off-centre owner, SHA256 `fdd9925c59f544d068f67b7d9e4bea23a48fd8a6661b98ede5733f30a6169a45` at `bc89976ab579a27168741c63751fcfcda4b971c7`. The forward field uses the actual preglue Gram reader composed with the off-centre ordinary vertical derivative. The reverse uses the original ordinary Gram reader at that same recovered point composed with the preglue vertical derivative.

The original-radius readback puts the ordinary point in its actual coefficient domain. The existing frame-identification theorem then identifies the two finite expressions with opposite actual frame compositions, proving both inverse identities on the closed strip within the open patch. No inverse identity is a new input.

At an interior strip point, the open patch intersected with the closed strip is a genuine ambient source neighborhood. Smoothness there supplies ordinary differentiability, and the pointwise inverse identities hold throughout that neighborhood. The production `stripFibreJetField_leftInverse_of_eventually` applies in both orientations. Thus both derivatives of the frame are retained in the complete three-slot inverse; a merely pointwise inverse at one source would not have sufficed.

The separate ordinary boundary theorem works at an arbitrary coordinate in the original ball and original trace plane. It reuses the valid named mixed-stage brane and the original tube's derivative isomorphism. It does not require a completed global state with that coordinate.

## A genuine nonlinear inverse gives both plane maps

The boundary owner fixes the same C, Q and frame family T, together with the existing `BreakingBoundaryTraces T`. At a boundary point it forms the literal finite transition
`f(v) = Q(a, preglueReadout(b,v) - inclusion(original ordinary centre))`.
Its value at zero is the actual recovered coordinate, which need not be zero.

The retained Q smoothness and actual strict ambient smallness make f smooth near zero. On a full fibre neighborhood, the original recovery certificate identifies the physical ordinary tube at f(v) with the actual preglue tube at v. Differentiating this germ and applying the original ordinary left inverse proves that Df(0) is precisely the reverse finite field N. The existing actual-frame identity exhibits N as a continuous linear equivalence, whose inverse is exactly M.

The same T boundary certificate supplies a positive fixed fibre radius, at most T's original coefficient radius, on which physical membership in the actual lower or upper track is equivalent to membership in W's original plane. The original Q trace certificate and ordinary forward boundary formula turn this into an actual local equivalence:
`f(v) ∈ original ordinary plane ↔ v ∈ actual preglue plane`.

The private helper uses the finite-dimensional inverse function theorem on f at zero. It retains the possible nonzero value f(0): the reverse map is the genuine local inverse evaluated at f(0)+y. The proof derives f(0) in the target plane from the local trace equivalence, so translating by f(0) preserves that plane. Differentiating the forward map and this translated inverse gives both linear plane maps. The directions are correct: N sends the preglue plane to the ordinary plane, and M sends the ordinary plane to the preglue plane.

No desired plane map, dimension of an arbitrary preglue brane presentation, or equality of tangent images from equality of supports is assumed. The pointwise inverse-function neighborhood may depend on the boundary source and neck; the theorem does not assert a uniform nonlinear inverse neighborhood.

## Whole-half-strip attachment and original radii

The two signed attachments derive the needed ambient epsilon-smallness from the existing complete-half-strip estimate and its positive matched endpoint rate. The exponential tends to zero, so only the eventual neck threshold increases.

For negative breaking the whole region is s at most minus R/4 and the ordinary source is s+R. For positive breaking it is s at least R/4 and the ordinary source is s-R; subtraction and product negation are normalized explicitly. The original preglue threshold supplies R at least 4. These regions lie in the actual full negative or positive collar respectively, so the endpoint track identity is available at both boundary edges. No fixed-width splice identity is extended beyond its domain.

Q and all its certificates precede the eventual neck quantifier. The same epsilon works for both edges, and the original ordinary tube radius and T's original boundary-trace radius are retained. The proof neither reselects Q nor claims that a stronger initial choice equals an independently chosen old weak recovery witness.

## Inspected API bindings and scope

At Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, I read the actual ContDiffAt and HasStrictFDerivAt inverse-function APIs. The candidate's open partial homeomorphism, source/target membership, local inverse derivative and translation-to-zero calls match their argument types. The direct import-alls expose the definitions used by the exact inverse simplification. Finite-dimensionality over the reals supplies completeness for this finite fibre.

At production snapshot `823065e09d10b0251c770b0f399ce9424fd15f50`, I checked:

- `TrineSpatialGluingTrace.lean`, SHA256 `78f27d13f4727f5052172e65e5cb65532c4c95f28e32e870485e67ec4a94057b`: the derivative-plane theorem needs actual local plane membership and works even when f(0) is nonzero.
- `StripChartLocalInverse.lean`, SHA256 `8e492fd971558bc958c5bad50b808f400fc71366035a41a328cc914fade701f6`: differentiability plus a neighborhood inverse gives the stated full raw-jet inverse.
- `ContinuationBreakingTraces/Interfaces.lean`, SHA256 `4bb468e98a8faa9edfff82b50067e0376729d2969233442a7fea06a3b8dc94cd`: both edge tests use the exact original T.frames and one fixed radius.
- `ContinuationBreakingTraces/Fixed.lean`, SHA256 `20bb527117dcf8c9d46f4592a289766feb18a9bcc7eb7bef9398b79278646e5b`.
- `ContinuationBreakingTraces/Paper.lean`, SHA256 `662342c601d308bf229f28b383a9a3e5158b545389aa7bdadd0e96bb6eb415a4`: `retainedPaperBoundaryTraces` has exactly the already retained `retainedPaperFrames` in its type, in all nine paper cases.
- `SelectedSection/Planes.lean`, SHA256 `50584f0fbb3dd454163502051e5f1bd28caf1a5004b6c19cd0e168be65c548e8`: the ordinary tangent proof uses the original valid named branes and original plane dimension.

The concrete pair specializes to the product of spheres and its mixed-stage CompletedPhysicalSection. The generic finite-plane helper is broader, but these geometric adapters do not by themselves supply the selected-moving product-model case. The fact that the upstream paper trace supplier covers nine cases does not remove that specialization.

## Concrete elaboration work still outstanding

The frozen local owner retains the same membership-proof spelling that failed in the later ordinary compiler attempt: its hShift changes only the goal to transverse interval membership and then simplifies an unchanged `hq : q ∈ Floer.closedStrip`. A later faithful revision must normalize the hypothesis as well. This is a direct source-pattern finding informed by the actual ordinary diagnostic; it is not a compiler diagnostic produced for this frozen file.

Both owners also retain local model/type aliases inside ambient variable commands. The actual c33 ordinary diagnostics report inaccessible E at this pattern. Its validated correction must be carried through these descendants before a claim of compilation. The old compact-tube rewriting and inherited uncompiled off-centre/domain interfaces likewise remain subject to exact compiler checking. This review does not silently modify any frozen source or declare those risks resolved.

The local theorem's open-domain hypothesis hU is not used or explicitly included in its section-generated interface; its later caller was checked to omit that argument. The boundary point theorem does use and explicitly include hU. This distinction introduces no missing mathematical premise.

The pair constructs no completed cutoff map, weighted operator estimate or sliced inverse. No Lean/Lake execution, production mutation, manifest activation or workflow change was performed for this review. The larger action remains Open.
