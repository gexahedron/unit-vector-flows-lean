# Exact native weighted-boundary parity application — uncompiled draft

Provenance: internal source-only author /root/simplification_referee_next, 2026-12-10. Assigned and inspected baseline 58abe02da7f225570adffc57046f083269e20a33, isolated reconstruct checkout, branch codex/boundary-weight-simplification-20261210. This report and its two companion drafts are new work owned only by docs/research/boundary-weight-simplification-20261210/agents/weighted-native-contract/. Earlier reports and the frozen generic draft were read, never edited. No model consultation, subagent, Lean invocation, build, provisioning, copy, download, job, commit, push or canonical edit was performed.

Status: **mathematical conditional deduction described completely; new generic and native application code uncompiled and unqualified. Zero Open-cut or Formalized credit.** NativeWeight.lean spells out the actual cylindrical H-strip and its literal installed weight. NativeParityApplication.lean.fragment supplies a conditional application proof using the independently reviewed generic APIs. The fragment deliberately has no fictitious import path; it requires those generic declarations in scope and the exact marked section context of NativeWeight.lean. A future real module path, owned-root implementation, elaboration and audits remain work.

## 1. The two original obligations are different

At the baseline, continuation-homotopies--parameter-boundary-parity says exactly:

> For every ordered pair (x, y) of complete chords of A, the sum, over the boundary points of the compactified parametric moduli of index-zero solutions of H from x to y, of the native weight of the collar strips at that point is zero in the chosen characteristic-two field.

Its only direct parents are parameter-boundary-topology and parameter-weight-constancy. The latter is local constancy on the native unbroken carrier with tau >= 0, including its relative topology at tau=0. It does NOT prescribe values on broken configurations.

The distinct Open continuation-homotopies--weighted-boundary says exactly:

> The actual compactified continuation parameter boundary has the weighted composition and identity terms required for the chain homotopy equation.

It requires transverse-test-image--continuation-sewing-weight, capped-weights--continuation-broken-class, identity-face-count, parameter-boundary-parity and cylindrical-comparison--autonomous-continuation-weights. It assembles the composition, identity and dh+hd contributions using actual-collar class identities. Nothing below proves any such identification. In particular identity weights are not assumed to be 1, composition weights are not assumed to be products, and end-breaking weights are not assumed to be differential terms.

A parity corollary can be obtained without using weighted-boundary. Using weighted-boundary or its desired term values to produce the extension would be circular.

## 2. Exact retained native datum and weight

Fix the original graph/incidence enumeration, edge, radius 0<R<1/8, height a, end family Q, retained member A=retainedData hQ W p s b, and every proper stage s with edge not in s, including s=empty. Keep the actual selected opposite Family witnesses Kfirst/Ksecond over THAT identical A; their parameters bfirst/bsecond; the direction forward defining the original round trip; the one selected cStar : HilbertParameters x HilbertParameters; the original positive analytical weight delta; complete endpoints input/output over A on the base test curve; and the chosen coefficient field k of characteristic two and the same edge units f:E -> k^units.

No selection is repeated. The draft definitions are more general in s than the action, but the native application must carry the original proper-stage guard and original selected witnesses. It does not get to pick a different stage, regular parameter, character, end datum or coefficient to make a proof work.

For a real neck T, the actual H datum is

    translatedData Kfirst.family Ksecond.family bfirst bsecond T cStar

of NativeRelativeContinuationMovingRelative.lean:89. It has identity value ofStripData A at T=0, for every cStar. It uses BOTH original permitted Hilbert directions, with the original relativeScale affine shifts. The old one-parameter selectedData / Paper.retainedHselectedData is not substituted.

The analytic lower track is exactly

    NativeRelativeContinuationMoving.lowerTrack
      G edge hRef upper hUpper (bufferedWindow W) a forward T

and the upper track is exactly the original support of upperBrane edge hR s. Source endpoints are the two COMPLETE continuous paths input.val/output.val: output is the chordStart side and input is the chordFinish side in the existing ContinuationStrip convention. BaseLower in NativeWeight.lean is this track at T=0 and chordStart; the original round-trip compactClock has the same initial/end graph for every T. This only fixes the existing chord carrier; it does not identify tau=0 strips with chords.

For an actual native strip u, define omega(T,u) in k^units by the literal expression

    installedContinuationWeight G phi edge hRef upper hUpper hR s a f
      (relativeStripCoefficientView G edge hRef upper hUpper hR
        (bufferedWindow W) s a forward T u).

This is already meaningful for arbitrary ContinuationData, hence for the ACTUAL translatedData, not only the old selectedData wrapper. The coefficient view enlarges only the coefficient label. Its map, original equation, upper boundary, full input/output paths, physical density, finite energy and orientation are unchanged. The installed class is the same signed physical square in the literal common labels. The evaluation is the existing negative/inverse-circulation convention:

    circulationCharacter f (Multiplicative.ofAdd (-cylindricalPolygonDegrees ... c)).

Relevant existing source APIs:

* ContinuationMovingCoefficientLabels/NativeView.lean:44 coefficientView; :59 coefficientView_nativeReadback; :121 relativeStripCoefficientView; :137 same-map readback; :161 installedMovingCoefficientClass; :171 its signed-square readback.
* ContinuationMovingCoefficientLabels/Geometry.lean supplies inclusion for ALL planar profiles and every actual relative lower track, both directions.
* CylindricalAutonomousContinuationWeights/Evaluation.lean:57 installedClassWeight and :65 installedContinuationWeight are generic in the supplied actual ContinuationData. Their definitions are sufficient to SPELL OUT the present native character, despite that directory's name.

The legacy parity file pointer to compact-model stageContinuationWeight is not an application to this cylindrical target. That function's sphere-product source type does not match the actual edge-first cylindrical H. The draft uses the cylindrical installed evaluation promised by parameter-weight-constancy and the fixed-label action. It neither asserts nor needs a new equality with the mismatched compact-model function. If an acceptance controller demands that particular compact-model literal function, a separate explicit transport theorem would be unpaid; no type mismatch may be silently coerced away.

## 3. Exact carriers, tags and topology

Let I be ALL pairs (T,u) of the native strips in section 2 with T>=0 and original fixed-T state index zero at the SAME retained delta. This is the original state operator on the original StripW1p delta planes 4 completion, with cStar frozen. It is not the state-plus-neck index (which is one greater), not a K-only fixed-member index and not an independently chosen Maslov index.

NativeWeight.lean includes IndexZeroCarrier as a transparent shell parameterized by OriginalFixedStateIndex. This is an EXPLICIT unresolved source attachment. Naming a function that way does not prove it is the actual index. The checked native application must bind it to the original operator, using the retained H section/parameter-Fredholm/index attachment and same completion. In particular the generic moving_stateDerivative_native theorem at NativeRelativeContinuationSectionMoving.lean:206 reads the actual coefficient operator; it does not construct an unconditional global H-index function or close the native Fredholm producer.

Let P be the COMPLETE tagged composition carrier supplied by the existing compactification: all Kfirst/Ksecond pairs with their common complete intermediate chord and fixed-state indices zero. The continuation components have no translation quotient: their canonical windows fix their literal maps.

Let E be the COMPLETE tagged interior end-breaking carrier already supplied: retain the input/output side, the finite positive neck T0, the actual H_T0 solution of fixed-state index -1 and the autonomous index-one translation class with its already designated physical representative/phase. Do not add a freely varying representative, phase or second copy of T0. Do not replace full chord matching by equality of images or a finite end label.

Put F = P + E. These are precisely the ADDED tags. Let

    M = I + F

as a SET, endowed with the SAME original metrizable topology T from parameter-convergence-topology and the SAME compact one-dimensional boundary atlas from parameter-boundary-topology. The disjoint-sum topology is specifically wrong; the fragment supplies an explicit TopologicalSpace parameter to prevent its use. The original convergence/extraction, canonical windows, energies, classes, designated-limit uniqueness and sequence-tail criteria are retained unchanged. None is inferred from jets or replaced by an arbitrary FullConverges acceptance.

Identity points already lie in I. They are NOT removed from I when extending the weight. Define

    B_id = {i:I | neck(i)=0},
    B = B_id + F,
    bpoint(inl i) = inl i,
    bpoint(inr e) = inr e.

Boundary-topology owns exactly range(bpoint)=boundary(M), with that original atlas. bpoint is injective by sum disjointness and subtype injectivity; the fragment proves this. Thus B is bijective with the ENTIRE manifold boundary, preserving every tag even when maps or weights happen to be equal.

This application does not need identity-face-count to prove B finite. The already pinned external theorem TauCeti.ModelWithCorners.finite_boundary_euclideanHalfSpace_one applies to the SAME compact M. Pulling that finite boundary carrier back along bpoint gives Finite B and hence a Fintype for the sum. F is independently finite from the finite K fibres, finite complete intermediate chord carriers and finite homotopy/end-block data already required by parameter-convergence-topology. No new finiteness producer is introduced.

The native inclusion gives an exact homeomorphism

    j : I ~= {m:M | m not in range(inr:F->M)}

with coe(j i)=inl i, because T extends precisely the original native topology. This is a typed topology/readback adapter, not merely a set bijection. It is an explicit input to the fragment and remains to be implemented/qualified. The topology cannot be replaced by a convenient equivalent-looking one without the same-T readback.

## 4. Actual retained punctured collars, thresholds and recovery

For each e:F take the ORIGINAL physical collar specified by boundary-topology, with the existing coherent correction family C, its exact native recovery map and its original limit tag. Composition and end-breaking are kept separate until their sum-family assembly:

* For p:P, after restricting only to a later original tail T>Np>max(0, original threshold), gamma_p(t) is exactly (1/t, g_(p,1/t)) for 0<t<1/Np and gamma_p(0)=p. It uses the actual shifted relative H and the SAME selected coherent corrections, both fixed windows, complete endpoints and recovered original fixed-state index zero.
* For e:E, after restricting only to a later original tail R>Ne>0, gamma_e(t) is exactly (T_(e,1/t), g_(e,1/t)) for 0<t<1/Ne and gamma_e(0)=e. Here T_(e,R)=T0+sigma_(e,R); it must NOT be replaced by R or by a fixed T0. The native collar parent already owns membership and recovered fixed-state index zero. If positivity is needed explicitly, enlarge Ne so convergence T_(e,R)->T0>0 gives T_(e,R)>T0/2. Keep the same side, phase, complete endpoints, C and original delta.

The generic adapter NativeCoherentBrokenCollar.reciprocalNeckHomeomorph works on the strict original open ray and preserves its map. No continuation of a correction below its retained threshold is needed. Distinct thresholds/radii per tag are allowed by the generic PuncturedCollars structure. A common threshold can be increased by a finite maximum if a caller needs one; that restricts the SAME correction curves and does not choose another C or silently assume uniform constants.

Continuity at t=0 is the supplied endpoint embedding in the SAME T. Positives are native. The full image gamma_e([0,r_e)) is a neighbourhood of e using coverage and finite/T1 separation of other added tags, or directly the retained boundary chart of boundary-topology. The native open embedding alone is NOT silently used as a coverage theorem. The supplied composition-coverage and end-breaking-coverage already belong to this parent; no early-density hypothesis is added.

The fragment takes C : PuncturedCollars inr and a recovery reader

    recover e t : I,     0<t<r_e,

with literal equality coe(C.positiveCurve e t)=inl(recover e t). This reader is the above ORIGINAL recovered H strip at its original neck, not a strip having a convenient equal coefficient. Constructing C and that equality from the retained native collar API is paid application work.

At midpoint m_e=r_e/2, define the added collar weight as omega(recover e m_e). The generic argument proves this is omega(recover e t) for EVERY positive t on the same collar. Choosing this coordinate point therefore does not select a new geometric witness or impose a preferred asymptotic boundary value.

At an identity tag i, use omega(i). This is also the weight on its native positive collar: identity-collar and native topology make the collar continuous within I, and parameter-weight-constancy includes relative tau=0. No statement that this weight equals the identity coefficient is used. Importantly, identity points are never treated as added punctures requiring an independent extension.

## 5. Direct actual target and complete mathematical proof

The exact native statement, conditional ONLY on the two original parents with their existing selected-data outputs and the fixed characteristic-two field, is

    sum_{b in B} beta(b) = 0 in k,

where

    beta(inl i) = coe(omega(i)),
    beta(inr e) = coe(omega(recover e (r_e/2))).

Equivalently it is the sum over the actual manifold boundary points, by the explicit full bpoint bijection. No end product or identity coefficient appears in this target.

Proof:

1. By parameter-weight-constancy, omega:I->k^units is locally constant for the native topology, including at tau=0. Coercion k^units->k preserves local constancy without any topology/discreteness assumption on k. Pull this exact scalar function back along j.symm to a locally constant w on M minus the ADDED F only.
2. On each connected positive collar interval, w composed with C.positiveCurve is locally constant, hence constant. By the literal j/recover readbacks its value is the actual omega(recover e t). In particular all positive values equal beta(inr e).
3. Extend the SAME function across each added e by that collar value. Since F is finite and M is T1, the native complement is open. At every native point use its original locally constant neighbourhood; at every added point use its retained whole-collar neighbourhood. This proves an extension W:LocallyConstant M k. Its identity value is omega(i), and its added value is the literal collar weight beta(inr e). These readbacks are conclusions, not hypotheses asserting desired boundary weights.
4. For a scalar a:k, the fibre {m | W(m)=a} is clopen in M. It inherits the original open-subspace half-line atlas, is closed in compact M and hence compact, and is Hausdorff. The pinned boundary_open transport identifies its boundary with the full fibre {b:boundary(M) | W(b)=a}. TauCeti's one-dimensional unweighted even-boundary theorem shows that fibre has even finite cardinality.
5. The boundary of M is finite. Group its original finite weighted sum by the finitely many attained values of W. Each group is an even number of copies of a and sums to zero because a+a=0 in characteristic two. Thus sum over the original boundary of W is zero.
6. Pull this sum back by the FULL bpoint bijection. Step 3 identifies each summand with beta, preserving identity tags, both kinds of added tags, complete chords and all multiplicities. This gives the target.

The cases F=empty, B=empty, no identity boundary or only identity boundary are included. No surjectivity onto a chosen subset, nonempty fibre, finite coefficient field, orientability, arc-component enumeration, weight normalization, boundary product identity or arbitrary-sequence energy theorem is assumed. The mathematical argument supplies the parity implication; it does not produce either native parent.

## 6. The ten readbacks, exact owners and remaining cost

In this table BT means continuation-homotopies--parameter-boundary-topology and WC means continuation-homotopies--parameter-weight-constancy. Both are currently Open. A transitive owner means that its output is required by these original contracts, not that it has already been produced or accepted.

| # | Required readback | Exact existing parent/source output | Unpaid application work; any extra native producer? |
|---|---|---|---|
| 1 | SAME total carrier, T and compact half-line atlas | BT explicitly says retained compactification is a compact one-manifold with specified collars. BT -> composition-coverage -> composition-collar -> parameter-convergence-topology gives the SAME metrizable T; WC directly requires that T. | Package the actual atlas/topology instances and prove they are on that T. No new manifold/compactness producer if BT is met literally. |
| 2 | Native I is ALL original index-zero H solutions with tau>=0, retaining identity points | parameter-convergence-topology statement fixes this carrier; BT uses it. parameter-sections/parameter-fredholm/parameter-regularity supply the original operator/chart data. MovingSection :206 reads the actual state derivative. | Implement the actual-index carrier attachment and its native topology. The shell's arbitrary OriginalFixedStateIndex is NOT an accepted replacement. No new analytic theorem may be hidden here. |
| 3 | F consists of exactly the full finite tagged composition/end-breaking carriers; inr injective | parameter-convergence-topology lists those tagged faces and directly needs continuation-maps--finite-counts, homotopy-count-finiteness and end-blocks. Complete intermediate chord carriers occur in its retained finite-face proof. | Typed sum assembly, no image quotient, no extra phase/representative parameter. Finite identity boundary follows from compact BT, not identity-face-count. |
| 4 | ORIGINAL punctured curves: continuity, endpoint, native positives, full neighbourhood range, exact recovered strip | BT names actual composition-collar/coverage and end-breaking-collar/coverage. Their exact C, full endpoints, original index and T are explicit contract data. NativeCoherentBrokenCollar supplies strict-ray reciprocal reparametrization. | Build PuncturedCollars and recover_readback, check later thresholds, no fixed-neck substitution for T_(e,R). Finite separation/coverage-to-neighbourhood is generic topology code. No new recovery or coverage producer. |
| 5 | Local constancy of this exact native common-character weight | WC statement, including relative tau=0 and same T. WC -> parameter-convergence-topology -> parameter-limit-classes -> continuation-moving-track-labels retains the literal fixed label. | Bundle IsLocallyConstant/LocallyConstant and match the actual omega definition. This must use WC's exact class/character, not a new scalar function. WC itself remains Open. |
| 6 | Full paths, analytic moving boundary, signed class, exact field units/character and no normalization | Existing all-profile continuation-moving-track-labels action, NativeView coefficientView/relativeStripCoefficientView/installedMovingCoefficientClass, Evaluation installedContinuationWeight. continuation-maps, trace-character and lower-cylinder-weight are already WC ancestors. | Spell out the cylindrical installed evaluation at translatedData, then prove/definitionally read back the WC output. No compact-model stageContinuationWeight application by type coincidence. If an old literal compact API is required, its transport is additional unpaid work. |
| 7 | FULL boundary equivalence, canonical point readback, actual collar value at every tag | BT says boundary EXACTLY identity, composition, interior end breaking with these charts; 2–4 retain its actual carriers/curves. | Prove bpoint injective/surjective, finite boundary/Fintype and sum reindexing. Derive extension/native/collar weight equalities; do NOT hypothesize the desired products/identity terms. Fragment supplies these source proof steps, uncompiled. |
| 8 | SAME field, characteristic two and units-to-field map | Fixed coefficient-field/character assumptions of parity, WC and continuation-maps; no new native theorem. | Standard coercion and char-two algebra. The finite-grouped-sum generic lemma remains new uncompiled proof work. |
| 9 | Keep term identification separate | weighted-boundary's five original parents; sewing-weight, broken-class and identity-face-count are retained. The generic extension has no component-product or identity-coefficient premise. | No deduction of the chain homotopy equation is claimed. These native class/count attachments remain their own Open work. |
| 10 | Compiler, fresh owned roots, complete import/declaration/axiom and original-contract qualification | Existing repository acceptance policy; source/hash records give provenance only. Generic draft depends on the two pinned external imports; native application additionally imports actual Jain modules. | ALL new source is uncompiled. Do not infer acceptance from the external warm dependency baseline or from a copied receipt. No new native mathematical producer, but real implementation/qualification work. |

Readback 4 is often the expensive hidden gap: a set bijection or an open ray without a neighbourhood image does not meet it. Readback 2 is the other important gap: the existing K index theorems do not provide the global actual H state-index function.

## 7. Exact unpaid ledger and answer about a possible parity cut

G1: The external generic extension from finite ADDED tagged punctures via connected half-collars must be implemented, elaborated and independently accepted. The frozen WeightedBoundaryDraft.lean is a candidate, not an accepted API.

G2: The clopen-fibre half-space boundary transport and finite grouped-sum/characteristic-two generic proof must be implemented, elaborated and independently accepted. Existing TauCeti unweighted parity alone does not establish weighted parity for nonconstant boundary weights.

A1: Attach the actual original H fixed-state-index-zero carrier, same delta/completion, full chords and original selected data. The supplied index function in the draft is intentionally NOT a proof of this attachment.

A2: Package the exact same T, native-complement homeomorphism, compactness and half-line atlas from the two original parent outputs. No disjoint-sum topology, new compactification or enlarged early producer.

A3: Assemble the complete native face types, reciprocal retained collars and coverage neighbourhoods, with literal recovery readbacks and retained thresholds/C/phase/windows. Theorems about generic collared sums do not construct them.

A4: Read the actual locally constant weight output as the specific cylindrical omega, build the full boundary equivalence/finiteness and prove the exact scalar summand readbacks. No boundary-term identity is assumed.

A5: Compile/qualify the resulting actual application/owned audit roots or another equally explicit accepted native readback route. Fix elaboration/typeclass/Fintype bookkeeping and audit ALL new declaration origins. The application fragment includes proof terms but is not a standalone admitted theorem.

These are paid source/proof-attachment tasks; they are not eight new analytic Open obligations. Mathematically, literal outputs of the two existing parents suffice for the parity implication, so no additional analytic/geometric producer is necessary. A checked reusable generic theorem plus a checked exact native application can therefore make parity a corollary without adding a new native Open producer. **Merely compiling an external generic theorem does not fully eliminate the action as a checked native corollary today.** The current repository does not package all actual H carriers/topology/atlas/weights as a ready callable boundary API. Removing parity before paying A1–A5 would hide the application cost; this report claims no such cut.

No changes to either original parent contract are proposed. Nothing strengthens parameter-weight-constancy to a statement on broken points: extension at those added tags is proved generically. Nothing strengthens parameter-convergence-topology into an atlas/collar producer. The atlas and actual neighbourhood collars come from the already required BT.

The source-only graph audit found 390 nodes in the BT ancestor closure and 342 in the WC closure (counting each root). Neither closure contains parity or weighted-boundary. Explicit paths include:

    BT -> composition-coverage -> composition-collar -> parameter-convergence-topology
    BT -> end-breaking-coverage -> end-breaking-collar
    WC -> parameter-convergence-topology
    WC -> continuation-maps -> continuation-maps--finite-counts
    WC -> parameter-convergence-topology -> homotopy-count-finiteness
    WC -> parameter-convergence-topology -> end-blocks

The closure calculation is a dependency/cycle check only, not a proof or completeness assertion.

## 8. Source preparation and verification limits

The companion native source makes the real H datum, same retained members, paired cStar, lower/upper tracks, whole endpoints and installed signed character explicit. The application fragment then fixes M=I+(P+E), keeps tau=0 inside I, proves canonical boundary injectivity, uses exact collar recovery, derives the literal collar weight equality, constructs the extension and the full boundary bijection, obtains finiteness from compact one-dimensional boundary and invokes the generic weighted parity.

The draft's OriginalFixedStateIndex parameter and abstract CompositionTag/BreakingTag binders are visible unresolved native readbacks, not new assumptions that may be granted for free. Before acceptance, they must be instantiated by the original full source carriers and literal operator. The companion fragment cannot be used to promote arbitrary carriers satisfying an unrelated index predicate. Its proof is useful preparation precisely because those unpaid attachments remain visible.

The pinned generic external imports are TauCeti.Geometry.Manifold.Boundary.OneDimensional and Mathlib.Topology.LocallyConstant.Basic. Their current real sources provide finite boundary, unweighted even boundary, locally constant composition, clopen fibres, open-subspace boundary transport and finite-sum infrastructure. No nonexistent LocallyConstant.Fiberwise import is used. A compatible externally imported dependency baseline may support future owned-root checks; it is not checked/admitted by this report. Native source imports expand that external-only scope and require their own compatible original-artifact baseline. No build/provisioning or new baseline investigation was performed.

Only source reads, a small independent graph traversal, plain-text draft preparation and file hashes were used. No new mathematical declaration has a compiler or exhaustive axiom receipt. NativeWeight.lean and the application fragment are intentionally labelled uncompiled; a textual proof with no sorry does not establish elaboration or admission.

source-inventory.json records the inspected source hashes and the exact frozen generic draft, including the two pinned external source hashes. The hashes identify what was read; they do not prove any original-contract attachment or compilation.
