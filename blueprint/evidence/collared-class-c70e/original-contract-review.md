# Independent original-contract review: actual collared continuation class

## Disposition

**Draft review; mathematical scope reviewed, exact-source executable acceptance pending.**

Reviewer: the `build_cache` agent for session `c70ead4e90cf`, independent of the authors of all implementation and audit Lean sources in this contribution. The reviewer set up compilation and inspected compiler output but has not authored or edited a proof declaration. This document is evidence, not a proof or a blueprint status change.

The reviewed construction addresses the internal class-identification obligation for the supplied original one-way families and the published literal two-parameter relative producer. The proposed formulas preserve the same strip, full-product collar, selected endpoint charts, literal radial caps, cap sewing, labels, and full ordered end paths. The selected applications derive the geometric and clock hypotheses of the generic comparison; they do not assume a class equality or a cap-to-tail homotopy.

Subject to successful strict checks and the exhaustive actual-origin audit on the final exact sources, the construction supports **Conditional** for `cylindrical-continuation-energy--class-identification`, on its existing original selected-data/family prerequisite. It does not support Formalized for the whole original action, and it does not resolve or change `continuation-analysis--parameter-data` or `cylindrical-continuation-energy--fixed-boundary-collar`. Until the evidence described below is verified, the action must remain Open.

## Original action and inherited contract

The action in `blueprint/milestones.json` is:

> Identify the relative class of the same actual strip after the full-product boundary collar and endpoint caps.

Its original incoming actions are:

- `cylindrical-continuation-energy--fixed-boundary-collar`;
- `cylindrical-continuation-energy--endpoint-caps`;
- `native-labelled-square`.

The first predecessor still records an unmet original selected-family application. Its original `continuation-analysis--parameter-data` predecessor asks for a retained relative family with additional finite selected-map faces. The published inverse-family construction instead has identity at zero neck and the supplied selected comparisons at the broken infinite-neck limits. This contribution does not reconcile that contract, identify a new family with the originally selected one, or establish new finite faces.

The endpoint-caps action already records a precise conditional hypothesis: the required retained one-way and relative strips are represented by the same one-way family and the literal `translatedData Kfirst.family Ksecond.family bfirst bsecond T c` family for every nonnegative `T`, retaining the datum, packet weight, full chords, labels, and both selected base parameters. The present class application has the same boundary. Conditional acceptance would preserve that hypothesis and every original dependency arrow; it must not silently replace it by the assertion that some admissible family exists.

The generic comparison theorems are also useful independently of this particular producer: they apply to the same retained cap records for arbitrary continuous compact clocks with smooth physical clocks and literal endpoint plateaux. Nevertheless, those generic implications alone do not identify an independently selected whole family with the paper's family.

## Manuscript correspondence

The source is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, specifically:

- the signed-square definition of the open labelled class and longitudinal reparametrization calculation in the weights discussion;
- the paragraph following `lem:vanishing-end-caps`, which contracts a whole compact tail to its radial cap inside a convex centered chart while preserving the two boundary planes;
- section 3.1, the full-product moving-boundary collar, equation `eq:planar-collar-area`, and the comparison of the two collared classes in the relative index formula;
- the section 3.1 round-trip cutoff, including `T = 0` and arbitrarily large nonnegative necks.

Paper negative end `x` is the Lean strip's `output` at `chordStart`; paper positive end `y` is Lean `input` at `chordFinish`. The signed end boundary is positive end minus negative end. The contribution uses that ordering consistently.

The manuscript explicitly proves invariance under longitudinal reparametrizations fixing the two longitudinal ends. It does not claim that a transverse reparametrization preserves an open signed class with nonconstant full end paths. The new explicit transverse correction is therefore compatible with the manuscript. A clarification recording that correction can make the cap smoothing comparison easier to follow, but the reviewed step does not exhibit a false claim requiring a change to the theorem in the paper.

The upstream finite-face issue is already documented by the original family and collar actions. This review does not treat the current source work as a resolution of that independent manuscript/formal-contract question.

## Same witnesses and quantifier order

`RetainedCharts` strengthens the existing endpoint-rate construction at the point where its witnesses are chosen. `CenteredBoundaryGeometry.ofRate` retains exactly the witness's `ψ`, positive radius, lower plane, upper plane, centered value, chart source/target control, and both side-image statements. `ofRateAt` transports literal center and support equalities. `relabel` changes only the displayed equal support names; it retains the chart, radius, and planes.

No proof first selects one pair of cap charts and later identifies them with a second existential pair. The family producer chooses the rate witnesses once and uses those exact charts to construct the caps. The selected applications retain the original graph, edge, selected datum, packet weight, full Hamiltonian chords, moving track, and upper support.

For a one-way family, the relevant quantifier order is:

\[
  \exists\, n,\psi_-,\psi_+,G_-,G_+\;\forall c\;\forall u\;
  \exists\,\mathrm{caps},h_{\mathrm{sewn}},N\;\forall k\ge N.
\]

The charts and their geometry precede the auxiliary parameter and every actual strip. The cap record and eventual threshold may depend on the actual strip. The proof invokes the original endpoint producer once, retains that cap record, derives its sewn readbacks, and applies the whole-strip theorem to it.

For the relative application, the already supplied `Kfirst`, `Ksecond`, `bfirst`, and `bsecond` remain fixed and distinct data. The chart pair precedes every `T ≥ 0`, every `c : HilbertParameters × HilbertParameters`, and every strip of the literal `translatedData` at those parameters. No equality is imposed between the two entries of `c`, between the two base parameters, or between the two supplied comparison families. The proof obtains exact end equations from `translatedData_exact_tails` and clock plateaux from the literal `compactClock` identities. It requires `0 ≤ T`, not `0 < T`; the zero-neck case is included. No bound on the neck and no uniform-in-neck cap index threshold is asserted or needed for this class-identification statement.

The raw endpoint chords are constant because the original retained autonomous datum has zero Hamiltonian. This is derived for those same chords; it is not assumed for an arbitrary Hamiltonian chord. After the full-product collar is attached, the sewn endpoint and cap-center paths can be nonconstant. All subsequent homotopies preserve those complete paths pointwise.

## Constructed whole-tail comparison

`TailConfinement` derives whole physical-tail containment from continuity of the native compactification at the same constant original end. Its bound is for every transverse parameter on the entire sufficiently remote tail. It is not merely a bound on a sparse sequence of attaching slices.

`CompactTailHomotopy` uses the retained centered chart and its convex coordinate ball. If `F(s,t)` is the compact tail, its coordinate homotopy interpolates between the actual smoothed radial cap and the original whole tail. The interpolation remains in the same chart target. Both linear boundary subspaces are preserved because the interpolation and radial scaling are linear in chart coordinates. At the center and at the attaching slice, the complete raw paths are fixed.

This is the manuscript's convex-chart radial contraction, with the homotopy direction reversed and a longitudinal smoothing of the radial coordinate. The existing longitudinal signed-class theorem handles the smoothing. No analytic deformation, alternative chart, or new geometric tail is substituted.

`SewnCompactTail` holds the literal endpoint shear and original transverse cap parametrization fixed while applying that raw homotopy. The lower boundary is transported to the original fixed outgoing support; the upper boundary is unchanged. The exterior sewn center path and the full attaching path remain fixed throughout. `signedCapClass_eq_whole_compact_tail` constructs the required fixed-end homotopy from these formulas; a homotopy or class equality is not a premise.

`WholeStripComparison` applies the construction to the negative and positive compact tails of the same `u.map`. It uses the original physical affine finite window between the same two cuts. The negative tail coordinate runs from the negative end to its cut, whereas the positive cap coordinate runs from the positive end backward to its cut. Consequently the three-piece class is

\[
  [\mathrm{negative\ cap}]+[\mathrm{window}]-[\mathrm{positive\ cap}].
\]

The positive minus sign is essential and is retained. The three resulting longitudinal restrictions reassemble the same whole transversely flattened collared square. The actual cap and window readbacks are literal equations about the original maps, not a newly supplied equality of classes.

`ClassIdentification` derives the whole-tail and compact plateau hypotheses for the original exhausting cut sequences. Its same-end version retains the external original neck and both relative parameters. `SelectedClassApplication` and `SelectedRelativeClassApplication` then discharge the original concrete producer hypotheses at the retained witnesses. This is stronger than eventual equality of two finite capped windows: every sufficiently late window is compared to the same original whole square.

## Exact open-class correction and sign

Let `Q` be the original whole collared square, let `r` be the original endpoint-cap transverse smoothing, and let `H` be its explicit interpolation from the identity to `r`, fixing transverse endpoints. Let `E_s` be the signed square obtained by applying `Q`'s complete longitudinal end path at `s` to that interpolation. The source-square calculation gives

\[
  [Q\circ(\mathrm{id}\times r)] = [Q]+E_1-E_0.
\]

This is the correct sign for the end boundary `right - left`. The contribution does not discard `E_0` or `E_1`, and does not infer that either one vanishes from constancy of the raw chord. The collar segment is part of each complete end path.

Thus the precise identification of every late actual capped window `C_k` is

\[
  [C_k]=[Q]+E_1-E_0.
\]

For two collared strips with the same full ordered ends and the same endpoint sewing, both correction chains agree and cancel. `ClassDifference` obtains the original unflattened class difference for two cap records at independent sufficiently late cuts, allowing independent interior continuation data `K` and `K'`. The two records, their possibly different exhausting cuts, and the original strips are retained. The common threshold is the maximum of the two individually derived thresholds.

The source of `actualSewnWholeClass_sub_eq_original_of_endClocks` has now also been inspected. It allows independent continuation data, boundary tracks, and interior clocks. It retains the same complete ordered input/output paths and assumes only equality of the two endpoint clock values. The proof derives equality of the complete collared ends from the existing literal output/input readbacks and applies the generic transverse-correction cancellation. It does not infer that the interior clocks agree.

`RelativeClassDifference` applies this result to two retained same-end cap records. Their two physical clocks, plateau thresholds, continuation data, moving tracks, and cut sequences can differ. The exact endpoint clock equalities imply equality of the two endpoint lower supports; the original geometry is transported through those equalities using `relabel`, with no new chart selection. Thus the intended relative-family comparison includes strips at different necks and independent auxiliary parameters whenever supplied by the same selected chart producer. These generalizations agree with the manuscript's comparison of different interior Hamiltonians and almost complex structures at fixed full ends. Their executable acceptance remains pending at this draft stage.

## Conditional status after successful verification

The reviewed sources remove the internal geometric residual for class identification at the supplied original cap and collar witnesses: tail confinement, cap-to-tail homotopy, signed subdivision, transverse correction, and the concrete one-way/relative applications are all constructed. They do not consume the desired final class identity as an input.

Accordingly, after exact-source strict verification and exhaustive audit, Conditional is justified on the same explicit selected-data readback already carried by the endpoint-caps predecessor. This is a downstream implication whose unfulfilled condition is the existing upstream original-family construction. It is not a promotion of that construction or a replacement of the original action by a narrower generic lemma.

The accepted conditional hypothesis must say that the originally required selected one-way and relative tracks are the retained literal producers with the same data, weight, full chords, original labels and independent parameters. If a final evidence package omits that hypothesis, changes the original family contract, or only proves the statement for an unrelated supplied family, this reviewer recommends leaving the action Open. Formalized is not supported while that original whole-family prerequisite is unmet.

No Maslov/index attachment, invariant-area evaluation, infinite-area passage, compactification, gluing, count identity, or unconditional proof of the full Jain conjecture follows from this class package alone. Those are distinct downstream or upstream actions.

## Pending executable and evidence checks

This draft is not final acceptance. The final review must be updated against one exact source snapshot and its preserved evidence, including:

1. Strict fresh elaboration of every implementation root and the audit, with warnings treated as errors.
2. The exact compiler/toolchain/configuration identity and root source hashes, not merely a successful dependency cache restore.
3. Every required public declaration's actual module origin, exported status, declaration kind and closed elaborated type.
4. Exhaustive recursive axiom inspection of every declaration whose actual origin is an owned implementation module, including private and generated declarations. The only permitted recursive axioms are `propext`, `Classical.choice`, and `Quot.sound`.
5. Agreement of the full implemented family types with the witness and quantifier analysis above, including the final cross-data correction statement.
6. Preservation of the original action statement, predecessor scope, dependency arrows, concurrent claims and all unrelated sources.

The regenerated audit source lists the implementation owners and required public heads explicitly. The source set was subsequently extended by the cross-clock relative-difference theorem, so no earlier head count is a final acceptance count. An actual successful transcript must establish the final counts and origins. Subsequent author edits require source-hash reconciliation before a final verdict.

Historical checkpoint files inspected during cache setup were not used as proof acceptance. Historical project outputs were kept out of the stock Lake namespace. A bounded historical closure was subsequently qualified against every recorded source, configuration, direct-import companion, output, and log hash: 1,044 module receipts had no missing files, hash mismatches, or metadata/import-closure errors. The exact pinned compiler was also checked. Those dependencies may support isolated diagnostics of newly compiled current sources; their historical outputs do not establish this contribution's acceptance. Local lower-root compiler passes and successful dependency progress likewise do not substitute for the final full evidence described here.
