# Supplement: pay for the cross-neck index difference explicitly

**Verdict: the conditional homotopy-energy cut passes this class/label check.** Use the existing **Open** `continuation-homotopies--parameter-chain-index-identity` as the explicit dependency for the relative-index step. Its statement includes a chain consisting of one actual `H_{τ′}` solution. Instantiate that alternative with the single reference solution from the entire fixed-index fibre and **zero autonomous A/A′ levels**. No extraction, broken-limit construction, stationary auxiliary solution, or new selected datum is needed to form this one-level comparison.

This supplement refines the dependency recommendation in the original report; that report remains verbatim and unchanged. The full fixed-K verdict is unchanged: no blanket pruning of its eight compact cases is authorized by this supplement.

## Exact one-level deduction

Keep the original `A`, full ordered endpoints, `δ`, both selected comparison families/members, preassigned parameter ball and one retained `c*`. If the full `(τ,u)` fibre at index `k` is empty use zero. Otherwise choose one `(τ′,v)` in that fibre. The one-level specialization of the chain-index action gives

\[
\operatorname{ind}_\delta D_u-\operatorname{ind}_\delta D_v
=\mu(B_u-B_v).
\]

Both indices are the original **fixed-neck state** indices; neither includes the geometric homotopy-parameter direction. Since both are `k`, the right side is zero. The actual collared Maslov/degree calibration on this same difference gives `2(d(B_u)-d(B_v))=0`. Thus `d(B_u)=d(B_v)` across *all* necks. The same energy producer supplies `E(u)≤2πd(B_u)+C`, with `C` uniform on the original parameter ball and all nonnegative necks. Take `E_k=max(0,2πd(B_v)+C)`.

There is no arbitrary absolute degree assignment and no assertion `d=k/2`. The reference fixes the endpoint/family offset. The chain action remains an unproved producer; recording the energy consequence as a corollary does not close it or the actual-index attachment.

## The class diagram is already paid for by the old producer scope

The existing `cylindrical-comparison--actual-index-attachment` assumptions explicitly require: “Identify the index of the identical state block L=fderiv_state at fixed family/neck parameter with its actual collared/capped Maslov class.” Its existing needs include both `cylindrical-continuation-energy--class-identification` and `cylindrical-continuation-energy--collared-maslov`. Therefore a proof only about a class in an enlarged coefficient label would not discharge this producer. For the one-reference specialization, the chain action’s Maslov difference is read in precisely that promised actual collared class convention.

The exact relative sources make this concrete. `ContinuationCollaredMaslov/SelectedRelativeApplication.lean:69–76` fixes

- lower label = `cobordismFixedBoundaryLower (outgoingProfile WB) LowerFibre`;
- upper label = the genuine `(upperBrane edge hR s).support`;
- Maslov character = `originalCollaredNativeSections` for those same actual tangent planes.

The theorem at line 80 compares two independent nonnegative necks and its conclusion evaluates `actualCollaredClosedDifference` on that pair. `ContinuationCollaredClass/SelectedRelativeClassApplication.lean:73` attaches each actual translated strip to its original capped/collared class, using one chart pair before all necks and relative parameters. `ContinuationCollaredMaslov/ClosedDifference.lean:76,98` makes the equal-full-end signed difference closed and cancels the same end-correction chains.

`ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean:69–98` uses the identical genuine lower graph and upper label `cobordismFixedBoundaryUpper hR (remainingStage edge s)`. The existing equality `upperBrane_support edge hR s` identifies that upper label with the Maslov source’s `FixedUpper`; the selected application already performs this substitution. Its area character is constructed using the actual `lowerEmbedding`, `upperEmbedding`, their range equalities and their Lagrangian proofs. The original degree reader `ev` is **explicitly typed on `PolygonClass ... Labels` of this genuine pair**. The theorem at line 103 applies area and original graph degree to exactly the same `actualCollaredClass(u)-actualCollaredClass(v)` for independent necks.

Accordingly the comparison stays entirely inside the actual Lagrangian pair. Evaluating the existing degree character on those genuine classes is legitimate; it does not require an inverse map or a lift from a larger coefficient class. **No symplectic area is assigned to the enlarged non-Lagrangian coefficient labels, and no coefficient-label class equality is substituted for equality of actual collared classes.** If the eventual chain/index proof supplies only such a larger-label equality, the energy cut must be held until the actual-class readback is supplied: that would fail the old producer contract, rather than make the diagram free.

The unaccepted `ContinuationActualIndex` sources are only supporting scope illustrations here, not new accepted premises. In particular the one-way exact final readout uses an analytic loop certificate to identify an index *difference* with `(Native).maslov BOrig`; it makes no absolute degree claim. No new source or compilation is being accepted through this report.

## Explicit replacement needs and cycle check

For consumers of the removed homotopy fixed-index-energy action, replace only that dependency with this triple, deduplicating existing entries:

```json
[
  "cylindrical-continuation-energy",
  "continuation-homotopies--parameter-chain-index-identity",
  "continuation-analysis--parameter-regularity"
]
```

The chain-index action’s existing direct needs remain unchanged:

```json
[
  "cylindrical-comparison--actual-index-attachment",
  "cross-block-bubbles--relative-chain-energy-index",
  "end-blocks",
  "continuation-analysis--fredholm"
]
```

At the pinned baseline, its transitive dependency closure has 232 ancestors and no cycle. It contains neither fixed-index-energy node and no ordered-level, extraction or compactification action. Thus this proposal does not derive chain indices from an energy/extraction theorem which itself needs the derived energy bound. The collared Maslov/class calibration remains reachable through actual-index attachment; degree/area calibration also remains through the cylindrical energy producer. The selected relative regular parameter remains an explicit third input.

Exact proposed final needs for all three existing consumers follow. Every other dependency is preserved; these are proposals only, not canonical edits:

```json
{
  "continuation-homotopies--parameter-ordered-levels": [
    "continuation-homotopies--parameter-small-energy",
    "continuation-homotopies--parameter-equation-passage",
    "continuation-homotopies--parameter-confinement",
    "cylindrical-continuation-energy",
    "continuation-homotopies--parameter-chain-index-identity",
    "continuation-analysis--parameter-regularity"
  ],
  "continuation-homotopies--parameter-bubble-extraction": [
    "continuation-homotopies--parameter-small-energy",
    "continuation-homotopies--parameter-confinement",
    "cylindrical-continuation-energy",
    "continuation-homotopies--parameter-chain-index-identity",
    "continuation-analysis--parameter-regularity"
  ],
  "continuation-homotopies--parameter-compactification": [
    "continuation-maps",
    "continuation-analysis--parameter-data",
    "continuation-analysis--parameter-fredholm",
    "continuation-analysis--parameter-regularity",
    "continuation-analysis--endpoint-compactness",
    "cylindrical-window",
    "cylindrical-continuation-energy",
    "continuation-homotopies--parameter-chain-index-identity",
    "continuation-homotopies--parameter-confinement",
    "continuation-homotopies--parameter-small-energy",
    "continuation-homotopies--parameter-bubble-extraction",
    "continuation-homotopies--parameter-equation-passage",
    "continuation-homotopies--parameter-ordered-levels",
    "continuation-homotopies--parameter-level-chord-matching",
    "continuation-homotopies--parameter-limit-classes",
    "continuation-homotopies--index-minus-one-single-level",
    "continuation-homotopies--parameter-unbroken-convergence",
    "continuation-homotopies--index-zero-boundary-classification",
    "continuation-homotopies--homotopy-count-finiteness",
    "continuation-maps--central-removable-singularities",
    "continuation-maps--central-level-chord-ends",
    "continuation-homotopies--parameter-limit-energy",
    "continuation-homotopies--parameter-convergence-topology"
  ]
}
```

## Provenance

Referee `/root/trine_artifact_review`, 2026-12-10; own reasoning, no models, subagents, compilers, cache operations, jobs, commits or pushes. Parent requested this precision. Baseline `1d8a17ec916043f8c7684540c8d99a6339b47725`, branch `codex/native-proof-simplification-round2-20261210`. Only this supplement is created. Original report SHA256 remains `cf5fad5c7f9bca3e01da4ea10acbecfd64aae4b1134124b0d87781c71c6aa6c4`. Exact source bytes were checked against this baseline:

```json
{
  "JainFirst/Unconditional/ContinuationActualIndex/RelativeActualCollaredTraceLoop.lean": "39c2673ed59ef13c11250de9d2c6d88c383be495bc1966f7c42c074ff0a7b785",
  "JainFirst/Unconditional/ContinuationActualIndex/RetainedMovingKOriginalCollaredRelativeIndex.lean": "171a15cd036151890c934f250bc4a0d6ce869741e09f94e0a507a431d3e4b170",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/Core.lean": "7d63e07b6f5ee4a3e51b13a4efe5634c0ff4f1f072aeb191e4edaee27e0c373e",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean": "ee6fd8c84b032ebf6dab0100580756cc78ac006144a94759e37021b528a481c8",
  "JainFirst/Unconditional/ContinuationCollaredClass/SelectedRelativeClassApplication.lean": "b897b8df72d66961b76651801383aa23d677f0105f936c775f62a74db63b1ded",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/ClosedDifference.lean": "9ff965fd62efefff852ca751e8167485a72a8bf5af14b35db656e8cee0a261a3",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/SelectedRelativeApplication.lean": "ada6004e16bec49e85868f25aacccbebee2ad702bcc9a6b542737d1a37685008",
  "blueprint/milestones.json": "52c2f7b77194029d1e8d088961c9de9c36a42188e88b5a4c2999b2e1ffd627ec"
}
```
