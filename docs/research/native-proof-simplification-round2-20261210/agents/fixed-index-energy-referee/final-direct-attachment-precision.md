# Final precision: direct fixed-end geometric subtraction is sufficient

**Final dependency verdict: retain the original replacement triple**

```json
[
  "cylindrical-continuation-energy",
  "cylindrical-comparison--actual-index-attachment",
  "continuation-analysis--parameter-regularity"
]
```

The optional `continuation-homotopies--parameter-chain-index-identity` edge is **not necessary for the single-reference comparison**. This supersedes only that optional-edge recommendation in `supplement-homotopy-class-ledger.md`. The general chain action remains Open; no multi-level additivity theorem is proved or pruned here. The full fixed-K compact-case objection in the original report is unchanged.

This decision comes from the fixed-end geometric Maslov construction, not from panel positions or layout.

## What the actual-index producer already promises

Its original statement quantifies over every required member and the relative candidate family `H_tau,c`. Its original assumptions require the index of the **identical state block** at fixed family/neck parameter to be identified with **its actual collared/capped Maslov class**, on the original endpoints, tracks and weight. Its existing needs include the actual collared class-identification and collared-Maslov actions. Thus its right-hand side is the original geometric relative Maslov evaluation of those actual classes, with the original fixed-end convention. It is not a new integer called “Maslov” independently renormalized for each neck.

Write `m_geo(B)` for that geometric relative Maslov evaluation on the fixed-full-end class fibre. This notation means an **affine** geometric evaluation, not the closed-character map `C.maslov` applied to an open strip class. The latter is defined only on the kernel of labelled boundary. It would be ill-typed and mathematically wrong to write `C.maslov B_u` when `B_u` has a nonzero endpoint boundary.

With the promised actual attachment,

\[
I_\delta(u)=m_{\rm geo}(B_u),\qquad
I_\delta(v)=m_{\rm geo}(B_v).
\]

The following difference law is the geometric affine law, not another analytic index theorem:

\[
m_{\rm geo}(B_u)-m_{\rm geo}(B_v)
=C.\mathrm{maslov}(B_u-B_v). \tag{*}
\]

## Why the endpoint reference in (*) is common

The full ordered endpoints, `A`, `δ`, original family and selected relative parameter are fixed. Every neck has the same original negative and positive asymptotic data. The relative collared source does not choose new geometric end data at each neck:

1. `ContinuationCollaredMaslov/SelectedRelativeApplication.lean:87–108` chooses **one** original pair `ψminus,ψplus` and its centred boundary geometries **before** quantifying over both independent necks `T,T′`, relative parameters and actual solutions. It fixes one `originalCollaredNativeSections` character on the genuine fixed Lagrangian pair.
2. `ContinuationCollaredClass/SelectedRelativeClassApplication.lean:73` likewise chooses the original charts before all necks/solutions and attaches the exact retained caps and endpoint correction chains to each actual collared class.
3. `ContinuationCollaredMaslov/ClosedDifference.lean:62` proves equality of the two entire exterior end paths after the literal collars; line 76 constructs their actual closed signed difference. Line 98 cancels their same endpoint correction chains. No end path is replaced by its initial point to manufacture that equality.
4. `ContinuationCollaredMaslov/CappedMaslov.lean:165` and the selected relative application identify the Maslov of every sufficiently late capped difference with `C.maslov` of this same original closed collared difference, allowing independent clocks/necks.

One may fix an arbitrary common endpoint closure/reference within this original fixed-end convention. The winding of the boundary tangent-determinant path of `u` closed against it is `m_geo(B_u)` up to a common endpoint normalization; the analogous expression for `v` uses the same closure. Subtract the two windings: the reference path is traversed once each way and cancels, leaving the tangent-determinant winding of the closed signed difference. Winding is additive under this gluing, so this is exactly (*).

Equivalently, on the fixed-boundary class torsor choose any one origin `B_*` and write

\[
m_{\rm geo}(B)=a_*+C.\mathrm{maslov}(B-B_*).
\]

Changing the origin or permitted common endpoint closure changes only `a_*`, which cancels in (*). This is an explanation of the fixed-end geometric evaluation already promised, not an absolute grading assertion or a fresh analytic operator witness. The same positive weight and exact asymptotic operators mean that any weight/end normalization term is common as well. A freely varying neck-dependent additive term would not be the same original geometric attachment and would fail the existing producer contract.

The actual closed character is defined at `MixedStageCobordismRelativeLabelledMaslovCore.lean:58` as `closedLabelledThomWinding` of the same two genuine determinant sections. `MixedStageCobordismRelativeFramedLoop.lean:90` invokes `closedLabelledThomWinding_framedSquare_difference` for the same signed square difference. These supply the geometric difference convention in (*); no general chain theorem or analytic index additivity is being smuggled into that geometric step. `NativeSections.lean:55,98` makes the character independent of the extension of a section when its actual tangent-plane rays agree.

Therefore subtracting the **original pointwise actual-index attachment** at `u` and `v`, then applying (*), already gives

\[
I_\delta(u)-I_\delta(v)=C.\mathrm{maslov}(B_u-B_v)
\]

across two necks. A proof of the producer that supplies only unrelated per-neck normalizations would not satisfy this original same-geometric-class promise; such a weakened statement would require holding the cut. It is not what the current producer says.

## One reference, no absolute degree, no coefficient-label lift

Choose `v` once from the entire nonempty `(tau,u)` fixed-index fibre. Equality of its index with that of any `u` gives zero closed Maslov difference. The existing actual Maslov/degree calibration gives `2(d(B_u)-d(B_v))=0`. Consequently the same all-neck energy producer yields

\[
E(u)\le2\pi d(B_u)+C=2\pi d(B_v)+C.
\]

Use the maximum with zero; use zero if the fibre is empty. Neither `d=k/2` nor an absolute degree with zero offset is asserted. The one reference fixes the offset without selecting a new datum, perturbation, end, frame or weight.

All these classes belong to the same **genuine** lower graph and upper brane fixed in the relative Maslov source. The relative area source has the same lower graph; `upperBrane_support` supplies its already-used upper-label equality. Its original degree reader is explicitly typed on that genuine pair. Its area character is constructed using those actual Lagrangian embeddings. There is no inverse lift from a larger coefficient label and no symplectic area evaluation on a non-Lagrangian coefficient support. Merely knowing an equality after enlarging coefficient labels would not suffice, but is not used in this deduction.

The general chain-index action still handles comparison with several continuation/autonomous levels and the corresponding sum and matching conventions. This proof uses neither those levels nor their additivity. Its one-level instance is already a consequence of the stronger original actual geometric attachment just unpacked, so retaining it as a new graph input here would be redundant.

## Exact final consumer proposals

Replace only the removed H fixed-index-energy dependency with the original triple above, preserving all other needs. The resulting three consumer lists are:

```json
{
  "continuation-homotopies--parameter-ordered-levels": [
    "continuation-homotopies--parameter-small-energy",
    "continuation-homotopies--parameter-equation-passage",
    "continuation-homotopies--parameter-confinement",
    "cylindrical-continuation-energy",
    "cylindrical-comparison--actual-index-attachment",
    "continuation-analysis--parameter-regularity"
  ],
  "continuation-homotopies--parameter-bubble-extraction": [
    "continuation-homotopies--parameter-small-energy",
    "continuation-homotopies--parameter-confinement",
    "cylindrical-continuation-energy",
    "cylindrical-comparison--actual-index-attachment",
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
    "cylindrical-comparison--actual-index-attachment",
    "continuation-homotopies--parameter-confinement",
    "continuation-homotopies--parameter-small-energy",
    "continuation-homotopies--parameter-bubble-extraction",
    "continuation-homotopies--parameter-equation-passage",
    "continuation-homotopies--parameter-ordered-levels",
    "continuation-homotopies--parameter-level-chord-matching",
    "continuation-homotopies--parameter-limit-classes",
    "continuation-homotopies--parameter-chain-index-identity",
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

These are proposals, not active metadata edits. The actual-index and cylindrical-energy producers remain Open. This report does not promote or accept their source.

## Provenance

Referee `/root/trine_artifact_review`, own mathematical/source reasoning on 2026-12-10; no consultation, subagent, build, cache copy, job, canonical edit, commit or push. Parent requested a final mathematics-first dependency decision. Source baseline `1d8a17ec916043f8c7684540c8d99a6339b47725`. Only this final precision note is created; the earlier report and supplement remain preserved unchanged. Source hashes, rechecked against that exact Git commit:

```json
{
  "JainFirst/Pairwise/MixedStageCobordismRelativeFramedLoop.lean": "d386cb0b77e2d67e29b75eed9c5a09d65992884a1ad3565895b760d62a46b242",
  "JainFirst/Pairwise/MixedStageCobordismRelativeLabelledMaslovCore.lean": "390c2b95ac66d36c6c8048522aa19826efd9a9ae758fdf254429cceb095deba4",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean": "ee6fd8c84b032ebf6dab0100580756cc78ac006144a94759e37021b528a481c8",
  "JainFirst/Unconditional/ContinuationCollaredClass/SelectedRelativeClassApplication.lean": "b897b8df72d66961b76651801383aa23d677f0105f936c775f62a74db63b1ded",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/CappedMaslov.lean": "a2fd0175c1582f4f06c7ea10331e7fdf02f4464a769936328d4f360cc9697c55",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/ClosedDifference.lean": "9ff965fd62efefff852ca751e8167485a72a8bf5af14b35db656e8cee0a261a3",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/NativeSections.lean": "4897bf73467888d42635dfbd0f05984fb85dbac762cf2b67f539828bece4d373",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/SelectedRelativeApplication.lean": "ada6004e16bec49e85868f25aacccbebee2ad702bcc9a6b542737d1a37685008",
  "blueprint/milestones.json": "52c2f7b77194029d1e8d088961c9de9c36a42188e88b5a4c2999b2e1ffd627ec"
}
```
