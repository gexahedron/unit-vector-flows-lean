# Original global disc preglue closeness

## Scope and acceptance boundary

This note records the accepted proof of the single original action
`collar-coverage--disc-slice-preglue-closeness`. All 37 fresh compiler checks
passed in hosted run `48361647973/1`, and the independent mathematical and
evidence reviews accepted the original contract. The guarded normal
blueprint publication changes this action from Open to Formalized while
preserving its statement and three prerequisites in `original-action.json`.

The tested source head is `b17191a65c516f34c11684f1329f93f4f46d1468`; its
actual checked integration is `06100d8911f3b65b1de1cb51e262a25080c892d8`.
The exact accepted records are `contract-acceptance.json`,
`original-contract-review.md`, and `hosted-48361647973/verification.json`.
The complete authenticated compiler packet is preserved in that hosted
folder as reconstructible parts of the original provider ZIP.

The paper-facing results are
`ordinaryWholeSquareClose_of_suppliedReading` and
`trineWholeSquareClose_of_suppliedReading`, in
`JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean`.
They concern the original ordinary stage datum and the original local trine
datum, respectively. The ordinary stage is arbitrary, including the empty
stage. The trine theorem retains the original admissible range `0 < εL < π`.

## The exact conclusion

Fix an original fibre element `a`, a side, a full chord, and a sequence `w`
of original nonstationary native strips. Supply an original `StripDiscReading`
for the marked representative `fibreDisc a`, with limiting energy `2π`.
Write `c_n` and `ε_n` for that same reading's node and positive scale.
For every fixed node `c`, the source theorem asserts

\[
\sup_{q\in Q}d\bigl((\tau_{c_n-c}w_n)(q),
  \operatorname{Preglue}(a,c,\varepsilon_n)(q)\bigr)\longrightarrow 0,
\]

where `Q` is the complete compactified square and `τ` is the original
longitudinal strip translation. In Lean this is the metric distance of the
two continuous compactified maps. The preglue is literally `ordinaryPreglue`
or `trineFibrePreglue`; no comparison preglue is substituted.

The same record supplies every node and scale in the conclusion. The marked
disc, full chord, original native strip sequence and entire sequence index
are retained. In particular, the theorem can consume the prerequisite's
already retained carrier reading, or any separately supplied normalized
reading, without selecting another reading or subsequence.

## How the global estimate is obtained

1. **Read the original convergence in physical coordinates.**
   `OriginalConvergence.lean` transfers the supplied root and disc convergence
   to the exact translation `reading.node n - c` and scale `reading.scale n`.
   Compact convergence is converted to local uniform convergence relative
   to the closed strip and closed half-plane, retaining their boundary
   portions. Longitudinal translation preserves native energy.

2. **Account for the original disc's entire energy.**
   `PaperGeometry.lean` derives area `2π` for the actual marked fibre disc
   from its Maslov-two class and the existing monotonicity identities.
   `PaperMarkedArea.lean` supplies smoothness and integrability of this same
   marked half-plane map. The original jet convergence then yields energy
   capture on its rescaled cores through `CoreExhaustion.lean`.

3. **Control the insertion neck.**
   Total energy tends to the area already captured by the original disc, so
   energy outside sufficiently large rescaled cores becomes small.
   `RadialFromCapture.lean` uses the established physical small-energy
   estimates, annular gradient and shell bounds, and the original boundary
   charts to obtain neck confinement for this same sequence. A global
   native-strip closeness hypothesis is not assumed.

4. **Control both infinite tails.**
   The existing exterior estimates use the bounded energy and captured mass,
   together with discreteness of the full chord-start locus. The required
   discreteness is discharged for every original ordinary stage by chord
   finiteness, and for the trine datum by the prescribed-height result.

5. **Compare with the published map on the whole square.**
   Core, neck and exterior comparisons use the same physical centre,
   original marked disc and scale. The existing preglue readback and
   compactification lemmas combine them into the full supremum-distance
   limit, including both compactified ends.

The supporting analytic chain continues the previously released
`DiscCollarPreglueCloseness` implementation. The contribution's principal
new mathematical statements are the original-reading adapters, the four
paper geometry lemmas, and the two supplied-reading paper applications.
The support modules are reused and included in the fresh verification scope.

## Relationship to the paper and remaining actions

The source review matches the paper's original area/Maslov conventions,
marked disc and native strip geometry; it found no mismatch requiring a
manuscript change. This result supplies one analytic part of the minimal-disc
compactification and gluing argument. It does not construct a normalization,
an original weighted inverse, a nonlinear correction family or a full collar.

Construction of a reading from `FullConverges` is the already formalized
prerequisite `collar-coverage--disc-native-convergence`. It is not repeated
inside this action. The earlier additional direct full-configuration
adapter remains preserved as explicitly uncompiled research in
`research/CarrierApplication.lean` and receives no acceptance credit.

The original prerequisite list remains exactly:

- `collar-coverage--disc-native-convergence`
- `face-pregluing`
- `height-mixed-decay`

All three were Formalized in the preserved original contract. Their records,
the target's statement and assumptions, and the frozen blueprint layout
are retained. Completion of this action does not claim completion of the
full proof of Jain's conjecture.

## Checked scope

The accepted contribution includes fresh checking of 36 implementation
modules and the exhaustive audit, with zero warnings or errors. The actual
audit covers 111 declarations from those 36 origins, including all 53
private declarations, the 51 required complete public theorem types and
six original definition bodies. The recursive axiom union is exactly
`propext`, `Classical.choice` and `Quot.sound`.

The verifier authenticates the provider archive, all 314 manifest files,
source/control bytes, compiler identity and flags, the six output
companions of every fresh module, and the exact bundles imported by the
audit. The unchanged common producer checks the 32,422 inherited files and
records their stability; the compact evidence packet does not contain
those borrowed binaries for a separate local replay. This provenance
boundary is explicit in the independent acceptance record.

The normal blueprint builder and publication guard checked a single
status transition: 607 to 608 Formalized and 174 to 173 Open, with ten
Conditional actions unchanged. All 791 node identities, all 2,340 arrows,
peer records, original prerequisites, frozen geometry and header policy
are preserved. The complete publication report is
`blueprint/evidence/disc-preglue-closeness-4b50/publication.json`.
