# Cylinders over the actual retained end family

**Date:** 5 December 2026. **Contribution:** the generalized cylindrical-reference lane, session `5fb234`.

**Verification status:** All **31 new Lean sources passed strict warning-as-error checks**. Four exhaustive audits cover **735 originating declarations**, including **394 private/generated declarations**, and guard **202 required public heads** in **27 implementation origins**. Recursive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. The final source, recorded import, configuration and five-part artifact checks pass. The additional IR-signature inventory is recorded separately as a final postflight check; the earlier five-part receipts are not retroactively described as six-part checks.

## What the contribution establishes

The construction is generalized from the fixed Cayley seed to the literal end family `Q(p)` required by the paper's cone argument. It retains the full end equations, one lower structure for every parameter and end index, the original upper structures, the same height and collar, and one cylindrical Hilbert family for every parameter and stage. The new joint Fredholm attachment uses one window before both the end parameter and cylindrical parameter are chosen.

The implementation is additive. Existing seed definitions retain their computational behaviour, and no existing Lean implementation is edited. The new sources are under `JainFirst/Pairwise/NativeCylindricalAligned*` and `JainFirst/Unconditional/CylindricalAlignedMembers/`. Claude's end-data and diagonal-regularity sources, Quadradot's implementations and Antigravity's continuation sources are preserved. Concurrent image-end and whole-end-tuple residual regularity, generic diagonal splitting and end-frame transport, base Hamiltonian forcing, proper-stage quotient coverage, and the final base-stage correction and six recovery applications were incorporated during the work. The latter contribution's four new supporting actions and its current frozen layout are preserved.

The exact action-by-action comparison is in the [independent referee report](cylindrical-aligned-members-referee.md). The [machine verification receipt](cylindrical-aligned-members.json) records the completed check scope and exact source hashes. This contribution does not assert the full unconditional Jain theorem.

## Literal end data and one common lower structure

The generic `AlignedEndReferences` bundle retains the entire original paths, their common lower slice, their separately prescribed upper slices and compatibility. Its `.seed` instance is the original reference family. The generalized cylinder reuses the established selected-edge coordinate map, final-frame construction, edge-first interpolation and supported-family constructor.

For the actual supplied end family, `references hQ p` has reference path `Q.data p i`. Installing the already retained height Hamiltonian does not replace this path: `memberHeight_eq` proves equality of the whole strip datum first. Only then does `memberFinal_eq` identify the final-frame datum used in the cylinder with

```lean
chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E))
```

The common lower value follows from the actual Hamiltonian flow. If `φ_a^{1,t}` denotes the retained height flow from time one to time `t`, the final-frame endomorphism is the conjugate of the original endomorphism at `φ_a^{1,t}(x)` by the derivative of that same flow. At time zero all reference paths have the same lower structure, and their height flows agree. Consequently the final-frame lower structure depends on `a` and the common lower structure, independently of both `p` and `i`. At time one the transport is the identity, so the prescribed upper value is retained.

`memberCompactEnds_eq` then identifies the three compact ends at exactly `endIndex edge s k`. `memberCylinder_zero` proves equality of the whole zero-parameter cylinder with the original `actualSharedData`, not merely an endwise equivalence. `retainedFamily hQ W p s` chooses one existing supported admissible family over `WB := bufferedWindow W`; all downstream declarations use this same definition. No height selector, weight selector or regular-parameter selector is invoked.

The literal constructor and readbacks are in [Construction.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Construction.lean) and [Readback.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Readback.lean).

## One support set before both parameters

Let `Jᶜ(p,s,k)` be the actual compact end structure at the selected stage index. The compact variation locus is

\[
\mathcal V_s=\{(t,y):\exists p,k,\ J^c(p,s,k)(t,y)\ne J^c(0,s,k)(t,y)\}.
\]

The support set is the exact set specified by the blueprint:

\[
K_s=\overline{\operatorname{freeRegion}(WB)}
\;\cup\;
\Pi_c^{-1}\bigl(\overline{\mathcal V_s}\bigr),
\]

where `Π_c` retains time and the selected-edge compact coordinate. The variation locus includes every end parameter `p` and selected end index `k`. The buffered free region already contains every cylindrical parameter's variation. Thus `K_s` is fixed before both `p` and `b`. It is closed, and `retainedData_frozen_seed` proves equality with the same original cylinder outside it.

The closure is essential. Pointwise freezing of each individual member would not by itself protect the closure of the union over all parameters. The supplied end collar produces one open transported final-frame neighbourhood, common to every parameter and end index. Every end member is fixed there, so the entire variation closure is disjoint from that neighbourhood. Every complete original end chord lies in it. The selected-edge coordinate argument transfers this protection to the exact compact variation closure used in `K_s`.

The other part of `K_s` is excluded by the original crossing geometry. Since every cylindrical datum has zero Hamiltonian, its complete chord paths are constant, and the incoming and outgoing graph crossings lie outside the closed free region. Combining the two exclusions gives protection for every point of each full outgoing chord and, at proper stages, each full incoming chord. The protection statements hold at every real transverse time, which is stronger than the required interval `[0,1]`.

See [Frozen.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Frozen.lean), [EndSupport.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/EndSupport.lean) and [Protection.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Protection.lean). The compact-factor support is compact; compactness of the entire cylindrical set `K_s` is not asserted or needed.

## A joint ordinary-strip Fredholm window

The existing uniform Fredholm theorem accepts an arbitrary parameter type. It is applied once to

\[
\Lambda=\mathrm{HilbertParameters}\times\mathrm{HilbertParameters},
\qquad (p,b)\longmapsto F(p,s)(b).
\]

The baseline is the original cylinder `A(0,s)`, and its frozen set is exactly `K_s`. The baseline's complete chord carriers are finite by `EndMembers` at parameter zero. Every member has the same Hamiltonian and hence exactly the same complete chord paths. The actual tangent complements at the original graph labels and the common closed-set protection supply the other inputs of the existing engine.

For each stage and required profile, the resulting positive window precedes both parameters and every strip in the full carrier. It supplies the native frame, tube, zero-weight reference section and Fredholm derivative, all sufficiently small nonnegative weighted sections with the same symbol and reference index, and the physical translation slice for nonstationary strips. The incoming statement covers the whole proper-stage carrier, including cross-component strips.

This argument requires no assertion of joint smoothness in the end parameter. The smooth supported cylindrical family for each fixed end parameter is retained for later regularity arguments. It also introduces no end spectral-gap premise into the ordinary Fredholm window.

`joint_ordinary_sections` is the action's paired outgoing/incoming interface in [Fredholm.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Fredholm.lean). The finite minimum of these ordinary windows gives an additional ordinary count cap, useful for the next joint selection. It is not the larger combined end-family cap, which must also include the required spectral and continuation bounds.

## Planar geometry and exact action scope

The generalized readbacks retain the full original end equation on an open neighbourhood of every selected end fibre. The moving-lower readback includes both the planar factor `i` and the assembly-derivative intertwining with the same original lower structure. The Hamiltonian is zero for every member and every smooth continuation formed within one fixed cylindrical family.

The same exterior projection equation gives a common confinement rectangle for ordinary strips, affine moving-graph strips and those within-family continuations. Equal-end incoming strips have constant projected lower boundary and constant planar projection on the full compactified source. Every outgoing strip lies over the unique outgoing crossing. The forbidden incoming direction is empty, with the native output correctly interpreted as the negative longitudinal end.

The actual-member results appear in [Geometry.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Geometry.lean); [Chords.lean](../../JainFirst/Unconditional/CylindricalAlignedMembers/Chords.lean) proves finiteness of the complete original chord carriers. The generalized end-count source supplies compact final-frame strip and quotient identifications with restrictions of the same weighting. Full original height-data coefficient normalizations and the final chain-level comparison remain separate obligations.

## Paper correspondence and two blueprint corrections

The reviewed R45 cone argument is in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, Git blob `3602589b5ccbf49c104ea5eee3cb5025379ca952`, around the choice of lower/upper structures and the triangular end-block argument. No mathematical mismatch requiring a manuscript edit was found in the part reviewed. The earlier formalization was restricted to the seed equations; the new construction addresses the required actual end-family members.

Two blueprint statements were corrected to match the paper and the exact implementation:

1. The retained families already use `WB := bufferedWindow W`. Their common rectangle is `commonWindow WB`, with radii `WB.C + 2` and `WB.H`, equivalently the initial radii `W.C + 3` and `W.H + 1`. The old confinement sentence still displayed the unbuffered bounds. The paper requires a sufficiently enlarged common rectangle and has no conflicting numerical bound.
2. The equal-end lower-boundary conclusion is constancy of its **planar projection**. The paper says this explicitly. The compact-coordinate lower side of a nonconstant end strip need not be constant. The blueprint sentence is clarified accordingly.

These are recorded statement corrections, not silent changes of notation. The action IDs, titles, prerequisites, frozen positions and arrow geometry are retained. The generic chord-end and boundary-tail geometry statements apply at the buffered window without alteration.

One existing diagonal-splitting consumer note is also clarified. Its explicit `ProductFrameFredholmAt` premise supplies a section in every certified frame; the ordinary window proved here packages a selected native frame. Exposing the raw uniform engine's every-frame output remains part of the retained-member diagonal-transfer assembly. This clarification changes neither the generic splitting theorem nor its status or dependencies.

## Verification boundary and remaining proof work

All **31 new Lean sources passed strict warning-as-error checks**. Four exhaustive audits cover **735 originating declarations**, including **394 private/generated declarations**, and guard **202 required public heads** in **27 implementation origins**. Recursive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. The final source, recorded import, configuration and five-part artifact checks pass. The additional IR-signature inventory is recorded separately as a final postflight check; the earlier five-part receipts are not retroactively described as six-part checks.

The exact inherited prerequisite scope contains **1397 project modules**. Fresh inherited-source replay and exact validated reuse of completed peer outputs are identified separately in the machine receipt. Peer outputs are adopted only when their source, compiler, configuration and direct-import artifact hashes match the current inputs; previously checked artifacts are preserved. Pinned external dependency caches have their own provenance and final artifact validation. This is a scoped verification of the new contribution and its prerequisites, not a fresh compilation of every source in the repository.

| Inherited verification kind | Modules |
| --- | ---: |
| `unchanged-inherited-source-exact-peer-cache-reuse` | 162 |
| `unchanged-inherited-source-replay` | 1235 |


The full graph theorem remains open. This package supplies the actual cylindrical data and ordinary analytic windows needed downstream. The combined weight cap must also include the member end gaps, continuation bound, buffered planar gaps and false/image-end caps. The upstream whole-end-tuple residual theorem and generic diagonal splitting/frame transport are already proved at their stated hypotheses; their actual retained-family assembly and the subsequent regular cylindrical parameter selection remain separate.

For the diagonal handoff, first identify the literal baseline and transport the same `retainedFamily`, retaining equality of its entire `.data`. The existing diagonal consumer also needs the raw joint uniform engine's Fredholm property in every certified frame. Our selected native-package interface does not itself state that universal-frame property. Expose that adapter and its window before fixing the combined cap and final weight, unless the adapter is proved at exactly the already retained window. A fresh call to the raw engine can return a different existential window, which must enter the initial minimum; it cannot justify silently shrinking the retained weight later. The existing generic reduction and `Diagonal.Fredholm.endsJointFredholm_of_stageWindows` provide the assembly route. The referee report names the exact producer and consumer declarations and distinguishes this route for the chosen families from a stronger claim about every possible family.

Independent selected-member comparisons, stable compactification, coherent collars and final geometric count identities remain separate. Existing parallel-agent ownership of those constructions is preserved.
