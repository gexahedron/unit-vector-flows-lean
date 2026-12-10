# Independent review of the third ordinary-splice compiler repair

**Result: PASS for the exact source delta and mathematical preservation. This is a source/API review; the revised files have not been compiled or accepted by a fresh audit.**

## Immutable sources and original diagnosis

The reviewed candidate is `f6f93d5732d38ffbf43d033c694e10187fb65f89`, under `docs/research/continuation-readout-retention-6e96/ordinary-third-compiler-repair-candidate/`. Its comparison source is the actual failed proof commit `c33d48e5720591834eed25506f338d9d2223f68b`.

| Logical owner | Original SHA256 | Candidate SHA256 | Candidate Git blob |
| --- | --- | --- | --- |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceRecovery.lean` | `a92f1ab9ef417674b7bea1b1c524ac29a83a95825e46226143b61b0c07931b25` | `cf4cc518e2f63f6b2aa4a32a83c8e86c6b13252223ad299bf49311bc94049cdf` | `60f90cee4e088ec7c4a7bd84f502e08c76237157` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceCoefficients.lean` | `885e6c8f4fcf8a6f8af721a683a1d9445bf7ba76cf3fd829a0e4b0b376052311` | `5910d28a21a534e10a919d3e158e282779fa5b8c0dc57920109ab0c99015315e` | `c667b092edc4d03b91eb00b79d6d587c954346bc` |

I independently fetched and read both complete candidate files: 20,734 bytes / 357 LF lines and 15,143 bytes / 263 LF lines. Reversing the disclosed replacements reproduces every original c33 byte.

The original hosted attempt is run `48587949791`, attempt 1, job `149299572966`, orchestration `8cd1366a022ebbdb4dbcc6f8a1f44ba7ef0e9eb4`, frozen proof c33. I independently fetched the complete original 164,666-byte job log and verified SHA256 `acee73015a0b1c0cc6c80032f7a76a3617026f1880e1d34f908a2fd624e1c990`. It reports the three strip-membership mismatches, the feature/zero mismatch, and repeated inaccessible E constants in the Recovery owner's ambient variable commands. There is no successful fresh root or audit in that attempt.

## Exact repairs

### Ambient model aliases

Each file changes only five ambient declaration lines that formerly used the local aliases in the types of P, coordinates, K, lower/upper tracks and lower/upper branes. They now spell out the original objects:

- `sphereProductModel (Dart E)`;
- `Dart E → UnitSphere`;
- `sphereProductForm (Dart E)`.

These are exactly the earlier definitions of Iₛ, Pt and σ. Both arguments of BraneData are preserved. The existing E is now present directly in those ambient binder expressions. The graph, stage, strip data, continuation data, coordinates and branes are not replaced, and no additional class or geometric premise is introduced.

The actual inaccessible-E diagnostics occurred at the corresponding ambient variable commands in Recovery. The declaration-local P/stage/chord/u binders were not reported as error sites and remain unchanged. The same ambient pattern in the blocked Coefficients consumer is corrected as a bounded static propagation; it was not itself reached as a failing compiler target.

This addresses the specific captured-alias surface form. The internal elaborator cause and successful resolution are not established without compiling the candidate.

### Strip membership

Exactly three proof-local lines are added in Recovery: two change `hq : q ∈ Floer.closedStrip` to its transverse Icc membership, and one changes `hz : z ∈ Floer.openStrip` to transverse Ioo membership. The original shifted goal and `Prod.snd_add, add_zero` simplification remain intact.

The production strip domains are exposed abbreviations of these very interval predicates. Changing the hypothesis therefore preserves its proposition and permits the existing simplifier to match it. Later calls to the original strip-neighborhood lemmas use definitionally identical hypotheses. No new import, boundary regularity assumption or altered strip is needed.

### The actual feature at the original translated source

The hZero application now explicitly changes the goal to Q evaluated on `mixedStageCompatibleCoreSpatialFeatures` at
`(stripParameter (q + (shift, 0)).1, chordParameter (q + (shift, 0)).2)`,
then applies the original hZero at that same compactified square point.

I checked the exact c33 definition in `JainFirst/Pairwise/MixedStageCompatibleCoreSpatialCoefficientDomain.lean`: `mixedStageCompatibleCoreSpatialFeatureMap` is explicitly exposed and is defined by evaluating the compact features at precisely that square point. The proof uses the local a and χ abbreviations and this exposed feature-map definition. It does not unfold the opaque compact feature construction, assume a new zero identity, or replace the translated point.

## Preserved mathematical content

The five ambient substitutions in each file and those four Recovery proof sites are the complete delta. The written theorem/definition headers, the ordinary coordinate and finite-symbol definition bodies, all other proof text, imports, options and budgets are unchanged.

In particular, the construction still uses the original retained section C and its original tube, feature map, coefficient domain, completed centre operator and weight δ. Q is obtained once before the source, shift and neck quantifiers. The actual physical readback uses the original tube radius; the half-radius occurs only in the existing estimation arguments. The literal positive and negative shifts, the rate strictly greater than δ, the local physical germ, and the full four-term finite first jet all remain.

The previous c33 direct compact-tube readback and the earlier correct two-sided addition estimates are untouched. No residual is asserted to vanish off centre. No new frame covariance, trace attachment, growing-overlap extension, completed inverse or weaker chart is introduced.

The candidate checkpoint adds research copies only. This review does not mutate a production owner, audit, contribution manifest or controller. Future production promotion must retain these exact reviewed bytes and receive the existing fresh seven-root gate and actual contract review. The broader continuation action remains Open.
