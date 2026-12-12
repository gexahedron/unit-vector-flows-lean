# Compact matched-level clocks: bounded preventive readiness repair

Status: source-only candidate; independent review and compiler acceptance pending. This is a propagation of three failures actually reported for the moving clock module, not a claim that the compact source has failed compilation.

## Exact binding

- Prepared topology inventory: `5559e0f671ba5509280dfcd394787f1f7e916466`.
- Only changed owner: `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks`.
- Old source: `be1fabb620bbadfdddaeb1dc3e8b7ca7bbca75cd`.
- Candidate: `15c0cfb9272815f0a7722491dff6b2923cc5ef5b`.
- Small, single-owner inventory/material delta and complete reversible substitutions: `40b8f3cd15ea476c83a1593abb68fd5f3bde0922`.
- Grounded analogue: complete forest839 packet `2f3eb932b298ad050c054e08fe263cf5f1e283bd`, run `48757037601`, job `149887032492`; moving source `34627df9d4b414fb4e72fb527803af9b2b21a22b`.
- Reviewed corresponding moving repair: `ee4c8e6d5f78fb4b1b187a08a9ed5157c454aab6`, independent review `b8d0ad4551453489c9f5bc60a751ce5952cbba19`.

The complete compact source was read. It contains all three specific failure patterns: simplification of an unapplied coordinate function, unnormalized Fin endpoint case arithmetic, and a direct reference to private `sameFullPaths` in an exposed public data definition.

## Five bounded changes

1. Eta-expand the continuity goal to the explicitly applied original coordinate before the existing central/constant cases.
2. Normalize Fin equality/order and the successor coercions before the same case analysis. The final endpoint uses the existing bound `W.ordered.zeroIndex.isLt`; no order hypothesis is added.
3. Construct the same eight-field ContinuationStrip records directly in the public piece definition. Both branches copy the original map, lower and upper membership, smoothness, equation, and finite-energy proof. Only `atInput` and `atOutput` rewrite the already supplied complete `C.inPath` and `C.outPath` equalities. Central datum, escaping signed datum, fixed labels, original W and supplied C are unchanged. The private helper and every private declaration remain present and byte-identical.
4. The map theorem now simplifies the record projections directly; obsolete private-helper simp arguments are removed.
5. The class theorem first applies the already imported `continuation_polygonClass_eq_signedSquareClass`, then the same-map theorem and `W.matchedLevelSquare_polygon_class C j). This retains the exact signed class of the same original central/autonomous strip, including both boundary labels and full endpoint paths.

## Public and material preservation

All five public declaration headers are byte-identical. All four private declarations are byte-identical. Imports, options, and all three axiom-print targets are byte-identical.

There is one honest material-body replacement: `matchedLevelContinuationPiece`. The coordinate definition and private `sameFullPaths` body are unchanged. The replacement records retain the same only non-proof field, the original continuous map, and reconstruct the same analytic/end obligations without referring to private data from exposed code. The seven-body audit must print the new piece body rather than compare it to the obsolete source text.

The scope remains 15 owners, 45 public declarations (39 theorems, four definitions and two Prop abbreviations), seven material bodies, 14 mandatory private types and 16 fresh roots. No public/private declaration is added, removed, or reclassified. The small delta records the shifted declaration line positions and exact body hashes; the full topology inventory was not republished.

## Primary evidence and verification

The exact eight-field structure was checked in ContinuationCore `e65f6344b036750dd06539531eedc7ee6d75d755`; original path/strip ownership in Chain `219709916ec6560de80fd71bf4612f0d4ff88a4e`; the imported compact square/class producer in `80d4e83e747f87dec700fb76dc367a2affb06632`; and the public signed-square bridge in FinitePhysicalSewing `ce484eb5a4e29170181116f77286c9457fc49f4c`. The underlying original polygon-class definition was also read at `2b6c1183029fa3302dbe4cbbae32b95f538cc290`.

All five edits were applied exactly once, reversed to recover the entire old file, and the immutable candidate was fetched back exactly. No local Lean execution, branch update, inventory activation, control change, heartbeat increase, guard relaxation, or proof acceptance is claimed.
