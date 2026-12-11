# Independent compact matched-level clock repair review

PASS at source level; no compiler acceptance is asserted.

Reviewed exact prepared topology owner:
- Old source: be1fabb620bbadfdddaeb1dc3e8b7ca7bbca75cd.
- Repaired source: 15c0cfb9272815f0a7722491dff6b2923cc5ef5b.
- Base inventory: 5559e0f671ba5509280dfcd394787f1f7e916466.
- Bounded single-owner delta: 40b8f3cd15ea476c83a1593abb68fd5f3bde0922.
- Owner review: 17c8e2a48d802283596e432bd4cbf71e586c4155.
- Independent exact checks: bd644a1e31c3ad4d0ba053a31a0a8aecfe218bd6.

I read the complete old and new compact source, the bounded delta, the original inventory row, the complete relevant moving-clock error contexts, and the exact defining interfaces below. Each of the five substitutions occurs once; applying them reproduces the complete candidate, and reversing them reproduces the complete old file. Source hashes and the base inventory's embedded source match independently.

## Mathematical and elaboration review

The eta-expanded continuity goal applies the same coordinate to its compactified argument before simplification. The central branch remains identity, while each escaping branch remains its recorded constant endpoint.

The adjacent-clock proof exposes Fin equality/order and successor values before the same arithmetic cases. The exterior proofs use the existing zero-index bound. This adds no ordering assumption and retains both exterior and every adjacent identity.

The public continuation-piece definition now constructs the literal eight-field ContinuationStrip directly. The central branch retains C.central.strip; the escaping branch retains the same C.level strip through its original Strip.toContinuation. Datum, continuous map, both fixed labels, smoothness, equation, and finite energy are unchanged. Only the endpoint proofs use the already defined complete C.inPath/C.outPath equalities. This avoids the demonstrated restriction on private data in exposed public definitions without making the private helper public or weakening an analytic field.

The map theorem reads the direct record projection. The class theorem uses continuation_polygonClass_eq_signedSquareClass and the existing matchedLevelSquare_polygon_class for that same original square. The boundary proof witnesses are propositionally irrelevant; no endpoint square, label, or class summand is removed.

The three motivating failure classes are actually present in moving source34627, complete forest839 packet2f3eb932b298ad050c054e08fe263cf5f1e283bd, run48757037601/job149887032492: unapplied-function continuity, hidden Fin successor arithmetic, and a private sameFullPaths reference in exposed data. No compact compiler failure is claimed.

## Exact material and scope boundary

All five public declaration headers are byte-identical. All four private declarations are byte-identical. Imports, options, and all three axiom-print targets are unchanged.

Only one audited material body changes: matchedLevelContinuationPiece. Its new body SHA256 is 3298516ed4c4f1d69e5716711842e309a41c3579959544c6c74855c0aa501a47. The coordinate definition and private sameFullPaths definition are exact. The bounded delta records the changed piece body and shifted source lines honestly.

Stage scope remains 15 owners, 45 public declarations (39 theorems, four definitions, two Prop abbreviations), seven material bodies, 14 mandatory private types, and 16 fresh compilation roots. No declaration is added or reclassified; no import or audit-array change is required. Existing validators must consume the exact effective source/body binding from base5559 plus the bounded delta.

## Exact primary interfaces

- ContinuationCore e65f6344b036750dd06539531eedc7ee6d75d755: all eight ContinuationStrip fields and literal Strip.toContinuation map.
- ContinuationChordMatching/Chain 219709916ec6560de80fd71bf4612f0d4ff88a4e: the same central/escaping strips, recorded sign, and complete inPath/outPath definitions.
- CompactOriginalMatchedFilledLevelSquares 80d4e83e747f87dec700fb76dc367a2affb06632: matchedLevelSquare, both fixed labels, and exact original polygon-class readback.
- FinitePhysicalSewing ce484eb5a4e29170181116f77286c9457fc49f4c: continuation_polygonClass_eq_signedSquareClass.
- ContinuationNativeLabelledClass 2b6c1183029fa3302dbe4cbbae32b95f538cc290: original map-based labelled class.

No source correction is requested. Remaining risks are compiler/elaborator/linter acceptance and the eventual complete fresh type/body/origin/axiom audit. This review does not close the action, assert full proof acceptance, publish an expanded inventory, or authorize a ref/status change.
